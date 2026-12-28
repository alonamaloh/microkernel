//! Unverified. Which programs are there at boot, and what each of them may do: the policy.
//! The proofs hold for any policy, and say what follows from it.
//!
//! There are three systems, chosen by features of the kernel's package:
//!   - without any, the normal one: servers, and a shell that starts programs from the disk
//!   - `demo`, which adds programs that test many things right after boot: see type.sh
//!   - `hostile`, with programs that try to break out: see attack.sh

use crate::image::Image;
use crate::{device_tree, free_page, image, log, pci};
use core::ops::Range;
use kernel::captable::Segment;
use kernel::ipc::{Cap, Caps, Kind, Object, BOOT_SLOTS};

/// The first threads are for programs that are there at boot. Raise this if there are more.
pub const MOST_PROGRAMS: usize = 16;

// Endpoints:
pub const TO_CONSOLE: usize = 0;
const TO_SQUARE: usize = 1;
const REPLY_TO_SENDER: usize = 2;
pub const REPLY_TO_SHELL: usize = 3;
pub const KEYBOARD: usize = 4; // the serial port's interrupts arrive here
const INPUT: usize = 5; // what was typed
const NEVER: usize = 6; // nobody can send here: a place to wait forever
const NOBODY_LISTENS: usize = 7;
const TO_VICTIM: usize = 8;
const TO_CONSUMER: usize = 9;
const TO_PRODUCER: usize = 10;
const TO_PARENT: usize = 11;
pub const DISK_INTERRUPT: usize = 12; // the disk has done something
const TO_DISK: usize = 13;
const REPLY_TO_FILES: usize = 14;
pub const TO_FILES: usize = 15;
const REPLY_TO_LAUNCHER: usize = 16;
/// The clock server hears from its clients here, and from the kernel's clock.
pub const TO_CLOCK: usize = 17;
/// The network driver hears from its clients here, from the card, and about the time.
pub const TO_NETWORK: usize = 18;
const REPLY_TO_NAMES: usize = 19;
// 20 is free.
/// Whoever may receive here can switch the machine off, by acknowledging a "device".
pub const POWER: usize = 21;
const TO_RANDOMNESS: usize = 22;
pub const EXCHANGE_INTERRUPT: usize = 23;
const TO_EXCHANGE_DISK: usize = 24;
const REPLY_TO_EXCHANGE: usize = 25;
const TO_EXCHANGE: usize = 26;
const TO_LAUNCHER: usize = 27;
const TO_NAMES: usize = 28;
/// The others are spare.
/// The launcher hears answers from `names` here, and when that has crashed.
const NAMES_TO_LAUNCHER: usize = 29;
pub const USED_ENDPOINTS: usize = 30;

// ------------------------------------------------------------- Capabilities

/// The rights that are left out below.
const NOTHING: Cap = Cap {
    object: Object::Endpoint(0), send: false, receive: false, grant: false, own: false,
    badge: 0, mapped: None,
};

fn send(endpoint: usize, badge: u64) -> Option<Cap> {
    Some(Cap { object: Object::Endpoint(endpoint), send: true, badge, ..NOTHING })
}

fn receive(endpoint: usize) -> Option<Cap> {
    Some(Cap { object: Object::Endpoint(endpoint), receive: true, ..NOTHING })
}

/// Everything about an endpoint, for its owner. It can pass on copies, choose their badges,
/// and take them back. A client uses this to receive replies.
fn own(endpoint: usize) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, receive: true, grant: true, own: true, ..NOTHING })
}

/// The same, to send with this badge to somebody else who receives there.
fn own_to_send(endpoint: usize, badge: u64) -> Option<Cap> {
    let object = Object::Endpoint(endpoint);
    Some(Cap { object, send: true, grant: true, own: true, badge, ..NOTHING })
}

/// A part of memory. Its owner can lend it, take it back, or move it to somebody else. If it
/// is `live`, others can read it while one writes.
fn memory(address: u64, pages: u64, live: bool) -> Option<Cap> {
    let object = Object::Memory { frame: address, pages, live };
    Some(Cap { object, send: true, receive: true, grant: true, own: true, ..NOTHING })
}

fn page(address: u64, live: bool) -> Option<Cap> {
    memory(address, 1, live)
}

/// Memory that this program can only read.
fn constant(address: u64, live: bool) -> Option<Cap> {
    let object = Object::Memory { frame: address, pages: 1, live };
    Some(Cap { object, receive: true, ..NOTHING })
}

/// These capabilities in the first slots, and nothing in the others.
fn slots<const N: usize>(list: [Option<Cap>; N]) -> Caps {
    let mut caps = [None; BOOT_SLOTS];
    caps[..N].copy_from_slice(&list);
    caps
}

// ----------------------------------------------------------------- Supplies

/// What nobody has yet. Programs can get parts of it, or all that is left.
pub struct Supplies {
    pub threads: Range<usize>,
    pub endpoints: Range<usize>,
    pub slots: Range<usize>,
    /// Physical addresses.
    pub memory: Range<u64>,
}

fn take(from: &mut Range<usize>, n: usize) -> Range<usize> {
    let first = from.start;
    from.start += n;
    assert!(from.start <= from.end, "there is not enough for all programs");
    first..from.start
}

impl Supplies {
    fn range(of: Kind, r: Range<usize>) -> Option<Cap> {
        let object = Object::Range { of, first: r.start, count: r.len() };
        Some(Cap { object, grant: true, own: true, ..NOTHING })
    }

    /// Control over so many threads.
    fn threads(&mut self, n: usize) -> Option<Cap> {
        Self::range(Kind::Threads, take(&mut self.threads, n))
    }

    fn endpoints(&mut self, n: usize) -> Option<Cap> {
        Self::range(Kind::Endpoints, take(&mut self.endpoints, n))
    }

    /// Slots to give to other threads.
    fn slots(&mut self, n: usize) -> Option<Cap> {
        Self::range(Kind::Slots, take(&mut self.slots, n))
    }

    /// From the end of the memory.
    fn memory(&mut self, pages: u64, live: bool) -> Option<Cap> {
        self.memory.end -= pages * 4096;
        assert!(self.memory.start < self.memory.end, "there is not enough memory");
        memory(self.memory.end, pages, live)
    }

    fn pages(&self) -> u64 {
        (self.memory.end - self.memory.start) / 4096
    }
}

// ----------------------------------------------------------------- Programs

pub struct Program {
    pub image: Image,
    pub serial_port: bool,
    pub caps: Caps,
    /// Which slots for capabilities it has.
    pub segment: Segment,
    pub priority: usize,
    pub is: Role,
}

/// The kernel's code outside the proofs treats some programs in a special way.
#[derive(Clone, Copy, PartialEq)]
pub enum Role {
    /// It hears about the kernel's messages, unless it is what failed.
    Console,
    /// Its arguments say where in the disk's registers what is.
    DiskDriver,
    /// The same for the second disk.
    ExchangeDriver,
    /// The same for the network card.
    NetworkDriver,
    /// It has to be the only one who hears what is sent to it: see promises.rs.
    Files,
    /// It must not be able to give anything to programs: see promises.rs.
    Shell,
    /// It may read the clock.
    Clock,
    /// Its arguments are the secret seed. Nobody else gets that.
    Randomness,
    Other,
}

/// The programs, which will be on the threads with the same numbers.
pub struct List {
    pub programs: [Option<Program>; MOST_PROGRAMS],
    count: usize,
    pub supplies: Supplies,
}

impl List {
    /// One more program, with so many slots of its own, and these capabilities in the first.
    fn add(&mut self, image: Image, priority: usize, slots: usize, caps: Caps) -> &mut Program {
        let own = take(&mut self.supplies.slots, slots);
        let place = &mut self.programs[self.count];
        self.count += 1;
        place.insert(Program {
            image, serial_port: false, caps, segment: Segment { first: own.start, count: slots },
            priority, is: Role::Other,
        })
    }

    pub fn iter(&self) -> impl Iterator<Item = (usize, &Program)> {
        self.programs.iter().flatten().enumerate()
    }

    pub fn find(&self, role: Role) -> Option<usize> {
        self.iter().find(|(_, p)| p.is == role).map(|(i, _)| i)
    }
}

/// Every program that is there at boot. Servers run ahead of their clients, so that they
/// answer at once. The last two arguments say where devices have their address spaces: see
/// iommu.rs.
pub fn all(supplies: Supplies, disk_space: usize, network_space: usize, exchange_space: usize) -> List {
    let hostile = cfg!(feature = "hostile");
    let demo = cfg!(feature = "demo");
    let few = if hostile { BOOT_SLOTS } else { 2 * BOOT_SLOTS };
    let mut l = List { programs: [const { None }; MOST_PROGRAMS], count: 0, supplies };

    let console = l.add(image!("console"), 3, few, slots([
        receive(TO_CONSOLE),
        // For replying to a client. Then there is a page to lend to each of the clients 1 to 5.
        None,
        page(free_page!(), false),
        page(free_page!(), false),
        page(free_page!(), false),
        page(free_page!(), false),
        page(free_page!(), false),
        constant(log::physical_address(), true),
    ]));
    (console.serial_port, console.is) = (true, Role::Console);

    // During the hostile tests, the shell must not wake up and print.
    let to_shell = if hostile { None } else { send(INPUT, 1) };
    let keyboard = l.add(image!("keyboard"), 3, few,
        slots([receive(KEYBOARD), to_shell, receive(NEVER)]));
    keyboard.serial_port = true;

    // Clients say where to send the reply. That goes into slot 1.
    let square = if hostile { image!("square_both") } else { image!("square") };
    l.add(square, 2, few, slots([receive(TO_SQUARE)]));

    if hostile {
        add_hostile(&mut l);
        return l;
    }

    // The driver's own memory, the pages for requests and answers, and its buffers.
    let registers = |kind| {
        pci::registers(kind).and_then(|(start, end)| memory(start, (end - start) / 4096, true))
    };
    let driver = |l: &mut List, badge, space, kind, interrupt, requests| slots([
        // Each server prints lines of its own.
        send(TO_CONSOLE, badge),
        Supplies::range(Kind::Threads, space..space + 1),
        l.supplies.slots(BOOT_SLOTS),
        l.supplies.memory(64, false),
        l.supplies.memory(1, true),
        l.supplies.memory(1, true),
        registers(kind),
        receive(interrupt),
        receive(requests),
        l.supplies.memory(64, true),
        l.supplies.memory(64, true),
    ]);
    let caps = driver(&mut l, 10, disk_space, pci::Kind::Disk, DISK_INTERRUPT, TO_DISK);
    l.add(image!("disk"), 2, few, caps).is = Role::DiskDriver;

    // The file server has a buffer of 64 KB for each client, and uses the rest for what it has to
    // know about the disk: 640 pages for the table of handles, and half
    // of the others for the buffers. The endpoint is its own, so it decides which badges there are: one
    // for each handle.
    let for_files = 640 + if demo { 2048 } else { l.supplies.pages() / 32 + (l.supplies.pages() / 512).min(1024) * 16 };
    let caps = slots([
        send(TO_CONSOLE, 11),
        own(TO_FILES),
        send(TO_DISK, 1),
        l.supplies.memory(for_files, false),
        own(REPLY_TO_FILES),
    ]);
    l.add(image!("files"), 2, 2 * BOOT_SLOTS + for_files as usize / 32, caps).is = Role::Files;

    // The same for the second disk, which has another file system. It has a table of handles.
    let caps = driver(&mut l, 12, exchange_space, pci::Kind::Exchange, EXCHANGE_INTERRUPT, TO_EXCHANGE_DISK);
    l.add(image!("disk"), 2, few, caps).is = Role::ExchangeDriver;
    let caps = slots([
        send(TO_CONSOLE, 13),
        own(TO_EXCHANGE),
        send(TO_EXCHANGE_DISK, 1),
        l.supplies.memory(640 + if demo { 8 } else { 128 } * 16, false),
        own(REPLY_TO_EXCHANGE),
    ]);
    l.add(image!("exchange"), 2, 10 * BOOT_SLOTS, caps);

    // It needs a slot for everybody who sleeps.
    let clock_slots = l.supplies.slots.len() / 32;
    let calendar = device_tree::calendar().and_then(|address| constant(address, true));
    l.add(image!("clock"), 3, clock_slots, slots([receive(TO_CLOCK), calendar])).is = Role::Clock;

    l.add(image!("randomness"), 2, few, slots([receive(TO_RANDOMNESS)])).is = Role::Randomness;

    // The tests with the demo need no network. With it, the system would never end by itself,
    // as they expect.
    if !demo {
        let caps = slots([
            send(TO_CONSOLE, 14),
            Supplies::range(Kind::Threads, network_space..network_space + 1),
            l.supplies.slots(BOOT_SLOTS),
            // Page tables for the card, the pages for requests and answers, and buffers for packets.
            l.supplies.memory(16, false),
            page(free_page!(), true),
            page(free_page!(), true),
            registers(pci::Kind::Network),
            // It decides which badges there are, as the file server does.
            own(TO_NETWORK),
            // For each of 256 clients, what it shares with that.
            l.supplies.memory(256 * 17, true),
            None,
            l.supplies.memory(64, true),
            l.supplies.memory(64, true),
        ]);
        l.add(image!("gate"), 2, 50 * BOOT_SLOTS, caps).is = Role::NetworkDriver;

        // This one finds the addresses of other computers. It is the gate's first client.
        l.add(image!("names"), 2, 18 * BOOT_SLOTS, slots([
            send(TO_CONSOLE, 16),
            send(TO_NETWORK, 1),
            own(REPLY_TO_NAMES),
            // It lets the gate and the clock signal it there. (But the launcher owns this, and chooses badges.)
            Some(Cap { grant: true, receive: true, ..send(TO_NAMES, 1).unwrap() }),
            send(TO_CLOCK, 2),
            send(TO_RANDOMNESS, 2),
            None, None, None, None, None, None, None, None, None,
            // If it ends, for whatever reason, then the kernel signals there: see `LAST_WORDS`.
            send(NAMES_TO_LAUNCHER, 5),
        ]));
    }

    // The launcher starts programs, and gives them parts of what it has. With the demo, the
    // programs there get the largest part.
    let part = if demo { 16 } else { 1 };
    let threads = l.supplies.threads.len() / part;
    let pages = l.supplies.pages() / part as u64;
    let (own_slots, for_others) = {
        let n = l.supplies.slots.len() / part;
        (n / 3, n / 2)
    };
    let caps = slots([
        own_to_send(TO_CONSOLE, 15),
        own(TO_LAUNCHER),
        l.supplies.threads(threads),
        // Large pages have to fit.
        l.supplies.memory(if demo { pages / 512 * 512 } else { (pages - 512) / 512 * 512 }, false),
        l.supplies.endpoints(l.supplies.endpoints.len() / part),
        l.supplies.slots(for_others),
        // Programs read what the user types: from the shell, which receives there.
        own_to_send(INPUT, 3),
        // It chooses the badges there: the numbers of rights at the gate.
        if demo { None } else { own_to_send(TO_NAMES, 0) },
        // Everything on the disk, to pass on parts of that: badge 1 is the first handle.
        Some(Cap { grant: true, ..send(TO_FILES, 1).unwrap() }),
        own(REPLY_TO_LAUNCHER),
        own_to_send(TO_CLOCK, 1),
        // 11 is for its files.
        None,
        // If nobody listened there, then the launcher would wait for ever.
        if demo { None } else { send(TO_NETWORK, 0) },
        // The same for the second disk.
        Some(Cap { grant: true, ..send(TO_EXCHANGE, 1).unwrap() }),
        own_to_send(TO_RANDOMNESS, 1),
        own(NAMES_TO_LAUNCHER),
    ]);
    l.add(image!("launcher"), 2, own_slots, caps);

    // The shell cannot give programs anything: it controls no threads, and may pass on nothing but the
    // right to answer it. Even for files, it has to ask the launcher.
    l.add(image!("shell"), 2, 66 * BOOT_SLOTS, slots([
        send(TO_CONSOLE, 3),
        receive(INPUT),
        send(TO_LAUNCHER, 1),
        own(REPLY_TO_SHELL),
        send(TO_SQUARE, 2),
        if demo { None } else { receive(POWER) },
    ])).is = Role::Shell;

    if demo {
        add_demo(&mut l);
    }
    l
}

fn add_demo(l: &mut List) {
    let few = 2 * BOOT_SLOTS;
    l.add(image!("sender"), 1, few,
        slots([send(TO_CONSOLE, 1), send(TO_SQUARE, 1), own(REPLY_TO_SENDER)]));
    // It gets whatever time is left.
    l.add(image!("busy"), 0, few,
        slots([send(TO_CONSOLE, 2), send(INPUT, 2), receive(NEVER)]));
    // This one sends numbers to the next, through shared memory, which belongs to that.
    l.add(image!("producer"), 1, few, slots([None, send(TO_CONSUMER, 1), own(TO_PRODUCER)]));
    l.add(image!("consumer"), 1, few, slots([
        send(TO_CONSOLE, 4),
        receive(TO_CONSUMER),
        None,
        page(free_page!(), true),
        page(free_page!(), true),
    ]));
    // Creates and destroys other programs, or measures things, with all that is left.
    let image = if cfg!(feature = "scale") {
        image!("scale")
    } else if cfg!(feature = "bench") {
        image!("bench")
    } else {
        image!("parent")
    };
    let own_slots = l.supplies.slots.len() * 2 / 5;
    let s = &mut l.supplies;
    let caps = slots([
        send(TO_CONSOLE, 4),
        own(TO_PARENT),
        s.threads(s.threads.len()),
        memory(s.memory.start, s.pages(), false),
        s.endpoints(s.endpoints.len()),
        s.slots(s.slots.len() - own_slots),
    ]);
    l.add(image, 1, own_slots, caps);
}

fn add_hostile(l: &mut List) {
    let s = &mut l.supplies;
    let free = s.memory.start;
    let caps = slots([
        send(TO_CONSOLE, 1),
        send(TO_SQUARE, 1),
        own(REPLY_TO_SENDER),
        send(NOBODY_LISTENS, 1),
        page(free_page!(), false),
        page(free_page!(), true),
        constant(free_page!(), false),
        send(TO_VICTIM, 1),
        s.threads(2),
        memory(free, 3, false),
        memory(free + 3 * 4096, 4, false),
        s.endpoints(2),
        None,
        None,
        s.slots(20),
    ]);
    l.add(image!("hostile"), 1, BOOT_SLOTS, caps);
    // It must not print.
    l.add(image!("busy"), 0, BOOT_SLOTS, slots([]));
    // It borrows a page, and does not want to give it back.
    l.add(image!("victim"), 1, BOOT_SLOTS, slots([receive(TO_VICTIM), None, send(TO_SQUARE, 2)]));
}
