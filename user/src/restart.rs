//! How a server starts again after a mistake.
//!
//! When one of our checks fails, Rust calls this a panic, and the program cannot go on from there. But it still has
//! all its rights, and nobody else may give it new ones: the kernel's theorems need that nobody has power over the
//! file server and the gate. So it does this by itself: it refuses the request that it was busy with, puts its
//! variables back to what they were at the very beginning, and runs from there. Its clients only see that
//! it has forgotten them.
//!
//! This does not help against faults, such as when the stack is too small. Safe Rust has no others.
use crate::{give_up, page_call, stop, Sender};
use core::arch::{asm, global_asm};
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

/// Everything that stays. The linker scripts put it where nothing else is.
#[repr(C)]
struct Kept {
    /// What the program got when it started: the code below knows that these are the first.
    arguments: [AtomicU64; 8],
    /// How often it has started again: ever, and since it last served somebody.
    starts: AtomicU64,
    tries: AtomicU64,
    /// How many slots we have to look at, or 0 if we cannot start again.
    slots: AtomicU64,
    /// Where the capability for the current request is, and how to refuse it.
    reply: AtomicU64,
    refusal: AtomicU64,
    /// The name, for messages: where it is, and its length.
    name: [AtomicU64; 2],
    /// For the tests: see `perhaps_fail`.
    received: AtomicU64,
    numbers: [AtomicU64; 2],
}

#[no_mangle]
#[link_section = ".keep"]
static KEPT: Kept = Kept {
    arguments: [const { AtomicU64::new(0) }; 8], starts: AtomicU64::new(0), tries: AtomicU64::new(0), slots: AtomicU64::new(0),
    reply: AtomicU64::new(0), refusal: AtomicU64::new(0),
    name: [const { AtomicU64::new(0) }; 2], received: AtomicU64::new(0), numbers: [const { AtomicU64::new(0) }; 2],
};

// The linker scripts say where the variables are that begin with some value, those that begin with zeros, and
// where there is room for a copy of the first kind. We make that before anything has changed.
global_asm!(
    ".text",
    ".global _start",
    "_start:",
    "adrp x9, __stack_top", // x0 to x7 are arguments from whoever started us
    "add  x9, x9, :lo12:__stack_top",
    "mov  sp, x9",
    "adrp x9, KEPT",
    "add  x9, x9, :lo12:KEPT",
    "stp  x0, x1, [x9]",
    "stp  x2, x3, [x9, #16]",
    "stp  x4, x5, [x9, #32]",
    "stp  x6, x7, [x9, #48]",
    "adrp x9, __init_start",
    "add  x9, x9, :lo12:__init_start",
    "adrp x10, __init_end",
    "add  x10, x10, :lo12:__init_end",
    "adrp x11, __init_copy",
    "add  x11, x11, :lo12:__init_copy",
    "1:",
    "cmp  x9, x10",
    "b.hs 2f",
    "ldp  x12, x13, [x9], #16",
    "stp  x12, x13, [x11], #16",
    "b    1b",
    "2:",
    "bl   main",
    "brk  #0",
    ".global start_again",
    "start_again:",
    "adrp x9, __stack_top",
    "add  x9, x9, :lo12:__stack_top",
    "mov  sp, x9",
    "adrp x9, __init_start",
    "add  x9, x9, :lo12:__init_start",
    "adrp x10, __init_end",
    "add  x10, x10, :lo12:__init_end",
    "adrp x11, __init_copy",
    "add  x11, x11, :lo12:__init_copy",
    "3:",
    "cmp  x9, x10",
    "b.hs 4f",
    "ldp  x12, x13, [x11], #16",
    "stp  x12, x13, [x9], #16",
    "b    3b",
    "4:",
    "adrp x10, __zero_end",
    "add  x10, x10, :lo12:__zero_end",
    "5:",
    "cmp  x9, x10",
    "b.hs 6f",
    "stp  xzr, xzr, [x9], #16",
    "b    5b",
    "6:",
    "adrp x9, KEPT",
    "add  x9, x9, :lo12:KEPT",
    "ldp  x0, x1, [x9]",
    "ldp  x2, x3, [x9, #16]",
    "ldp  x4, x5, [x9, #32]",
    "ldp  x6, x7, [x9, #48]",
    "bl   main",
    "brk  #0",
);

/// As a refusal: a signal, for servers where every number can be an answer.
pub const SIGNAL: u64 = 0;

/// From now on, we can start again: our memory is cut into its pieces, and will not be cut again. We have so
/// many slots, and in this one is the capability for answering the current request, if there is one. If we fail, then
/// whoever waits for that gets this refusal.
pub fn is_possible(name: &'static str, slots: usize, reply: Sender, refusal: u64) {
    KEPT.name[0].store(name.as_ptr() as u64, SeqCst);
    KEPT.name[1].store(name.len() as u64, SeqCst);
    KEPT.reply.store(reply.0, SeqCst);
    KEPT.refusal.store(refusal, SeqCst);
    KEPT.slots.store(slots as u64, SeqCst);
}

/// Have we done that? Then nobody else has touched our capabilities since, but others may still have what we lent them.
pub fn has_happened() -> bool { KEPT.starts.load(SeqCst) > 0 }

/// How often we have started again since we last served somebody.
pub fn tries() -> u64 { KEPT.tries.load(SeqCst) }

/// We have failed twice in a row, without serving anybody in between. A third time would not be better.
pub fn is_hopeless() -> bool { tries() > 1 }

/// Everything works, or it is worth trying again.
pub fn there_is_hope() { KEPT.tries.store(0, SeqCst); }

/// Remember this number, unless we have a larger one there already.
pub fn keep(which: usize, number: u64) { KEPT.numbers[which].fetch_max(number, SeqCst); }

pub fn kept(which: usize) -> u64 { KEPT.numbers[which].load(SeqCst) }

/// What the program gets as its arguments the next time.
pub fn set_arguments(from: usize, numbers: &[u64]) {
    for (old, new) in KEPT.arguments[from..].iter().zip(numbers) { old.store(*new, SeqCst); }
}

/// Start again, if we can.
pub fn now() -> ! {
    let slots = KEPT.slots.load(SeqCst);
    if slots == 0 { stop(); }
    let client = Sender(KEPT.reply.load(SeqCst));
    // We never wait, and if nobody waits for this, then nothing happens.
    let _ = match KEPT.refusal.load(SeqCst) { SIGNAL => client.signal(), number => client.try_send(number) };
    let _ = give_up(client.0);
    // We see none of our memory any more, apart from the program itself.
    for slot in 0..slots { let _ = page_call(8, slot, 0, 0); }
    KEPT.starts.fetch_add(1, SeqCst);
    KEPT.tries.fetch_add(1, SeqCst);
    extern "C" { fn start_again(); }
    // Safe because this forgets everything that there is, and nobody else runs here.
    unsafe { asm!("b {}", sym start_again, options(noreturn)) }
}

/// The name from `is_possible`, which was a constant.
fn name() -> &'static str {
    let [at, length] = [0, 1].map(|i| KEPT.name[i].load(SeqCst) as usize);
    if length == 0 { return ""; }
    unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(at as *const u8, length)) }
}

pub(crate) fn after_panic() -> ! {
    if KEPT.slots.load(SeqCst) > 0 { println!("the {} is starting again", name()); }
    now()
}

/// For the tests: some programs fail at every so many-th message, in the middle of whatever they are doing. Which
/// ones, and when, is in the variable `FRAGILE` when we are built, as in `file server:50,clock:7`.
pub(crate) fn perhaps_fail() {
    let Some(who) = option_env!("FRAGILE") else { return };
    if KEPT.slots.load(SeqCst) == 0 { return; }
    let every = who.split(',').filter_map(|w| w.split_once(':')).find(|(n, _)| *n == name()).and_then(|(_, n)| n.parse::<u64>().ok());
    let Some(every) = every else { return };
    if (KEPT.received.fetch_add(1, SeqCst) + 1) % every == 0 { panic!("this is a test"); }
}
