//! Arm64: a thread's saved registers, and what they mean in a system call.
//! The portable kernel uses only the functions here, never a register number.

use vstd::prelude::*;

verus! {

/// Everything a user program can see of the CPU. boot.s relies on this layout.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct Context {
    pub x: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub pstate: u64,  // flags and privilege level, restored by `eret`
    pub tls: u64,     // TPIDR_EL0: a spare register user code can write
    pub fpcr: u64,    // floating-point settings, such as how to round
    pub fpsr: u64,    // floating-point results, such as "divided by zero"
    pub v: [u128; 32],  // floating-point and vector registers
}

/// The same, as a specification sees it.
#[verifier::ext_equal]
pub struct Regs {
    pub x: Seq<u64>,
    pub sp: u64,
    pub pc: u64,
    pub pstate: u64,
    pub tls: u64,
    pub fpcr: u64,
    pub fpsr: u64,
    pub v: Seq<u128>,
}

// The system-call convention:
//   going in:    x7 which call, x0 which capability, x1 the message,
//                x3 which capability to receive the reply with (CALL only)
//     SEND, TRY_SEND and CALL can pass on a capability:
//                x4 0 for none, or 1 + the number of its slot
//                x5 what the copy allows: 1 send + 2 receive + 4 grant,
//                   or 8 to move a page: we no longer have it then. For an endpoint
//                   that we own, + 16 gives the copy the badge in x2
//     RECEIVE and CALL can accept one:
//                x6 0 for no, or 1 + the slot to put it in. That replaces a
//                   capability for an endpoint, but never one for a page
//     These have a capability in x0:
//     In MAP, UNMAP and DROP, x8 can say whose capability that is: 0 for ours, or
//     1 + the slot of our capability for another thread, which is not running
//     SIGNAL     tells whoever receives there that something happened. Never
//                waits: the endpoint remembers who signalled, but not how often
//     MAP        makes memory visible in our address space, at the address in x1.
//                x5 is what we expect: 1 if we can write + 2 if it is live,
//                + 4 to execute it, which excludes the others
//     UNMAP      undoes that
//     DROP       gives up a capability that we do not own
//     REVOKE     takes back all copies of one that we own. With 0 in x5, it
//                fails if there are any; with 1, they disappear
//     SPLIT      cuts memory that we own in two: x1 is the size of the first part,
//                in pages. The rest goes to our empty slot in x6
//     MERGE      undoes that: x1 is the slot with the part that comes after
//     These have a capability for a thread in x0. It must not be running,
//     except for STOP:
//     GIVE       passes on a capability: see x4, x5 and x6 above
//     TAKE       moves a page or a thread from its slot x1 to our slot, in x6
//     FURNISH    gives it page tables, in the memory in our slot x1. We keep that,
//                but cannot do anything else with it. Without this, nothing can be
//                mapped for the thread
//     STRIP      undoes that. Nothing may be mapped any more
//     START      at address x1, with x2 in its x0, and priority x3, which cannot
//                be higher than ours
//     JOIN       lets it into our address space, or, with x8, into that of another thread
//                that we control. It may not have any slots yet. If x8 names the thread
//                itself, then it goes back to its own address space
//     STOP       fails with WOULD_BLOCK while another core still runs it
//     EXIT       ends the current thread
//     ANSWER     is TRY_SEND, and then RECEIVE with x3 for x0, exactly as if the program
//                had made both calls itself. What came out of the first is forgotten.
//                If a more important thread took over in between, then only the first
//                has happened: x7 is TRY_SEND then, and otherwise RECEIVE
//   coming out:  x0 the result, x1 the message, x2 the sender's badge,
//                x4 1 if a capability came with the message, or else 0
pub const SEND: u64 = 1;
pub const TRY_SEND: u64 = 2;
pub const RECEIVE: u64 = 3;
pub const YIELD: u64 = 4;
pub const CALL: u64 = 5;  // send, then wait for the reply, in one step
pub const ACKNOWLEDGE: u64 = 6;  // the device was served: allow its next interrupt

pub const MAP: u64 = 7;
pub const UNMAP: u64 = 8;
pub const DROP: u64 = 9;
pub const REVOKE: u64 = 10;
pub const SIGNAL: u64 = 11;
pub const GIVE: u64 = 12;
pub const TAKE: u64 = 13;
pub const START: u64 = 14;
pub const STOP: u64 = 15;
pub const EXIT: u64 = 16;
pub const SPLIT: u64 = 17;
pub const MERGE: u64 = 18;
pub const FURNISH: u64 = 19;
pub const STRIP: u64 = 20;
pub const OPEN: u64 = 21;    // make a spare endpoint usable
pub const CLOSE: u64 = 22;   // undo that
pub const EQUIP: u64 = 23;   // give a thread slots for capabilities
pub const UNEQUIP: u64 = 24; // take them back
pub const ANSWER: u64 = 25;  // reply to a client, and wait for the next request

pub const JOIN: u64 = 26;    // let a thread into an address space

pub const OK: u64 = 0;
pub const WOULD_BLOCK: u64 = 1;
pub const BAD_CALL: u64 = 2;
pub const NO_CAPABILITY: u64 = 3;
pub const REPLY_BUSY: u64 = 4;  // sent, but others are sending to our reply endpoint
pub const CANNOT_MAP: u64 = 5;  // bad address, something is there already, or
                                // there is no room for page tables
pub const IN_USE: u64 = 6;      // the page is lent, or mapped, in a way that prevents this
pub const REVOKED: u64 = 7;     // the endpoint's owner revoked it while we waited
pub const UNFINISHED: u64 = 8;  // there is more to do: make the same call again

/// Which capability to pass on, and with which of its rights.
#[derive(Clone, Copy)]
pub struct Pass {
    pub slot: u64,
    pub send: bool,
    pub receive: bool,
    pub grant: bool,
    pub whole: bool,  // move it instead
    pub badge: Option<u64>,  // give the copy this badge instead of ours
}

#[derive(Clone, Copy)]
pub enum Request {
    Send { slot: u64, msg: u64, wait: bool, pass: Option<Pass> },
    Receive { slot: u64, into: Option<u64> },
    Yield,
    Call { slot: u64, msg: u64, reply_slot: u64, pass: Option<Pass>, into: Option<u64> },
    Acknowledge { slot: u64 },
    Map { target: Option<u64>, slot: u64, address: u64, write: bool, live: bool, exec: bool },
    Unmap { target: Option<u64>, slot: u64 },
    Drop { target: Option<u64>, slot: u64 },
    Revoke { slot: u64, force: bool },
    Signal { slot: u64 },
    Give { thread: u64, pass: Option<Pass>, into: Option<u64> },
    Take { thread: u64, slot: u64, into: Option<u64> },
    Start { thread: u64, pc: u64, argument: u64, priority: u64 },
    Stop { thread: u64 },
    Exit,
    Split { slot: u64, at: u64, into: Option<u64> },
    Merge { slot: u64, other: u64 },
    Furnish { thread: u64, slot: u64 },
    Strip { thread: u64, slot: u64 },
    Open { slot: u64, badge: u64 },
    Close { slot: u64 },
    Equip { thread: u64, slot: u64 },
    Unequip { thread: u64 },
    Join { thread: u64, target: Option<u64> },
    Unknown,
}

pub open spec fn pass(r: Regs) -> Option<Pass> {
    if r.x[4] == 0 { None } else {
        Some(Pass {
            slot: (r.x[4] - 1) as u64,
            send: r.x[5] & 1 != 0,
            receive: r.x[5] & 2 != 0,
            grant: r.x[5] & 4 != 0,
            whole: r.x[5] & 8 != 0,
            badge: if r.x[5] & 16 != 0 { Some(r.x[2]) } else { None },
        })
    }
}

pub open spec fn into(r: Regs) -> Option<u64> {
    if r.x[6] == 0 { None } else { Some((r.x[6] - 1) as u64) }
}

pub open spec fn target(r: Regs) -> Option<u64> {
    if r.x[8] == 0 { None } else { Some((r.x[8] - 1) as u64) }
}

/// The registers of a thread that starts at `pc`: all zero, in user mode, with
/// ordinary interrupts on, and the other three kinds off.
pub open spec fn fresh(pc: u64) -> Regs {
    Regs {
        x: Seq::new(31, |i: int| 0u64), sp: 0, pc, pstate: 0x340, tls: 0, fpcr: 0, fpsr: 0,
        v: Seq::new(32, |i: int| 0u128),
    }
}

pub proof fn lemma_fresh(pc: u64)
    ensures user_mode(fresh(pc)),
{
    assert(0x340u64 & 0x9f == 0) by (bit_vector);
}

pub open spec fn request(r: Regs) -> Request {
    let (slot, msg) = (r.x[0], r.x[1]);
    if r.x[7] == SEND { Request::Send { slot, msg, wait: true, pass: pass(r) } }
    else if r.x[7] == TRY_SEND { Request::Send { slot, msg, wait: false, pass: pass(r) } }
    else if r.x[7] == RECEIVE { Request::Receive { slot, into: into(r) } }
    else if r.x[7] == YIELD { Request::Yield }
    else if r.x[7] == CALL {
        Request::Call { slot, msg, reply_slot: r.x[3], pass: pass(r), into: into(r) }
    }
    else if r.x[7] == ACKNOWLEDGE { Request::Acknowledge { slot: r.x[0] } }
    else if r.x[7] == MAP {
        Request::Map {
            target: target(r), slot, address: msg, write: r.x[5] & 1 != 0,
            live: r.x[5] & 2 != 0, exec: r.x[5] & 4 != 0,
        }
    }
    else if r.x[7] == UNMAP { Request::Unmap { target: target(r), slot } }
    else if r.x[7] == DROP { Request::Drop { target: target(r), slot } }
    else if r.x[7] == REVOKE { Request::Revoke { slot, force: r.x[5] & 1 != 0 } }
    else if r.x[7] == SIGNAL { Request::Signal { slot } }
    else if r.x[7] == GIVE { Request::Give { thread: slot, pass: pass(r), into: into(r) } }
    else if r.x[7] == TAKE { Request::Take { thread: slot, slot: msg, into: into(r) } }
    else if r.x[7] == START {
        Request::Start { thread: slot, pc: msg, argument: r.x[2], priority: r.x[3] }
    }
    else if r.x[7] == STOP { Request::Stop { thread: slot } }
    else if r.x[7] == EXIT { Request::Exit }
    else if r.x[7] == SPLIT { Request::Split { slot, at: msg, into: into(r) } }
    else if r.x[7] == MERGE { Request::Merge { slot, other: msg } }
    else if r.x[7] == FURNISH { Request::Furnish { thread: slot, slot: msg } }
    else if r.x[7] == STRIP { Request::Strip { thread: slot, slot: msg } }
    else if r.x[7] == OPEN { Request::Open { slot, badge: msg } }
    else if r.x[7] == CLOSE { Request::Close { slot } }
    else if r.x[7] == EQUIP { Request::Equip { thread: slot, slot: msg } }
    else if r.x[7] == UNEQUIP { Request::Unequip { thread: slot } }
    else if r.x[7] == JOIN { Request::Join { thread: slot, target: target(r) } }
    else { Request::Unknown }
}

pub open spec fn message(r: Regs) -> u64 { r.x[1] }

pub open spec fn badge(r: Regs) -> u64 { r.x[2] }

pub open spec fn with_message(r: Regs, m: u64, badge: u64, gift: bool) -> Regs {
    Regs { x: r.x.update(1, m).update(2, badge).update(4, if gift { 1 } else { 0 }), ..r }
}

pub open spec fn with_result(r: Regs, v: u64) -> Regs { Regs { x: r.x.update(0, v), ..r } }

/// The two calls that ANSWER stands for: a program could make them itself.
pub open spec fn first_call(r: Regs) -> Regs { Regs { x: r.x.update(7, TRY_SEND), ..r } }

pub open spec fn second_call(r: Regs) -> Regs {
    Regs { x: r.x.update(0, r.x[3]).update(7, RECEIVE), ..r }
}

/// Restoring this state enters user mode (EL0), never the kernel's EL1, and
/// with interrupts on (bit 7 clear), so the timer can always take over.
pub open spec fn user_mode(r: Regs) -> bool { r.x.len() == 31 && r.pstate & 0x9f == 0 }

impl Context {
    pub open spec fn view(self) -> Regs {
        Regs {
            x: self.x@, sp: self.sp, pc: self.pc, pstate: self.pstate, tls: self.tls,
            fpcr: self.fpcr, fpsr: self.fpsr, v: self.v@,
        }
    }

    /// A program about to execute its first instruction, at `pc`.
    pub fn starting_at(pc: u64) -> (c: Context)
        ensures
            c@ == fresh(pc), user_mode(c@), c@.pc == pc, c@.x =~= Seq::new(31, |i: int| 0u64),
            c@.fpcr == 0, c@.fpsr == 0, c@.v =~= Seq::new(32, |i: int| 0u128),
    {
        assert(0x340u64 & 0x9f == 0) by (bit_vector);
        // 0x340: EL0, ordinary interrupts on, the other three kinds off.
        let c = Context {
            x: [0; 31], sp: 0, pc, pstate: 0x340, tls: 0, fpcr: 0, fpsr: 0, v: [0; 32],
        };
        assert(c@ =~= fresh(pc));
        c
    }

    pub fn is_user_mode(&self) -> (b: bool)
        ensures b == user_mode(self@),
    {
        self.pstate & 0x9f == 0
    }

    /// Is this a server that takes requests? See `is_serving` in ipc.rs.
    pub fn is_receive(&self) -> (b: bool)
        requires user_mode(self@),
        ensures b == (self@.x[7] == RECEIVE),
    {
        self.x[7] == RECEIVE
    }

    pub fn is_answer(&self) -> (b: bool)
        ensures b == (self@.x[7] == ANSWER),
    {
        self.x[7] == ANSWER
    }

    pub fn set_first_call(&mut self)
        requires user_mode(old(self)@),
        ensures final(self)@ == first_call(old(self)@), user_mode(final(self)@),
    {
        self.x[7] = TRY_SEND;
        assert(self@ =~= first_call(old(self)@));
    }

    pub fn set_second_call(&mut self)
        requires user_mode(old(self)@),
        ensures final(self)@ == second_call(old(self)@), user_mode(final(self)@),
    {
        self.x[0] = self.x[3];
        self.x[7] = RECEIVE;
        assert(self@ =~= second_call(old(self)@));
    }

    pub fn request(&self) -> (r: Request)
        ensures r == request(self@),
    {
        let (slot, msg, rights) = (self.x[0], self.x[1], self.x[5]);
        let pass = if self.x[4] == 0 { None } else {
            Some(Pass {
                slot: self.x[4] - 1,
                send: rights & 1 != 0,
                receive: rights & 2 != 0,
                grant: rights & 4 != 0,
                whole: rights & 8 != 0,
                badge: if rights & 16 != 0 { Some(self.x[2]) } else { None },
            })
        };
        let into = if self.x[6] == 0 { None } else { Some(self.x[6] - 1) };
        let target = if self.x[8] == 0 { None } else { Some(self.x[8] - 1) };
        if self.x[7] == SEND { Request::Send { slot, msg, wait: true, pass } }
        else if self.x[7] == TRY_SEND { Request::Send { slot, msg, wait: false, pass } }
        else if self.x[7] == RECEIVE { Request::Receive { slot, into } }
        else if self.x[7] == YIELD { Request::Yield }
        else if self.x[7] == CALL {
            Request::Call { slot, msg, reply_slot: self.x[3], pass, into }
        }
        else if self.x[7] == ACKNOWLEDGE { Request::Acknowledge { slot } }
        else if self.x[7] == MAP {
            Request::Map {
                target, slot, address: msg, write: rights & 1 != 0,
                live: rights & 2 != 0, exec: rights & 4 != 0,
            }
        }
        else if self.x[7] == UNMAP { Request::Unmap { target, slot } }
        else if self.x[7] == DROP { Request::Drop { target, slot } }
        else if self.x[7] == REVOKE { Request::Revoke { slot, force: rights & 1 != 0 } }
        else if self.x[7] == SIGNAL { Request::Signal { slot } }
        else if self.x[7] == GIVE { Request::Give { thread: slot, pass, into } }
        else if self.x[7] == TAKE { Request::Take { thread: slot, slot: msg, into } }
        else if self.x[7] == START {
            Request::Start { thread: slot, pc: msg, argument: self.x[2], priority: self.x[3] }
        }
        else if self.x[7] == STOP { Request::Stop { thread: slot } }
        else if self.x[7] == EXIT { Request::Exit }
        else if self.x[7] == SPLIT { Request::Split { slot, at: msg, into } }
        else if self.x[7] == MERGE { Request::Merge { slot, other: msg } }
        else if self.x[7] == FURNISH { Request::Furnish { thread: slot, slot: msg } }
        else if self.x[7] == STRIP { Request::Strip { thread: slot, slot: msg } }
        else if self.x[7] == OPEN { Request::Open { slot, badge: msg } }
        else if self.x[7] == CLOSE { Request::Close { slot } }
        else if self.x[7] == EQUIP { Request::Equip { thread: slot, slot: msg } }
        else if self.x[7] == UNEQUIP { Request::Unequip { thread: slot } }
        else if self.x[7] == JOIN { Request::Join { thread: slot, target } }
        else { Request::Unknown }
    }

    pub fn message(&self) -> (m: u64)
        ensures m == message(self@),
    {
        self.x[1]
    }

    pub fn badge(&self) -> (b: u64)
        ensures b == badge(self@),
    {
        self.x[2]
    }

    pub fn set_message(&mut self, m: u64, badge: u64, gift: bool)
        ensures final(self)@ == with_message(old(self)@, m, badge, gift),
    {
        self.x[1] = m;
        self.x[2] = badge;
        self.x[4] = if gift { 1 } else { 0 };
        assert(self@ =~= with_message(old(self)@, m, badge, gift));
    }

    pub fn set_result(&mut self, v: u64)
        ensures final(self)@ == with_result(old(self)@, v),
    {
        self.x[0] = v;
        assert(self@ =~= with_result(old(self)@, v));
    }
}

} // verus!
