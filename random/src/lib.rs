//! Verified. Turns a secret seed of 32 bytes into as many random numbers as one likes.
//!
//! It uses ChaCha20, as described in RFC 8439. The first half of this file says what that is,
//! in the language of proofs, and one can compare it with the RFC. The second half computes it
//! fast, and Verus checks that the results are always the same.
//!
//! What is not proved, here or anywhere: that nobody who does not know the seed can tell these
//! numbers from truly random ones. People have tried to for many years, without success.
//!
//! The numbers that we have given out are erased, and so are the keys that they came from. So
//! whoever breaks into our memory cannot find out what we have given to others before. (That is
//! about this structure: we cannot say what the compiler leaves in registers, or on the stack.)
#![no_std]

use vstd::prelude::*;

verus! {

// ------------------------------------------------------- What ChaCha20 is

/// Section 2.1: the "quarter round" mixes four of the 16 words.
pub open spec fn quarter_spec(s: Seq<u32>, a: int, b: int, c: int, d: int) -> Seq<u32> {
    let s = half_spec(s, a, b, c, d, 16, 12);
    half_spec(s, a, b, c, d, 8, 7)
}

/// `a += b; d ^= a; d <<<= n; c += d; b ^= c; b <<<= m`
pub open spec fn half_spec(s: Seq<u32>, a: int, b: int, c: int, d: int, n: u32, m: u32) -> Seq<u32> {
    let s = s.update(a, s[a].wrapping_add(s[b]));
    let s = s.update(d, (s[d] ^ s[a]).rotate_left(n));
    let s = s.update(c, s[c].wrapping_add(s[d]));
    s.update(b, (s[b] ^ s[c]).rotate_left(m))
}

/// Section 2.3: the words form a square. This mixes each column, and then each diagonal.
pub open spec fn double_round_spec(s: Seq<u32>) -> Seq<u32> {
    let s = quarter_spec(s, 0, 4, 8, 12);
    let s = quarter_spec(s, 1, 5, 9, 13);
    let s = quarter_spec(s, 2, 6, 10, 14);
    let s = quarter_spec(s, 3, 7, 11, 15);
    let s = quarter_spec(s, 0, 5, 10, 15);
    let s = quarter_spec(s, 1, 6, 11, 12);
    let s = quarter_spec(s, 2, 7, 8, 13);
    quarter_spec(s, 3, 4, 9, 14)
}

pub open spec fn rounds_spec(s: Seq<u32>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 { s } else { double_round_spec(rounds_spec(s, (n - 1) as nat)) }
}

/// "expand 32-byte k", the key, which block this is, and a number that is used once.
pub open spec fn start_spec(key: Seq<u32>, counter: u32, nonce: Seq<u32>) -> Seq<u32> {
    seq![0x61707865u32, 0x3320646e, 0x79622d32, 0x6b206574] + key + seq![counter] + nonce
}

pub open spec fn block_spec(key: Seq<u32>, counter: u32, nonce: Seq<u32>) -> Seq<u32> {
    let start = start_spec(key, counter, nonce);
    let end = rounds_spec(start, 10);
    Seq::new(16, |i: int| end[i].wrapping_add(start[i]))
}

// ------------------------------------------------------- What we give out

/// Each key makes one block. Half of that is the next key.
pub open spec fn key_spec(seed: Seq<u32>, n: nat) -> Seq<u32>
    decreases n, 0nat,
{
    if n == 0 { seed } else { whole_spec(seed, (n - 1) as nat).subrange(0, 8) }
}

pub open spec fn whole_spec(seed: Seq<u32>, n: nat) -> Seq<u32>
    decreases n, 1nat,
{
    block_spec(key_spec(seed, n), 0, seq![0u32, 0, 0])
}

/// The other half is for others: this is word `k` of all that we ever give out.
pub open spec fn word_spec(seed: Seq<u32>, k: nat) -> u32 {
    whole_spec(seed, k / 8)[8 + k as int % 8]
}

// --------------------------------------------------------- How we do that

fn half(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, n: u32, m: u32)
    requires a < 16, b < 16, c < 16, d < 16,
    ensures final(s)@ == half_spec(old(s)@, a as int, b as int, c as int, d as int, n, m),
{
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(n);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(m);
}

fn quarter(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize)
    requires a < 16, b < 16, c < 16, d < 16,
    ensures final(s)@ == quarter_spec(old(s)@, a as int, b as int, c as int, d as int),
{
    half(s, a, b, c, d, 16, 12);
    half(s, a, b, c, d, 8, 7);
}

fn double_round(s: &mut [u32; 16])
    ensures final(s)@ == double_round_spec(old(s)@),
{
    hide(quarter_spec);
    quarter(s, 0, 4, 8, 12);
    quarter(s, 1, 5, 9, 13);
    quarter(s, 2, 6, 10, 14);
    quarter(s, 3, 7, 11, 15);
    quarter(s, 0, 5, 10, 15);
    quarter(s, 1, 6, 11, 12);
    quarter(s, 2, 7, 8, 13);
    quarter(s, 3, 4, 9, 14);
}

/// 64 bytes, as 16 words. The bytes of each word begin with the lowest.
pub fn block(k: &[u32; 8], counter: u32, n: &[u32; 3]) -> (result: [u32; 16])
    ensures result@ == block_spec(k@, counter, n@),
{
    hide(double_round_spec);
    let start: [u32; 16] = [
        0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
        k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7], counter, n[0], n[1], n[2],
    ];
    assert(start@ =~= start_spec(k@, counter, n@));
    let mut s = start;
    let mut i: usize = 0;
    while i < 10
        invariant i <= 10, s@ == rounds_spec(start@, i as nat),
        decreases 10 - i,
    {
        double_round(&mut s);
        i += 1;
    }
    let ghost end = s@;
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16, end.len() == 16,
            forall|l: int| 0 <= l < j ==> #[trigger] s@[l] == end[l].wrapping_add(start@[l]),
            forall|l: int| j <= l < 16 ==> #[trigger] s@[l] == end[l],
        decreases 16 - j,
    {
        s[j] = s[j].wrapping_add(start[j]);
        j += 1;
    }
    assert(s@ =~= block_spec(k@, counter, n@));
    s
}

/// Gives out random numbers. It never runs out of them.
pub struct Random {
    key: [u32; 8],
    /// What is ready to give out: the words from `used` on. The others are 0.
    ready: [u32; 8],
    used: usize,
    /// For the proof: where all of this came from, and how many words we have given out.
    #[allow(dead_code)]
    seed: Ghost<Seq<u32>>,
    #[allow(dead_code)]
    given: Ghost<nat>,
}

impl Random {
    pub closed spec fn seed(self) -> Seq<u32> { self.seed@ }

    pub closed spec fn given(self) -> nat { self.given@ }

    /// How many keys there have been before this one.
    pub closed spec fn keys(self) -> nat {
        (self.given@ + (8 - self.used)) as nat / 8
    }

    pub closed spec fn inv(self) -> bool {
        &&& self.used <= 8
        &&& (self.given@ + (8 - self.used)) % 8 == 0
        &&& self.key@ == key_spec(self.seed@, self.keys())
        // We keep nothing that we have given out,
        &&& forall|i: int| 0 <= i < self.used ==> self.ready@[i] == 0
        // and the rest is what comes next.
        &&& forall|i: int| self.used <= i < 8 ==>
                #[trigger] self.ready@[i] == word_spec(self.seed@, (self.given@ + i - self.used) as nat)
    }

    /// All that we remember: 16 words.
    pub closed spec fn memory(self) -> Seq<u32> { self.key@ + self.ready@ }

    pub fn new(seed: [u32; 8]) -> (r: Random)
        ensures r.inv(), r.seed() == seed@, r.given() == 0,
    {
        Random { key: seed, ready: [0; 8], used: 8, seed: Ghost(seed@), given: Ghost(0) }
    }

    fn refill(&mut self)
        requires old(self).inv(), old(self).used == 8,
        ensures
            final(self).inv(), final(self).used == 0,
            final(self).seed() == old(self).seed(), final(self).given() == old(self).given(),
    {
        hide(block_spec);
        let ghost n = self.keys();
        let new = block(&self.key, 0, &[0, 0, 0]);
        assert([0u32, 0, 0]@ =~= seq![0u32, 0, 0]);
        assert(new@ == whole_spec(self.seed@, n));
        self.key = [new[0], new[1], new[2], new[3], new[4], new[5], new[6], new[7]];
        self.ready = [new[8], new[9], new[10], new[11], new[12], new[13], new[14], new[15]];
        self.used = 0;
        proof {
            assert(self.keys() == n + 1);
            assert(self.key@ =~= whole_spec(self.seed@, n).subrange(0, 8));
            assert forall|i: int| 0 <= i < 8 implies
                #[trigger] self.ready@[i] == word_spec(self.seed@, (self.given@ + i) as nat)
            by {
                assert((self.given@ + i) as nat / 8 == n);
                assert((self.given@ + i) as nat % 8 == i);
            }
        }
    }

    /// The next word. Each place in the long list `word_spec` is given out once, in order.
    pub fn next(&mut self) -> (word: u32)
        requires old(self).inv(),
        ensures
            final(self).inv(), final(self).seed() == old(self).seed(),
            word == word_spec(old(self).seed(), old(self).given()),
            final(self).given() == old(self).given() + 1,
    {
        hide(key_spec);
        hide(word_spec);
        if self.used == 8 {
            self.refill();
        }
        let ghost before = *self;
        let i = self.used;
        let word = self.ready[i];
        assert(word == word_spec(self.seed@, (self.given@ + i - self.used) as nat));
        self.ready[i] = 0;
        self.used = i + 1;
        proof {
            self.given@ = self.given@ + 1;
            assert forall|j: int| self.used <= j < 8 implies
                #[trigger] self.ready@[j] == word_spec(self.seed@, (self.given@ + j - self.used) as nat)
            by { assert(self.ready@[j] == before.ready@[j]); }
        }
        word
    }
}

/// Whoever learns all that we remember, learns nothing but what comes later: it can be computed
/// from a key that is newer than all blocks from which we have given out something, and from
/// words that we have not given out.
pub proof fn theorem_forgets_what_it_gave(r: Random)
    requires r.inv(),
    ensures
        r.memory().len() == 16,
        r.memory().subrange(0, 8) == key_spec(r.seed(), r.keys()),
        // Word `k` comes from the block of key `k / 8`.
        forall|k: nat| k < r.given() ==> #[trigger] (k / 8) < r.keys(),
        forall|i: int| 8 <= i < 16 ==> #[trigger] r.memory()[i] == 0
            || exists|k: nat| k >= r.given() && r.memory()[i] == word_spec(r.seed(), k),
{
    assert(r.memory().subrange(0, 8) =~= r.key@);
    assert forall|i: int| 8 <= i < 16 implies #[trigger] r.memory()[i] == 0
        || exists|k: nat| k >= r.given() && r.memory()[i] == word_spec(r.seed(), k)
    by {
        assert(r.memory()[i] == r.ready@[i - 8]);
        if i - 8 >= r.used {
            let k = (r.given@ + (i - 8) - r.used) as nat;
            assert(k >= r.given() && r.memory()[i] == word_spec(r.seed(), k));
        }
    }
}

} // verus!
