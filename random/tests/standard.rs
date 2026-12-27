//! The proof says that we compute what the specification says. This checks that it says what
//! the standard does: with examples from RFC 8439.
use random::{block, Random};

fn words<const N: usize>(hex: &str) -> [u32; N] {
    let digits: String = hex.split_whitespace().collect();
    assert_eq!(digits.len(), 8 * N);
    core::array::from_fn(|i| u32::from_str_radix(&digits[8 * i..8 * i + 8], 16).unwrap().swap_bytes())
}

const KEY: &str = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f";

/// Section 2.3.2.
#[test]
fn example_from_the_text() {
    let expected = words("
        10f1e7e4 d13b5915 500fdd1f a32071c4 c7d1f4c7 33c06803 0422aa9a c3d46c4e
        d2826446 079faa09 14c2d705 d98b02a2 b5129cd1 de164eb9 cbd083e8 a2503c4e");
    assert_eq!(block(&words(KEY), 1, &words("000000090000004a00000000")), expected);
}

/// Appendix A.1, number 1.
#[test]
fn example_with_zeros() {
    let expected = words("
        76b8e0ad a0f13d90 405d6ae5 5386bd28 bdd219b8 a08ded1a a836efcc 8b770dc7
        da41597c 5157488d 7724e03f b8d84a37 6a43b8f4 1518a11c c387b669 b2ee6586");
    assert_eq!(block(&[0; 8], 0, &[0; 3]), expected);
}

/// The key of every block is the first half of the block before.
#[test]
fn generator() {
    let mut key = words(KEY);
    let mut random = Random::new(key);
    for _ in 0..1000 {
        let b = block(&key, 0, &[0; 3]);
        key.copy_from_slice(&b[..8]);
        for word in &b[8..] {
            assert_eq!(random.next(), *word);
        }
    }
}
