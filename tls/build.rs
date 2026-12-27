//! The library `ring` comes with fast code in assembly language for Arm. But its own build script
//! only uses that for operating systems that it knows. So this builds the same files, as they
//! are, for a system without any.
use std::path::PathBuf;
use std::process::Command;

const RING: &str = "ring-0.17.14";
const FILES: &[&str] = &[
    "aesv8-armx", "aesv8-gcm-armv8", "armv8-mont", "chacha-armv8", "chacha20_poly1305_armv8",
    "ghash-neon-armv8", "ghashv8-armx", "p256-armv8-asm", "sha256-armv8", "sha512-armv8", "vpaes-armv8",
];

/// Where cargo has put the source of `ring`.
fn ring() -> PathBuf {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap() + "/Cargo.toml";
    let output = Command::new(std::env::var("CARGO").unwrap())
        .args(["metadata", "--format-version", "1", "--offline", "--manifest-path", &manifest])
        .args(["--filter-platform", &std::env::var("TARGET").unwrap()])
        .output().expect("cannot run cargo");
    let text = String::from_utf8(output.stdout).unwrap();
    let end = format!("/{RING}/Cargo.toml\"");
    let at = text.find(&end).unwrap_or_else(|| {
        panic!("cannot find {RING}: {}", String::from_utf8_lossy(&output.stderr))
    });
    let start = text[..at].rfind('"').unwrap() + 1;
    PathBuf::from(&text[start..at]).join(RING)
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=include");
    if std::env::var("CARGO_CFG_TARGET_OS").unwrap() != "none" {
        return;
    }
    let folder = ring().join("pregenerated");
    cc::Build::new()
        .files(FILES.iter().map(|f| folder.join(format!("{f}-linux64.S"))))
        .include(&folder)
        .include(folder.parent().unwrap().join("include"))
        .compile("ring_assembly");
}
