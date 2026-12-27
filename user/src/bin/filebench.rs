//! Measures the file server: `filebench`.
#![no_std]
#![no_main]
use user::session::{self, CLOCK};
use user::{exit, println};
#[no_mangle]
extern "C" fn main() -> ! {
    let mut f = session::files().unwrap();
    static DATA: [u8; 1 << 20] = [7; 1 << 20];
    static mut BACK: [u8; 1 << 20] = [0; 1 << 20];
    let back = unsafe { &mut *(&raw mut BACK) };
    let ms = |t: u64| (CLOCK.now().unwrap() - t) / 1000;
    let t = CLOCK.now().unwrap();
    f.write("big", &DATA).unwrap();
    println!("write 1 MB: {} us", ms(t));
    let t = CLOCK.now().unwrap();
    assert_eq!(f.read("big", 0, back), Ok(1 << 20));
    println!("read 1 MB: {} us", ms(t));
    let t = CLOCK.now().unwrap();
    for i in 0..100u8 { f.write(core::str::from_utf8(&[b'a' + i / 26, b'a' + i % 26]).unwrap(), b"small").unwrap(); }
    println!("100 small files: {} us", ms(t));
    let t = CLOCK.now().unwrap();
    for _ in 0..1000 { f.size("ab").unwrap(); }
    println!("1000 times size: {} us", ms(t));
    let t = CLOCK.now().unwrap();
    f.remove("big").unwrap();
    println!("remove 1 MB: {} us", ms(t));
    exit()
}
