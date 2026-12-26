//! The shell: reads a number and prints its square.
#![no_std]
#![no_main]

use user::{print, println, stop, Receiver, Sender};

const KEYS: Receiver = Receiver(1);
const SQUARE: Sender = Sender(2);
const SQUARE_REPLY: Receiver = Receiver(3);

const CTRL_D: u8 = 4;
const BACKSPACE: u8 = 8;
const DELETE: u8 = 127; // what a Mac sends for backspace

const MAX_DIGITS: u32 = 9; // so that the square fits in 64 bits

fn read_key() -> u8 {
    match KEYS.receive() {
        Ok(message) => message.value as u8,
        Err(_) => stop(),
    }
}

enum Line {
    Empty,
    Number(u64),
    EndOfInput,
}

/// Read a line whose first key is `key`. Keys that mean nothing are ignored.
fn read_line(mut key: u8) -> Line {
    let mut number = 0;
    let mut digits = 0;
    loop {
        match key {
            CTRL_D => return Line::EndOfInput,
            b'\r' => {
                println!();
                return if digits == 0 { Line::Empty } else { Line::Number(number) };
            }
            BACKSPACE | DELETE if digits > 0 => {
                number /= 10;
                digits -= 1;
                print!("\x08 \x08"); // back, overwrite, back
            }
            b'0'..=b'9' if digits < MAX_DIGITS => {
                number = number * 10 + (key - b'0') as u64;
                digits += 1;
                print!("{}", key as char);
            }
            _ => {}
        }
        key = read_key();
    }
}

#[no_mangle]
extern "C" fn main() -> ! {
    // The busy program sends us a 0 when it is done. An impatient user may
    // type something first.
    let mut first_key = read_key();
    println!("Type a number and press Enter to get its square. Ctrl-D ends.");
    loop {
        print!("> ");
        match read_line(first_key) {
            Line::Empty => {}
            Line::Number(n) => match SQUARE.call(n, SQUARE_REPLY) {
                Ok(square) => println!("its square is {square}"),
                Err(e) => println!("the square server did not answer: {e:?}"),
            },
            Line::EndOfInput => break,
        }
        first_key = 0;
    }
    println!("\ngoodbye");
    KEYS.wait_forever()
}
