//! FIPS 202 SHAKE256 and RFC 9380 message expansion.

use zeroize::{Zeroize, ZeroizeOnDrop};

/// The SHAKE256 absorption and squeezing rate in bytes.
pub const RATE: usize = 136;
const OVERSIZE_DST_LEN: usize = 64;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

// Lanes are indexed by x + 5*y. PI gives the destination of each source lane.
#[rustfmt::skip]
const RHO: [u32; 25] = [
     0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14,
];

#[rustfmt::skip]
const PI: [usize; 25] = [
     0, 10, 20,  5, 15,
    16,  1, 11, 21,  6,
     7, 17,  2, 12, 22,
    23,  8, 18,  3, 13,
    14, 24,  9, 19,  4,
];

/// A streaming FIPS 202 SHAKE256 extendable-output function.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Shake256 {
    state: [u64; 25],
    buf: [u8; RATE],
    // The unwritten suffix of buf is zero, and pos is always less than RATE
    // between calls.
    pos: usize,
}

impl Shake256 {
    /// Creates an empty SHAKE256 state.
    pub fn new() -> Self {
        Self {
            state: [0; 25],
            buf: [0; RATE],
            pos: 0,
        }
    }

    /// Absorbs the next bytes of the message.
    // Keep the streaming loops in standalone symbols for the disassembly audit.
    #[inline(never)]
    pub fn update(&mut self, data: &[u8]) {
        let mut i = 0;
        while i < data.len() {
            self.buf[self.pos] = data[i];
            self.pos += 1;
            if self.pos == RATE {
                self.absorb_block();
                self.buf = [0; RATE];
                self.pos = 0;
            }
            i += 1;
        }
    }

    /// Squeezes `N` output bytes, then clears and resets the state.
    #[inline(never)]
    pub fn finalize_into<const N: usize>(&mut self, output: &mut [u8; N]) {
        self.buf[self.pos] ^= 0x1f;
        self.buf[RATE - 1] ^= 0x80;
        self.absorb_block();

        let mut written = 0;
        while written < N {
            let mut i = 0;
            while i < RATE && written < N {
                output[written] = (self.state[i >> 3] >> ((i & 7) << 3)) as u8;
                i += 1;
                written += 1;
            }
            if written < N {
                keccak_f1600(&mut self.state);
            }
        }
        self.zeroize();
    }

    #[inline(never)]
    fn absorb_block(&mut self) {
        let mut i = 0;
        while i < RATE {
            self.state[i >> 3] ^= u64::from(self.buf[i]) << ((i & 7) << 3);
            i += 1;
        }
        keccak_f1600(&mut self.state);
    }
}

impl Default for Shake256 {
    fn default() -> Self {
        Self::new()
    }
}

/// Expands a message with SHAKE256 and a domain separation tag per RFC 9380,
/// sections 5.3.2 and 5.3.3.
///
/// The output length `N` must fit in two bytes.
pub fn expand_message_xof<const N: usize>(msg: &[u8], dst: &[u8], output: &mut [u8; N]) {
    const { assert!(N <= u16::MAX as usize) };

    let mut shake = Shake256::new();
    let mut hashed_dst = [0; OVERSIZE_DST_LEN];
    let dst = if dst.len() > u8::MAX as usize {
        shake.update(b"H2C-OVERSIZE-DST-");
        shake.update(dst);
        shake.finalize_into(&mut hashed_dst);
        &hashed_dst[..]
    } else {
        dst
    };

    shake.update(msg);
    shake.update(&(N as u16).to_be_bytes());
    shake.update(dst);
    shake.update(&[dst.len() as u8]);
    shake.finalize_into(output);
}

pub(crate) fn keccak_f1600(state: &mut [u64; 25]) {
    let mut parity = [0; 5];
    let mut deltas = [0; 5];
    let mut rotated = [0; 25];
    let mut round = 0;
    while round < 24 {
        // θ mixes the parity of the two adjacent columns into each lane.
        let mut x = 0;
        while x < 5 {
            parity[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
            x += 1;
        }
        deltas = [
            parity[4] ^ parity[1].rotate_left(1),
            parity[0] ^ parity[2].rotate_left(1),
            parity[1] ^ parity[3].rotate_left(1),
            parity[2] ^ parity[4].rotate_left(1),
            parity[3] ^ parity[0].rotate_left(1),
        ];
        let mut x = 0;
        while x < 5 {
            let delta = deltas[x];
            state[x] ^= delta;
            state[x + 5] ^= delta;
            state[x + 10] ^= delta;
            state[x + 15] ^= delta;
            state[x + 20] ^= delta;
            x += 1;
        }

        // ρ rotates each lane, then π moves it to its destination.
        let mut i = 0;
        while i < 25 {
            rotated[PI[i]] = state[i].rotate_left(RHO[i]);
            i += 1;
        }

        // χ mixes each row independently.
        let mut row = 0;
        while row < 25 {
            let a = rotated[row];
            let b = rotated[row + 1];
            let c = rotated[row + 2];
            let d = rotated[row + 3];
            let e = rotated[row + 4];
            state[row] = a ^ (!b & c);
            state[row + 1] = b ^ (!c & d);
            state[row + 2] = c ^ (!d & e);
            state[row + 3] = d ^ (!e & a);
            state[row + 4] = e ^ (!a & b);
            row += 5;
        }

        // ι applies the round constant to lane (0, 0).
        state[0] ^= RC[round];
        round += 1;
    }
    parity.zeroize();
    deltas.zeroize();
    rotated.zeroize();
}
