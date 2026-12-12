use super::shake256::{RATE, Shake256, expand_message_xof};

fn hex<const N: usize>(encoded: &[u8]) -> [u8; N] {
    assert_eq!(encoded.len(), 2 * N);
    let mut bytes = [0; N];
    let mut i = 0;
    while i < N {
        let high = (encoded[2 * i] as char).to_digit(16).unwrap() as u8;
        let low = (encoded[2 * i + 1] as char).to_digit(16).unwrap() as u8;
        bytes[i] = (high << 4) | low;
        i += 1;
    }
    bytes
}

fn digest<const N: usize>(message: &[u8]) -> [u8; N] {
    let mut shake = Shake256::new();
    shake.update(message);
    let mut output = [0; N];
    shake.finalize_into(&mut output);
    output
}

#[test]
fn empty_and_abc() {
    // The empty vector is from NIST CAVP SHAKE256ShortMsg.rsp (Len = 0).
    assert_eq!(
        digest::<32>(b""),
        hex(b"46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
    );
    // The FIPS 202 output for "abc" was cross-checked with OpenSSL.
    assert_eq!(
        digest::<32>(b"abc"),
        hex(b"483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739")
    );
    assert_eq!(digest::<0>(b"abc"), []);
}

#[test]
fn absorb_rate_boundaries() {
    // NIST CAVP SHAKE256ShortMsg.rsp, Len = 1080, 1088, and 1096 bits.
    let message = hex::<135>(
        b"362f1eb00b37a9613b1ae82b90452579d42f8b1f9ede95f86badc6cdf04c9b79\
          af08be4bc94d7cac136979026b92a2d44d2b642ea1431b47d75fce61367919f1\
          71486a007cc271d19de0d1c4c6a11c7a2251fe3aee0bb8938a7dd043d0eb0758\
          a4768c95cc9f6f1703075839487879b47c29c10b2c3e5326ac8f363c65aa4ef7\
          6f1b8bd363eb60",
    );
    assert_eq!(
        digest::<32>(&message),
        hex(b"c6ce60c1852ea780ed845aac4ca6a30e09f5c0064c9675865178717cfeb1dc97")
    );
    let message = hex::<136>(
        b"d8f12b97f81d47aebbfb7314ff04172cf2be71c3778e238bcccdeecb691fbd54\
          2b00e5b7b1a0abb507f107f781fea700ea7e375fdea9e029754a0ea62216774b\
          da3c59e8783d022360fe9625621c0d93e27f7bc03632942150716f019d048a75\
          2ccc0f93139c55df0f4aaa066a0550cf22e8c54e47d0475ba56b9842a392ffbc\
          6bd98f1e4b64abd1",
    );
    assert_eq!(
        digest::<32>(&message),
        hex(b"e2e1c432dd07c2ee89a78f31211c92eeb5306c4fa4db93c4e5cd43080d6079e4")
    );
    let message = hex::<137>(
        b"a10d05d7e51e75dc150f640ec4722837220b86df2a3580ca1c826ec22ea25097\
          7e8663634cc4f212663e6f22e3ffc2a81465e194b885a1356fcbcc0072e1738d\
          80d285e21c70a1f4f5f3296ba6e298a69f3715ff63be4850f5be6cb68cdba594\
          8e3b94dbbce82989aa75b97073e55139aac849a894a71c2294a2776ce6588fb5\
          9007b8d796f434da6e",
    );
    assert_eq!(
        digest::<32>(&message),
        hex(b"02f17bf86dc7b7f9c3fb96e4b3a10ca574cd0f8dedda50f3dda8008ce9e8fec9")
    );
}

#[test]
fn squeeze_multiple_blocks_and_stream_input() {
    // First 273 bytes of NIST's SHAKE256_Msg1600 example (200 bytes of 0xa3).
    let message = [0xa3; 200];
    let expected = hex::<273>(
        b"cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d\
          2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b\
          1048a7f64e1074cd629e85ad7566048efc4fb500b486a3309a8f26724c0ed628\
          001a1099422468de726f1061d99eb9e93604d5aa7467d4b1bd6484582a384317\
          d7f47d750b8f5499512bb85a226c4243556e696f6bd072c5aa2d9b69730244b5\
          6853d16970ad817e213e470618178001c9fb56c54fefa5fee67d2da524bb3b0b\
          61ef0e9114a92cdbb6cccb98615cfe76e3510dd88d1cc28ff99287512f24bfaf\
          a1a76877b6f37198e3a641c68a7c42d45fa7acc10dae5f3cefb7b735f12d4e58\
          9f7a456e78c0f5e4c4471fffa5e4fa0514",
    );
    assert_eq!(digest::<273>(&message), expected);
    assert_eq!(digest::<136>(&message), expected[..136]);
    assert_eq!(digest::<137>(&message), expected[..137]);
    assert_eq!(digest::<272>(&message), expected[..272]);

    let chunk_sizes = [1, 17, RATE - 1, RATE, RATE + 1];
    let mut case = 0;
    while case < chunk_sizes.len() {
        let mut state = Shake256::new();
        let mut offset = 0;
        while offset < message.len() {
            let end = (offset + chunk_sizes[case]).min(message.len());
            state.update(&message[offset..end]);
            state.update(&[]);
            offset = end;
        }
        let mut output = [0xff; 273];
        state.finalize_into(&mut output);
        assert_eq!(output, expected);
        state.update(b"abc");
        let mut next = [0; 32];
        state.finalize_into(&mut next);
        assert_eq!(next, digest::<32>(b"abc"));
        case += 1;
    }
}

#[test]
fn expand_message_xof_rfc9380() {
    let mut output = [0; 32];
    expand_message_xof(b"", b"QUUX-V01-CS02-with-expander-SHAKE256", &mut output);
    assert_eq!(
        output,
        hex(b"2ffc05c48ed32b95d72e807f6eab9f7530dd1c2f013914c8fed38c5ccc15ad76")
    );
}

#[test]
fn expand_message_xof_dst_boundaries() {
    // Expected prefixes and suffixes were computed with Python's hashlib SHAKE256.
    let dst = [0x5a; 256];
    let cases = [
        (
            0,
            b"773ee14add4ceecf5f068cda3b7b1b75",
            b"920a890cca7c6688c763ac736bcb9f18",
        ),
        (
            255,
            b"ad9486720272696e71e12d52a23abd39",
            b"8e455b9002d44f53d60f65ae18672e0b",
        ),
        (
            256,
            b"2b36c1973fb00608f2281fc2b2e1d839",
            b"ef4046d55ce21a66684b7817167b187f",
        ),
    ];
    for (len, prefix, suffix) in cases {
        let mut output = [0; 258];
        expand_message_xof(b"abc", &dst[..len], &mut output);
        assert_eq!(output[..16], hex::<16>(prefix));
        assert_eq!(output[242..], hex::<16>(suffix));
    }
}
