#include "bench_common.h"

#include <decaf/ed448.h>
#include <decaf/point_448.h>

#ifndef LIBDECAF_COMMIT
#define LIBDECAF_COMMIT "unknown"
#endif

struct agreement {
    uint8_t secret[DECAF_X448_PRIVATE_BYTES];
    uint8_t peer[DECAF_X448_PUBLIC_BYTES];
    uint8_t derived[DECAF_X448_PUBLIC_BYTES];
    uint8_t shared[DECAF_X448_PUBLIC_BYTES];
};

static void derive(void *fixture)
{
    struct agreement *a = fixture;
    CHECK(decaf_x448(a->shared, a->peer, a->secret) == DECAF_SUCCESS);
}

static void keygen(void *fixture)
{
    struct agreement *a = fixture;
    decaf_x448_derive_public_key(a->derived, a->secret);
}

static void bench_dh(struct bench *bench)
{
    // RFC 7748 section 6.2.
    struct agreement alice = { .secret = {
        0x9a, 0x8f, 0x49, 0x25, 0xd1, 0x51, 0x9f, 0x57, 0x75, 0xcf, 0x46, 0xb0,
        0x4b, 0x58, 0x00, 0xd4, 0xee, 0x9e, 0xe8, 0xba, 0xe8, 0xbc, 0x55, 0x65,
        0xd4, 0x98, 0xc2, 0x8d, 0xd9, 0xc9, 0xba, 0xf5, 0x74, 0xa9, 0x41, 0x97,
        0x44, 0x89, 0x73, 0x91, 0x00, 0x63, 0x82, 0xa6, 0xf1, 0x27, 0xab, 0x1d,
        0x9a, 0xc2, 0xd8, 0xc0, 0xa5, 0x98, 0x72, 0x6b,
    } };
    struct agreement bob = { .secret = {
        0x1c, 0x30, 0x6a, 0x7a, 0xc2, 0xa0, 0xe2, 0xe0, 0x99, 0x0b, 0x29, 0x44,
        0x70, 0xcb, 0xa3, 0x39, 0xe6, 0x45, 0x37, 0x72, 0xb0, 0x75, 0x81, 0x1d,
        0x8f, 0xad, 0x0d, 0x1d, 0x69, 0x27, 0xc1, 0x20, 0xbb, 0x5e, 0xe8, 0x97,
        0x2b, 0x0d, 0x3e, 0x21, 0x37, 0x4c, 0x9c, 0x92, 0x1b, 0x09, 0xd1, 0xb0,
        0x36, 0x6f, 0x10, 0xb6, 0x51, 0x73, 0x99, 0x2d,
    } };
    const uint8_t expected[] =
        "\x07\xff\xf4\x18\x1a\xc6\xcc\x95\xec\x1c\x16\xa9\x4a\x0f\x74\xd1"
        "\x2d\xa2\x32\xce\x40\xa7\x75\x52\x28\x1d\x28\x2b\xb6\x0c\x0b\x56"
        "\xfd\x24\x64\xc3\x35\x54\x39\x36\x52\x1c\x24\x40\x30\x85\xd5\x9a"
        "\x44\x9a\x50\x37\x51\x4a\x87\x9d";
    decaf_x448_derive_public_key(alice.peer, bob.secret);
    decaf_x448_derive_public_key(bob.peer, alice.secret);
    keygen(&alice);
    CHECK(memcmp(alice.derived, bob.peer, sizeof(alice.derived)) == 0);
    derive(&alice);
    derive(&bob);
    CHECK(memcmp(alice.shared, bob.shared, sizeof(alice.shared)) == 0);
    CHECK(memcmp(alice.shared, expected, sizeof(alice.shared)) == 0);
    bench_measure(bench, "x448_keygen", "decaf_x448_derive_public_key", keygen, &alice);
    bench_measure(bench, "x448_dh", "RFC 7748 decaf_x448", derive, &alice);
}

struct group {
    decaf_448_scalar_t scalar;
    decaf_448_point_t point;
    decaf_448_point_t output;
    uint8_t encoding[DECAF_448_SER_BYTES];
    uint8_t encoded[DECAF_448_SER_BYTES];
};

static void mul_base(void *fixture)
{
    struct group *g = fixture;
    decaf_448_precomputed_scalarmul(g->output, decaf_448_precomputed_base, g->scalar);
}

static void mul_scalar(void *fixture)
{
    struct group *g = fixture;
    decaf_448_point_scalarmul(g->output, g->point, g->scalar);
}

static void compress(void *fixture)
{
    struct group *g = fixture;
    decaf_448_point_encode(g->encoded, g->point);
}

static void decompress(void *fixture)
{
    struct group *g = fixture;
    CHECK(decaf_448_point_decode(g->output, g->encoding, DECAF_TRUE) == DECAF_SUCCESS);
}

static void bench_group(struct bench *bench)
{
    struct group g;
    uint8_t scalar_bytes[DECAF_448_SCALAR_BYTES];
    memset(scalar_bytes, 0x3b, sizeof(scalar_bytes));
    decaf_448_scalar_decode_long(g.scalar, scalar_bytes, sizeof(scalar_bytes));
    decaf_448_point_scalarmul(g.point, decaf_448_point_base, g.scalar);
    mul_base(&g);
    CHECK(decaf_448_point_eq(g.output, g.point) == DECAF_TRUE);

    decaf_448_scalar_t squared;
    decaf_448_point_t expected;
    decaf_448_scalar_mul(squared, g.scalar, g.scalar);
    decaf_448_precomputed_scalarmul(expected, decaf_448_precomputed_base, squared);
    mul_scalar(&g);
    CHECK(decaf_448_point_eq(g.output, expected) == DECAF_TRUE);

    compress(&g);
    memcpy(g.encoding, g.encoded, sizeof(g.encoding));
    decompress(&g);
    CHECK(decaf_448_point_eq(g.output, g.point) == DECAF_TRUE);
    memset(g.encoded, 0xff, sizeof(g.encoded));
    CHECK(decaf_448_point_decode(expected, g.encoded, DECAF_TRUE) == DECAF_FAILURE);

    bench_measure(bench, "decaf_mul_base", "Precomputed basepoint comb", mul_base, &g);
    bench_measure(bench, "decaf_mul_scalar", NULL, mul_scalar, &g);
    bench_measure(bench, "decaf_compress", NULL, compress, &g);
    bench_measure(bench, "decaf_decompress", NULL, decompress, &g);
}

struct signing {
    uint8_t secret[DECAF_EDDSA_448_PRIVATE_BYTES];
    decaf_eddsa_448_keypair_t keypair;
    uint8_t public[DECAF_EDDSA_448_PUBLIC_BYTES];
    uint8_t signature[DECAF_EDDSA_448_SIGNATURE_BYTES];
    uint8_t output[DECAF_EDDSA_448_SIGNATURE_BYTES];
};

static void sign(void *fixture)
{
    struct signing *s = fixture;
    decaf_ed448_keypair_sign(s->output, s->keypair, message, MESSAGE_BYTES, 0, NULL, 0);
}

static decaf_error_t verifies(const struct signing *s, const uint8_t *msg)
{
    return decaf_ed448_verify(s->signature, s->public, msg, MESSAGE_BYTES, 0, NULL, 0);
}

static void verify(void *fixture)
{
    CHECK(verifies(fixture, message) == DECAF_SUCCESS);
}

static void bench_signatures(struct bench *bench)
{
    struct signing s;
    memset(s.secret, 0x43, sizeof(s.secret));
    decaf_ed448_derive_keypair(s.keypair, s.secret);
    decaf_ed448_keypair_extract_public_key(s.public, s.keypair);
    sign(&s);
    memcpy(s.signature, s.output, sizeof(s.signature));
    verify(&s);
    uint8_t wrong_message[MESSAGE_BYTES];
    memcpy(wrong_message, message, sizeof(wrong_message));
    wrong_message[0] ^= 1;
    CHECK(verifies(&s, wrong_message) == DECAF_FAILURE);

    bench_measure(bench, "ed448_sign", "decaf_ed448_keypair_sign with pre-derived keypair", sign, &s);
    bench_measure(bench, "ed448_verify", "decaf_ed448_verify", verify, &s);
    decaf_ed448_keypair_destroy(s.keypair);
}

int main(int argc, char **argv)
{
    struct bench bench = bench_start(argc, argv, "libdecaf", LIBDECAF_COMMIT,
        "Hamburg's reference libdecaf, statically linked.");
    bench_dh(&bench);
    bench_group(&bench);
    bench_signatures(&bench);
    bench_finish(&bench);
}
