#include "bench_common.h"

#include <openssl/evp.h>
#include <openssl/opensslv.h>

#if OPENSSL_VERSION_MAJOR < 3
#error "The benchmark requires OpenSSL 3 libcrypto"
#endif

static EVP_PKEY *new_key(const char *algorithm, const char *group)
{
    EVP_PKEY *key = group ? EVP_PKEY_Q_keygen(NULL, NULL, algorithm, group)
                         : EVP_PKEY_Q_keygen(NULL, NULL, algorithm);
    CHECK(key);
    return key;
}

struct agreement {
    EVP_PKEY_CTX *ctx;
    uint8_t shared[66];
    size_t length;
};

static struct agreement agreement(EVP_PKEY *key, EVP_PKEY *peer, size_t length)
{
    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL);
    CHECK(ctx && EVP_PKEY_derive_init(ctx) == 1 && EVP_PKEY_derive_set_peer(ctx, peer) == 1);
    return (struct agreement){ .ctx = ctx, .length = length };
}

static void derive(void *fixture)
{
    struct agreement *a = fixture;
    size_t length = a->length;
    CHECK(EVP_PKEY_derive(a->ctx, a->shared, &length) == 1 && length == a->length);
}

static void bench_dh(struct bench *bench, const char *op, const char *algorithm,
                     const char *group, size_t length)
{
    EVP_PKEY *alice = new_key(algorithm, group);
    EVP_PKEY *bob = new_key(algorithm, group);
    struct agreement forward = agreement(alice, bob, length);
    struct agreement reverse = agreement(bob, alice, length);
    derive(&forward);
    derive(&reverse);
    CHECK(memcmp(forward.shared, reverse.shared, length) == 0);
    const uint8_t zero[66] = {0};
    CHECK(memcmp(forward.shared, zero, length) != 0);
    bench_measure(bench, op, "EVP_PKEY_derive with a preconfigured context", derive, &forward);
    EVP_PKEY_CTX_free(reverse.ctx);
    EVP_PKEY_CTX_free(forward.ctx);
    EVP_PKEY_free(bob);
    EVP_PKEY_free(alice);
}

struct signing {
    EVP_PKEY *key;
    EVP_MD_CTX *sign_ctx;
    EVP_MD_CTX *verify_ctx;
    const char *digest;
    uint8_t signature[160];
    size_t signature_len;
    uint8_t output[160];
    size_t output_len;
};

static void sign(void *fixture)
{
    struct signing *s = fixture;
    s->output_len = sizeof(s->output);
    CHECK(EVP_DigestSignInit_ex(s->sign_ctx, NULL, s->digest, NULL, NULL, s->key, NULL) == 1);
    CHECK(EVP_DigestSign(s->sign_ctx, s->output, &s->output_len, message, MESSAGE_BYTES) == 1);
}

static int verifies(struct signing *s, const uint8_t *msg)
{
    CHECK(EVP_DigestVerifyInit_ex(s->verify_ctx, NULL, s->digest, NULL, NULL, s->key, NULL) == 1);
    return EVP_DigestVerify(s->verify_ctx, s->signature, s->signature_len, msg, MESSAGE_BYTES);
}

static void verify(void *fixture)
{
    CHECK(verifies(fixture, message) == 1);
}

static void bench_signatures(struct bench *bench, const char *sign_op, const char *verify_op,
                             const char *algorithm, const char *group, const char *digest)
{
    struct signing s = {
        .key = new_key(algorithm, group),
        .sign_ctx = EVP_MD_CTX_new(),
        .verify_ctx = EVP_MD_CTX_new(),
        .digest = digest,
    };
    CHECK(s.sign_ctx && s.verify_ctx);
    sign(&s);
    memcpy(s.signature, s.output, s.output_len);
    s.signature_len = s.output_len;
    verify(&s);
    uint8_t wrong_message[MESSAGE_BYTES];
    memcpy(wrong_message, message, MESSAGE_BYTES);
    wrong_message[0] ^= 1;
    CHECK(verifies(&s, wrong_message) == 0);

    char sign_note[128];
    char verify_note[128];
    if (digest) {
        snprintf(sign_note, sizeof(sign_note), "EVP DigestSign init and one-shot; %s, provider nonce, DER", digest);
        snprintf(verify_note, sizeof(verify_note), "EVP DigestVerify init and one-shot; %s, DER", digest);
    }
    bench_measure(bench, sign_op, digest ? sign_note
                                        : "EVP DigestSign init and one-shot",
                  sign, &s);
    bench_measure(bench, verify_op, digest ? verify_note
                                          : "EVP DigestVerify init and one-shot",
                  verify, &s);
    EVP_MD_CTX_free(s.verify_ctx);
    EVP_MD_CTX_free(s.sign_ctx);
    EVP_PKEY_free(s.key);
}

int main(int argc, char **argv)
{
    struct bench bench = bench_start(argc, argv, "openssl", OpenSSL_version(OPENSSL_VERSION),
        "EVP_PKEY dispatch is included. OpenSSL x86-64 builds can use assembly for "
        "X25519/Ed25519 field arithmetic and underlying P-384 big-number operations. "
        "X448/Ed448 use optimized 64-bit C on x86-64. The linked libcrypto and its "
        "provider select the actual paths.");
    bench_dh(&bench, "x25519_dh", "X25519", NULL, 32);
    bench_signatures(&bench, "ed25519_sign", "ed25519_verify", "ED25519", NULL, NULL);
    bench_dh(&bench, "p384_ecdh_dh", "EC", "secp384r1", 48);
    bench_signatures(&bench, "p384_ecdsa_sign", "p384_ecdsa_verify", "EC", "secp384r1", "SHA384");
    bench_dh(&bench, "p521_ecdh_dh", "EC", "secp521r1", 66);
    bench_signatures(&bench, "p521_ecdsa_sign", "p521_ecdsa_verify", "EC", "secp521r1", "SHA512");
    bench_dh(&bench, "x448_dh", "X448", NULL, 56);
    bench_signatures(&bench, "ed448_sign", "ed448_verify", "ED448", NULL, NULL);
    bench_finish(&bench);
}
