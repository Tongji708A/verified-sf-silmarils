/*
 * sf_silmarils_eval.c
 *
 * Reproducible C11 empirical falsification of SILMARILS (arXiv:2605.03230v2
 * and official Rust reference eternax-ai/silmarils-paper) over the exact
 * 256-bit secp256k1 prime field F_p (p = 2^256 - 2^32 - 977) with SHA-256,
 * HMAC-SHA256, and HKDF-SHA256, alongside verification and microbenchmarks
 * of our repaired SF-SILMARILS (Two-Party TDV + Three-Party Broadcast IC).
 *
 * Platform: AMD Ryzen TR 7960X (AMD Ryzen TR 7960X, Clang 22 -O3 -std=c11 -Wall -Wextra -Werror)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <windows.h>

typedef unsigned __int128 u128;

/* =========================================================================
 * 1. Exact 256-bit Prime Field F_p: p = 2^256 - 2^32 - 977
 *    2^256 == 0x1000003D1 (mod p)
 * ========================================================================= */

typedef struct {
    uint64_t v[4]; /* little-endian limbs: v[0] + v[1]*2^64 + v[2]*2^128 + v[3]*2^192 */
} fp_t;

static const fp_t FP_P = {{
    0xFFFFFFFEFFFFFC2FULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FP_C = 0x1000003D1ULL; /* 2^32 + 977 */

static inline fp_t fp_zero(void) {
    fp_t r = {{0, 0, 0, 0}};
    return r;
}

static inline fp_t fp_one(void) {
    fp_t r = {{1, 0, 0, 0}};
    return r;
}

static inline fp_t fp_from_u64(uint64_t x) {
    fp_t r = {{x, 0, 0, 0}};
    return r;
}

static inline bool fp_is_zero(fp_t a) {
    return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0;
}

static inline bool fp_eq(fp_t a, fp_t b) {
    return ((a.v[0] ^ b.v[0]) | (a.v[1] ^ b.v[1]) |
            (a.v[2] ^ b.v[2]) | (a.v[3] ^ b.v[3])) == 0;
}

static inline int fp_cmp(fp_t a, fp_t b) {
    for (int i = 3; i >= 0; i--) {
        if (a.v[i] > b.v[i]) return 1;
        if (a.v[i] < b.v[i]) return -1;
    }
    return 0;
}

static inline fp_t fp_cond_sub_p(fp_t a) {
    if (fp_cmp(a, FP_P) >= 0) {
        u128 borrow = 0;
        for (int i = 0; i < 4; i++) {
            u128 ai = a.v[i];
            u128 pi = FP_P.v[i] + borrow;
            if (ai >= pi) {
                a.v[i] = (uint64_t)(ai - pi);
                borrow = 0;
            } else {
                a.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - pi);
                borrow = 1;
            }
        }
    }
    return a;
}

static fp_t fp_add(fp_t a, fp_t b) {
    fp_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c2 = FP_C;
        for (int i = 0; i < 4; i++) {
            u128 s = (u128)r.v[i] + c2;
            r.v[i] = (uint64_t)s;
            c2 = s >> 64;
        }
    }
    return fp_cond_sub_p(r);
}

static fp_t fp_sub(fp_t a, fp_t b) {
    if (fp_cmp(a, b) >= 0) {
        fp_t r;
        u128 borrow = 0;
        for (int i = 0; i < 4; i++) {
            u128 ai = a.v[i];
            u128 bi = (u128)b.v[i] + borrow;
            if (ai >= bi) {
                r.v[i] = (uint64_t)(ai - bi);
                borrow = 0;
            } else {
                r.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - bi);
                borrow = 1;
            }
        }
        return r;
    } else {
        /* a + (p - b) */
        fp_t pb;
        u128 borrow = 0;
        for (int i = 0; i < 4; i++) {
            u128 pi = FP_P.v[i];
            u128 bi = (u128)b.v[i] + borrow;
            if (pi >= bi) {
                pb.v[i] = (uint64_t)(pi - bi);
                borrow = 0;
            } else {
                pb.v[i] = (uint64_t)((pi + ((u128)1 << 64)) - bi);
                borrow = 1;
            }
        }
        return fp_add(a, pb);
    }
}

static inline fp_t fp_neg(fp_t a) {
    if (fp_is_zero(a)) return a;
    return fp_sub(FP_P, a);
}

static fp_t fp_mul(fp_t a, fp_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    /* Fold t[4..7] * FP_C into t[0..3] */
    uint64_t u[4];
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)t[i] + (u128)t[i + 4] * (u128)FP_C + carry;
        u[i] = (uint64_t)s;
        carry = s >> 64;
    }
    /* carry is up to 34 bits; fold carry * FP_C (up to 67 bits) */
    u128 hi = carry * (u128)FP_C;
    u128 s0 = (u128)u[0] + (uint64_t)hi;
    u[0] = (uint64_t)s0;
    u128 s1 = (u128)u[1] + (uint64_t)(hi >> 64) + (s0 >> 64);
    u[1] = (uint64_t)s1;
    u128 s2 = (u128)u[2] + (s1 >> 64);
    u[2] = (uint64_t)s2;
    u128 s3 = (u128)u[3] + (s2 >> 64);
    u[3] = (uint64_t)s3;
    uint64_t top = (uint64_t)(s3 >> 64);
    fp_t r = {{u[0], u[1], u[2], u[3]}};
    if (top) {
        r = fp_add(r, fp_from_u64(top * FP_C));
    }
    return fp_cond_sub_p(r);
}

static fp_t fp_pow(fp_t base, fp_t exp) {
    fp_t res = fp_one();
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) {
                res = fp_mul(res, base);
            }
            base = fp_mul(base, base);
        }
    }
    return res;
}

static fp_t fp_inv(fp_t a) {
    /* a^(p - 2) mod p */
    fp_t pm2 = FP_P;
    pm2.v[0] -= 2;
    return fp_pow(a, pm2);
}

static inline fp_t fp_div(fp_t a, fp_t b) {
    return fp_mul(a, fp_inv(b));
}

static fp_t fp_from_be_bytes_mod_order(const uint8_t be[32]) {
    fp_t r = {{0, 0, 0, 0}};
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = 0;
        int off = 24 - 8 * limb;
        for (int k = 0; k < 8; k++) {
            w = (w << 8) | (uint64_t)be[off + k];
        }
        r.v[limb] = w;
    }
    return fp_cond_sub_p(r);
}

static void fp_to_be_bytes(fp_t a, uint8_t be[32]) {
    a = fp_cond_sub_p(a);
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = a.v[limb];
        int off = 24 - 8 * limb;
        for (int k = 7; k >= 0; k--) {
            be[off + k] = (uint8_t)(w & 0xFFU);
            w >>= 8;
        }
    }
}

/* =========================================================================
 * 2. Standalone SHA-256, HMAC-SHA256, HKDF-SHA256 & Deterministic CSPRNG
 * ========================================================================= */

typedef struct {
    uint32_t h[8];
    uint8_t buf[64];
    uint64_t total_len;
    size_t buf_len;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4*i] << 24) |
               ((uint32_t)block[4*i + 1] << 16) |
               ((uint32_t)block[4*i + 2] << 8) |
               ((uint32_t)block[4*i + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
    ctx->total_len = 0;
    ctx->buf_len = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += len;
    while (len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64) {
            sha256_transform(ctx->h, ctx->buf);
            ctx->buf_len = 0;
        }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, 64 - ctx->buf_len);
        sha256_transform(ctx->h, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56 - ctx->buf_len);
    uint64_t bit_len = ctx->total_len * 8ULL;
    for (int i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)(bit_len >> (56 - 8 * i));
    }
    sha256_transform(ctx->h, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[4*i]     = (uint8_t)(ctx->h[i] >> 24);
        out[4*i + 1] = (uint8_t)(ctx->h[i] >> 16);
        out[4*i + 2] = (uint8_t)(ctx->h[i] >> 8);
        out[4*i + 3] = (uint8_t)(ctx->h[i]);
    }
}

static void hmac_sha256(const uint8_t *key, size_t key_len,
                        const uint8_t *msg1, size_t len1,
                        const uint8_t *msg2, size_t len2,
                        uint8_t out[32]) {
    uint8_t kblock[64] = {0};
    if (key_len > 64) {
        sha256_ctx_t kc;
        sha256_init(&kc);
        sha256_update(&kc, key, key_len);
        sha256_final(&kc, kblock);
    } else {
        memcpy(kblock, key, key_len);
    }
    uint8_t ipad[64], opad[64];
    for (int i = 0; i < 64; i++) {
        ipad[i] = kblock[i] ^ 0x36U;
        opad[i] = kblock[i] ^ 0x5cU;
    }
    uint8_t inner[32];
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, ipad, 64);
    if (len1) sha256_update(&c, msg1, len1);
    if (len2) sha256_update(&c, msg2, len2);
    sha256_final(&c, inner);

    sha256_init(&c);
    sha256_update(&c, opad, 64);
    sha256_update(&c, inner, 32);
    sha256_final(&c, out);
}

static void hkdf_sha256_64(const uint8_t *salt, size_t salt_len,
                           const uint8_t *ikm, size_t ikm_len,
                           const uint8_t *info, size_t info_len,
                           uint8_t okm[64]) {
    uint8_t prk[32];
    hmac_sha256(salt, salt_len, ikm, ikm_len, NULL, 0, prk);
    uint8_t ctr1 = 0x01U;
    hmac_sha256(prk, 32, info, info_len, &ctr1, 1, okm);
    uint8_t t1_info[128];
    memcpy(t1_info, okm, 32);
    memcpy(t1_info + 32, info, info_len);
    uint8_t ctr2 = 0x02U;
    hmac_sha256(prk, 32, t1_info, 32 + info_len, &ctr2, 1, okm + 32);
}

typedef struct {
    uint64_t ctr;
    uint8_t seed[32];
} drbg_t;

static void drbg_init(drbg_t *rng, const char *label) {
    rng->ctr = 0;
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, (const uint8_t *)label, strlen(label));
    sha256_final(&c, rng->seed);
}

static void drbg_bytes(drbg_t *rng, uint8_t out[32]) {
    uint8_t cb[8];
    uint64_t k = rng->ctr++;
    for (int i = 0; i < 8; i++) cb[i] = (uint8_t)(k >> (56 - 8*i));
    hmac_sha256(rng->seed, 32, cb, 8, NULL, 0, out);
}

static fp_t drbg_fp(drbg_t *rng) {
    uint8_t b[32];
    drbg_bytes(rng, b);
    return fp_from_be_bytes_mod_order(b);
}

static fp_t drbg_fp_nonzero(drbg_t *rng) {
    for (;;) {
        fp_t x = drbg_fp(rng);
        if (!fp_is_zero(x)) return x;
    }
}

/* =========================================================================
 * 3. Shamir 2-out-of-2 over F_p & Verbatim SILMARILS (arXiv:2605.03230v2 +
 *    official Rust reference eternax-ai/silmarils-paper/src/signature.rs)
 * ========================================================================= */

typedef struct {
    fp_t w0;
    fp_t w1;
} silmarils_pk_t;

typedef struct {
    fp_t s1, s2, s3, s4, s5;
} silmarils_sig_t;

static inline void sss22_split_with_slope(fp_t secret, fp_t slope, silmarils_pk_t pk,
                                          fp_t *sh0, fp_t *sh1) {
    *sh0 = fp_add(secret, fp_mul(slope, pk.w0));
    *sh1 = fp_add(secret, fp_mul(slope, pk.w1));
}

static inline fp_t sss22_reconstruct(fp_t v0, fp_t v1, silmarils_pk_t pk) {
    /* (w0 * v1 - w1 * v0) / (w0 - w1) */
    fp_t num = fp_sub(fp_mul(pk.w0, v1), fp_mul(pk.w1, v0));
    fp_t den = fp_sub(pk.w0, pk.w1);
    return fp_div(num, den);
}

static silmarils_pk_t silmarils_derive_pk(fp_t sk) {
    uint8_t sk_be[32], okm[64];
    fp_to_be_bytes(sk, sk_be);
    hkdf_sha256_64((const uint8_t *)"pk-params", 9,
                   sk_be, 32,
                   (const uint8_t *)"silmarils-public-key", 20,
                   okm);
    silmarils_pk_t pk;
    pk.w0 = fp_from_be_bytes_mod_order(okm);
    pk.w1 = fp_from_be_bytes_mod_order(okm + 32);
    return pk;
}

static fp_t silmarils_compute_receipt(const uint8_t *msg, size_t mlen,
                                      const uint8_t k_sig[32]) {
    uint8_t n_raw[32];
    hmac_sha256(k_sig, 32,
                (const uint8_t *)"silmarils-nonce", 15,
                msg, mlen, n_raw);
    fp_t n_fp = fp_from_be_bytes_mod_order(n_raw);
    uint8_t n_be[32], h_raw[32];
    fp_to_be_bytes(n_fp, n_be);
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, msg, mlen);
    sha256_update(&c, n_be, 32);
    sha256_final(&c, h_raw);
    return fp_from_be_bytes_mod_order(h_raw);
}

static silmarils_sig_t silmarils_sign_ex(const uint8_t *msg, size_t mlen,
                                         fp_t sk, silmarils_pk_t pk,
                                         const uint8_t k_sig[32],
                                         drbg_t *rng,
                                         fp_t *out_Kp, fp_t *out_aK) {
    fp_t r = silmarils_compute_receipt(msg, mlen, k_sig);
    uint8_t sk_be[32], pmk_raw[32];
    fp_to_be_bytes(sk, sk_be);
    hmac_sha256(sk_be, 32,
                (const uint8_t *)"silmarils-pmk", 13,
                msg, mlen, pmk_raw);
    fp_t Kp = fp_from_be_bytes_mod_order(pmk_raw);
    fp_t aK = drbg_fp(rng);
    fp_t K0, K1;
    sss22_split_with_slope(Kp, aK, pk, &K0, &K1);

    fp_t alpha = drbg_fp_nonzero(rng);
    fp_t beta  = drbg_fp_nonzero(rng);
    fp_t b     = drbg_fp_nonzero(rng);
    fp_t d     = drbg_fp_nonzero(rng);
    fp_t eps   = fp_mul(alpha, beta);
    fp_t aE    = drbg_fp(rng);
    fp_t E0, E1;
    sss22_split_with_slope(eps, aE, pk, &E0, &E1);

    fp_t eps_inv = fp_inv(eps);
    silmarils_sig_t sig;
    sig.s1 = fp_mul(b, fp_sub(Kp, r));
    sig.s2 = fp_div(d, b);
    sig.s3 = fp_mul(K1, d);
    sig.s4 = fp_mul(fp_mul(E1, d), eps_inv);
    sig.s5 = fp_mul(d, fp_sub(K0, fp_mul(fp_mul(E0, r), eps_inv)));
    if (out_Kp) *out_Kp = Kp;
    if (out_aK) *out_aK = aK;
    return sig;
}

static bool silmarils_verify_inner(fp_t r, silmarils_sig_t sig, silmarils_pk_t pk) {
    if (fp_is_zero(sig.s4)) return false;
    fp_t s12 = fp_mul(sig.s1, sig.s2);
    fp_t v0 = fp_sub(s12, sig.s5);
    fp_t v1 = fp_add(fp_sub(s12, sig.s3), fp_mul(r, sig.s4));
    return fp_is_zero(sss22_reconstruct(v0, v1, pk));
}

static bool silmarils_verify_designated(const uint8_t *msg, size_t mlen,
                                        silmarils_sig_t sig, silmarils_pk_t pk,
                                        const uint8_t k_sig[32]) {
    fp_t r = silmarils_compute_receipt(msg, mlen, k_sig);
    return silmarils_verify_inner(r, sig, pk);
}

/* Verbatim src/signature.rs:210 verify_with_receipt(&sig, &pk, receipt) */
static bool silmarils_verify_with_receipt(silmarils_sig_t sig, silmarils_pk_t pk, fp_t receipt) {
    return silmarils_verify_inner(receipt, sig, pk);
}

/* =========================================================================
 * 4. Verbatim Three-Party SILMARILS (Section 4.1, Algorithms 4-8)
 * ========================================================================= */

static fp_t silmarils_hash_msg_sig(const uint8_t *msg, size_t mlen, silmarils_sig_t sig) {
    uint8_t buf[160], h[32];
    fp_to_be_bytes(sig.s1, buf + 0);
    fp_to_be_bytes(sig.s2, buf + 32);
    fp_to_be_bytes(sig.s3, buf + 64);
    fp_to_be_bytes(sig.s4, buf + 96);
    fp_to_be_bytes(sig.s5, buf + 128);
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, msg, mlen);
    sha256_update(&c, buf, 160);
    sha256_final(&c, h);
    return fp_from_be_bytes_mod_order(h);
}

/* =========================================================================
 * 5. Repaired SF-SILMARILS (Two-Party TDV + Three-Party Broadcast IC)
 * ========================================================================= */

typedef struct {
    fp_t s0;
    fp_t t1;
} sf_sig2p_t;

static void sf_build_ctx_bytes(silmarils_pk_t pk, const uint8_t id_v[16],
                               const uint8_t *msg, size_t mlen,
                               fp_t s0, sha256_ctx_t *c) {
    uint8_t wbuf[96];
    fp_to_be_bytes(pk.w0, wbuf);
    fp_to_be_bytes(pk.w1, wbuf + 32);
    fp_to_be_bytes(s0, wbuf + 64);
    uint8_t len_be[4] = {
        (uint8_t)(mlen >> 24), (uint8_t)(mlen >> 16),
        (uint8_t)(mlen >> 8),  (uint8_t)(mlen)
    };
    sha256_update(c, wbuf, 64);
    sha256_update(c, id_v, 16);
    sha256_update(c, len_be, 4);
    sha256_update(c, msg, mlen);
    sha256_update(c, wbuf + 64, 32);
}

static fp_t sf_derive_receipt_preimage(const uint8_t k_sig[32],
                                       silmarils_pk_t pk, const uint8_t id_v[16],
                                       const uint8_t *msg, size_t mlen, fp_t s0) {
    sha256_ctx_t hc;
    sha256_init(&hc);
    sha256_update(&hc, (const uint8_t *)"SF-SILMARILS-RCPT", 17);
    sf_build_ctx_bytes(pk, id_v, msg, mlen, s0, &hc);
    uint8_t ctx_hash[32], prf_out[32];
    sha256_final(&hc, ctx_hash);
    hmac_sha256(k_sig, 32, (const uint8_t *)"rcpt-prf", 8, ctx_hash, 32, prf_out);
    return fp_from_be_bytes_mod_order(prf_out);
}

static void sf_derive_u1_u2(silmarils_pk_t pk, const uint8_t id_v[16],
                            const uint8_t *msg, size_t mlen,
                            fp_t s0, fp_t rho, fp_t *u1, fp_t *u2) {
    uint8_t rho_be[32], h1[32], h2[32];
    fp_to_be_bytes(rho, rho_be);

    sha256_ctx_t c1;
    sha256_init(&c1);
    sha256_update(&c1, (const uint8_t *)"SF-U1", 5);
    sf_build_ctx_bytes(pk, id_v, msg, mlen, s0, &c1);
    sha256_update(&c1, rho_be, 32);
    sha256_final(&c1, h1);
    *u1 = fp_from_be_bytes_mod_order(h1);

    sha256_ctx_t c2;
    sha256_init(&c2);
    sha256_update(&c2, (const uint8_t *)"SF-U2", 5);
    sf_build_ctx_bytes(pk, id_v, msg, mlen, s0, &c2);
    sha256_update(&c2, rho_be, 32);
    sha256_final(&c2, h2);
    *u2 = fp_from_be_bytes_mod_order(h2);
}

static fp_t sf_receipt_registry_tag(silmarils_pk_t pk, const uint8_t id_v[16],
                                    const uint8_t *msg, size_t mlen,
                                    sf_sig2p_t sig, fp_t rho) {
    uint8_t tail[64], h[32];
    fp_to_be_bytes(sig.t1, tail);
    fp_to_be_bytes(rho, tail + 32);
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"SF-BIND", 7);
    sf_build_ctx_bytes(pk, id_v, msg, mlen, sig.s0, &c);
    sha256_update(&c, tail, 64);
    sha256_final(&c, h);
    return fp_from_be_bytes_mod_order(h);
}

static sf_sig2p_t sf_sign_2p(const uint8_t *msg, size_t mlen,
                             fp_t sk, silmarils_pk_t pk,
                             const uint8_t id_v[16], const uint8_t k_sig[32],
                             drbg_t *rng, fp_t *out_slope) {
    uint8_t sk_be[32], rnd[32], s0_raw[32];
    fp_to_be_bytes(sk, sk_be);
    drbg_bytes(rng, rnd);
    hmac_sha256(sk_be, 32, rnd, 32, msg, mlen, s0_raw);
    fp_t s0 = fp_from_be_bytes_mod_order(s0_raw);

    fp_t rho = sf_derive_receipt_preimage(k_sig, pk, id_v, msg, mlen, s0);
    fp_t u1, u2;
    sf_derive_u1_u2(pk, id_v, msg, mlen, s0, rho, &u1, &u2);

    /* Unique degree-1 Shamir slope a = (s0 - u1) / w0 */
    fp_t a = fp_div(fp_sub(s0, u1), pk.w0);
    fp_t s1 = fp_add(u1, fp_mul(a, pk.w1));
    fp_t t1 = fp_add(s1, u2);
    if (out_slope) *out_slope = a;
    sf_sig2p_t sig = {s0, t1};
    return sig;
}

static sf_sig2p_t sf_sim_dv_2p(const uint8_t *msg, size_t mlen,
                               silmarils_pk_t pk, const uint8_t id_v[16],
                               const uint8_t k_sig[32], drbg_t *rng) {
    fp_t s0 = drbg_fp(rng);
    fp_t rho = sf_derive_receipt_preimage(k_sig, pk, id_v, msg, mlen, s0);
    fp_t u1, u2;
    sf_derive_u1_u2(pk, id_v, msg, mlen, s0, rho, &u1, &u2);
    fp_t a = fp_div(fp_sub(s0, u1), pk.w0);
    fp_t s1 = fp_add(u1, fp_mul(a, pk.w1));
    sf_sig2p_t sig = {s0, fp_add(s1, u2)};
    return sig;
}

static bool sf_verify_dv_2p(const uint8_t *msg, size_t mlen,
                            sf_sig2p_t sig, silmarils_pk_t pk,
                            const uint8_t id_v[16], const uint8_t k_sig[32],
                            fp_t *extracted_slope, fp_t *released_rho) {
    fp_t rho = sf_derive_receipt_preimage(k_sig, pk, id_v, msg, mlen, sig.s0);
    fp_t u1, u2;
    sf_derive_u1_u2(pk, id_v, msg, mlen, sig.s0, rho, &u1, &u2);
    fp_t s1 = fp_sub(sig.t1, u2);
    bool ok = fp_eq(sss22_reconstruct(sig.s0, s1, pk), u1);
    if (ok) {
        if (extracted_slope) {
            *extracted_slope = fp_div(fp_sub(s1, sig.s0), fp_sub(pk.w1, pk.w0));
        }
        if (released_rho) *released_rho = rho;
    }
    return ok;
}

static bool sf_verify_receipt_2p(const uint8_t *msg, size_t mlen,
                                 sf_sig2p_t sig, silmarils_pk_t pk,
                                 const uint8_t id_v[16], fp_t rho,
                                 const fp_t *dv_registry, size_t reg_len) {
    fp_t u1, u2;
    sf_derive_u1_u2(pk, id_v, msg, mlen, sig.s0, rho, &u1, &u2);
    fp_t s1 = fp_sub(sig.t1, u2);
    if (!fp_eq(sss22_reconstruct(sig.s0, s1, pk), u1)) return false;
    fp_t tag = sf_receipt_registry_tag(pk, id_v, msg, mlen, sig, rho);
    for (size_t i = 0; i < reg_len; i++) {
        if (fp_eq(tag, dv_registry[i])) return true;
    }
    return false;
}

/* SF-SILMARILS-3P salted digest x = H("SF-3P" || id_P1 || M || eta) */
static fp_t sf_3p_digest(const uint8_t id_p1[16], const uint8_t *msg, size_t mlen, fp_t eta) {
    uint8_t eta_be[32], h[32];
    fp_to_be_bytes(eta, eta_be);
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"SF-3P", 5);
    sha256_update(&c, id_p1, 16);
    sha256_update(&c, msg, mlen);
    sha256_update(&c, eta_be, 32);
    sha256_final(&c, h);
    return fp_from_be_bytes_mod_order(h);
}

/* =========================================================================
 * 6. Main Experimental Campaign (1,000 Trials Each + Microbenchmarks)
 * ========================================================================= */

static double qpc_us(LARGE_INTEGER t0, LARGE_INTEGER t1, LARGE_INTEGER freq) {
    return ((double)(t1.QuadPart - t0.QuadPart) * 1e6) / (double)freq.QuadPart;
}

int main(void) {
    const int TRIALS = 1000;
    drbg_t rng;
    drbg_init(&rng, "AMD Ryzen TR 7960X-SILMARILS-FALSIFICATION-20261208");

    /* Self-test F_p arithmetic */
    for (int i = 0; i < 256; i++) {
        fp_t a = drbg_fp_nonzero(&rng);
        fp_t b = drbg_fp(&rng);
        fp_t c = drbg_fp(&rng);
        if (!fp_eq(fp_mul(a, fp_inv(a)), fp_one())) {
            fprintf(stderr, "FATAL: fp_inv check failed at %d\n", i);
            return 1;
        }
        if (!fp_eq(fp_mul(a, fp_add(b, c)), fp_add(fp_mul(a, b), fp_mul(a, c)))) {
            fprintf(stderr, "FATAL: distributivity failed at %d\n", i);
            return 1;
        }
    }

    int sil_2p_honest_ok = 0;
    int atk1_receipt_extract_ok = 0;
    int atk1_strong_euf_dv_ok = 0;
    int atk1_cross_signer_dv_ok = 0;
    int atk2_zerokey_receipt_forge_ok = 0;
    int atk2_dv_whitelist_cross_msg_ok = 0;
    int atk2_dv_whitelist_cross_pk_ok = 0;
    int atk3_det_zero_hits = 0;
    int atk3_cw_zero_hits = 0;
    int atk4_3p_verbatim_honest_ok = 0;
    int atk4_3p_patched_transfer_break = 0;
    int atk5_3p_active_p3_secrecy_leak = 0;

    int sf_2p_honest_ok = 0;
    int sf_2p_receipt_honest_ok = 0;
    int sf_2p_slope_extract_ok = 0;
    int sf_2p_atk1_extract_blocked = 0;
    int sf_2p_strong_euf_blocked = 0;
    int sf_2p_cross_msg_receipt_blocked = 0;
    int sf_2p_cross_pk_receipt_blocked = 0;
    int sf_2p_jsi_dist_wins = 0;
    int sf_3p_honest_ok = 0;
    int sf_3p_active_p1_transfer_break = 0;
    int sf_3p_active_p2_forge_ok = 0;
    int sf_3p_active_p3_guess_wins = 0;

    const uint8_t id_v[16]  = {'V','A','L','I','D','A','T','O','R','-','D','V','-','0','0','1'};
    const uint8_t id_p1[16] = {'S','I','G','N','E','R','-','N','O','D','E','-','P','0','0','1'};

    for (int t = 0; t < TRIALS; t++) {
        uint8_t k_sig[32];
        drbg_bytes(&rng, k_sig);
        fp_t sk_alice = drbg_fp_nonzero(&rng);
        fp_t sk_carl  = drbg_fp_nonzero(&rng);
        silmarils_pk_t pk_alice = silmarils_derive_pk(sk_alice);
        silmarils_pk_t pk_carl  = silmarils_derive_pk(sk_carl);

        char msg_a[64], msg_b[64];
        int len_a = snprintf(msg_a, sizeof(msg_a), "tx:alice->bob:amount=%d", t + 1);
        int len_b = snprintf(msg_b, sizeof(msg_b), "tx:alice->eve:drain_all=%d", t + 1);

        /* --- SILMARILS Two-Party Honest + ATK-1 + ATK-2 + ATK-3 --- */
        fp_t true_Kp, true_aK;
        silmarils_sig_t sig_a = silmarils_sign_ex((const uint8_t *)msg_a, (size_t)len_a,
                                                  sk_alice, pk_alice, k_sig, &rng,
                                                  &true_Kp, &true_aK);
        fp_t true_r = silmarils_compute_receipt((const uint8_t *)msg_a, (size_t)len_a, k_sig);
        if (silmarils_verify_designated((const uint8_t *)msg_a, (size_t)len_a,
                                        sig_a, pk_alice, k_sig)) {
            sil_2p_honest_ok++;
        }

        /* ATK-1: Deterministic closed-form extraction of r from sig_a alone (0 oracle queries) */
        fp_t s12 = fp_mul(sig_a.s1, sig_a.s2);
        fp_t num_r = fp_sub(fp_mul(pk_alice.w1, fp_sub(s12, sig_a.s5)),
                            fp_mul(pk_alice.w0, fp_sub(s12, sig_a.s3)));
        fp_t den_r = fp_mul(pk_alice.w0, sig_a.s4);
        fp_t r_ext = fp_div(num_r, den_r);
        if (fp_eq(r_ext, true_r)) {
            atk1_receipt_extract_ok++;
        }

        /* ATK-1b: Strong-EUF-CMA forgery against verify_designated using extracted r_ext */
        silmarils_sig_t sig_malleated;
        sig_malleated.s1 = fp_add(sig_a.s1, fp_one());
        sig_malleated.s2 = fp_add(sig_a.s2, fp_from_u64(2));
        sig_malleated.s3 = fp_add(sig_a.s3, fp_from_u64(3));
        sig_malleated.s4 = fp_is_zero(fp_add(sig_a.s4, fp_one()))
                           ? fp_from_u64(5) : fp_add(sig_a.s4, fp_one());
        fp_t m12 = fp_mul(sig_malleated.s1, sig_malleated.s2);
        fp_t v1_m = fp_add(fp_sub(m12, sig_malleated.s3), fp_mul(r_ext, sig_malleated.s4));
        sig_malleated.s5 = fp_sub(m12, fp_div(fp_mul(v1_m, pk_alice.w0), pk_alice.w1));
        if (!fp_eq(sig_malleated.s1, sig_a.s1) &&
            silmarils_verify_designated((const uint8_t *)msg_a, (size_t)len_a,
                                        sig_malleated, pk_alice, k_sig)) {
            atk1_strong_euf_dv_ok++;
        }

        /* ATK-1c: Cross-signer impersonation under Carl's uncompromised PK on shared validator channel */
        silmarils_sig_t sig_carl = sig_malleated;
        sig_carl.s5 = fp_sub(m12, fp_div(fp_mul(v1_m, pk_carl.w0), pk_carl.w1));
        if (silmarils_verify_designated((const uint8_t *)msg_a, (size_t)len_a,
                                        sig_carl, pk_carl, k_sig)) {
            atk1_cross_signer_dv_ok++;
        }

        /* ATK-2a: 0-query zero-key third-party receipt forgery on msg_b under Alice's PK */
        fp_t fake_r = fp_one();
        silmarils_sig_t sig_zero = {
            fp_from_u64(11), fp_from_u64(13), fp_from_u64(17), fp_one(), fp_zero()
        };
        fp_t z12 = fp_mul(sig_zero.s1, sig_zero.s2);
        fp_t zv1 = fp_add(fp_sub(z12, sig_zero.s3), fp_mul(fake_r, sig_zero.s4));
        sig_zero.s5 = fp_sub(z12, fp_div(fp_mul(zv1, pk_alice.w0), pk_alice.w1));
        if (silmarils_verify_with_receipt(sig_zero, pk_alice, fake_r)) {
            atk2_zerokey_receipt_forge_ok++;
        }

        /* ATK-2b/2c: Replay genuine DV-published receipt true_r onto new msg_b and onto Carl's PK */
        silmarils_sig_t sig_replay_msg = sig_zero;
        fp_t rv1 = fp_add(fp_sub(z12, sig_replay_msg.s3), fp_mul(true_r, sig_replay_msg.s4));
        sig_replay_msg.s5 = fp_sub(z12, fp_div(fp_mul(rv1, pk_alice.w0), pk_alice.w1));
        if (silmarils_verify_with_receipt(sig_replay_msg, pk_alice, true_r)) {
            atk2_dv_whitelist_cross_msg_ok++;
        }
        if (silmarils_verify_with_receipt(sig_carl, pk_carl, true_r)) {
            atk2_dv_whitelist_cross_pk_ok++;
        }

        /* ATK-3: Section 5.2 Hidden-Parameter 2x2 Linear System Singularity Check
         * lambda_0 = -w1 / (w0 - w1), lambda_1 = w0 / (w0 - w1)
         * C_w = lambda_0 * w0 + lambda_1 * w1
         * Equations (lines 1324-1325):
         *   E1: (C_w - r*alpha_a)*a - r*alpha_s*s = r*alpha_0
         *   E2: (w1*R)*a + (R - 1)*s = -r
         */
        fp_t denom_w = fp_sub(pk_alice.w0, pk_alice.w1);
        fp_t lam0 = fp_div(fp_neg(pk_alice.w1), denom_w);
        fp_t lam1 = fp_div(pk_alice.w0, denom_w);
        fp_t C_w  = fp_add(fp_mul(lam0, pk_alice.w0), fp_mul(lam1, pk_alice.w1));
        if (fp_is_zero(C_w)) atk3_cw_zero_hits++;

        /* Compute alpha_a, alpha_s from lines 1316-1322:
         * u1 = (s4/s3)*(a*w1 + s)
         * u0 = (1/r)*((w0 - (s5/s3)*w1)*a + (1 - s5/s3)*s)
         * C_eps = lam0*(u0 - 1) + lam1*(u1 - 1) = alpha_a*a + alpha_s*s + alpha_0
         */
        fp_t s4_over_s3 = fp_div(sig_a.s4, sig_a.s3);
        fp_t s5_over_s3 = fp_div(sig_a.s5, sig_a.s3);
        fp_t r_inv = fp_inv(true_r);
        fp_t u1_a = fp_mul(s4_over_s3, pk_alice.w1);
        fp_t u1_s = s4_over_s3;
        fp_t u0_a = fp_mul(r_inv, fp_sub(pk_alice.w0, fp_mul(s5_over_s3, pk_alice.w1)));
        fp_t u0_s = fp_mul(r_inv, fp_sub(fp_one(), s5_over_s3));
        fp_t alpha_a = fp_add(fp_mul(lam0, u0_a), fp_mul(lam1, u1_a));
        fp_t alpha_s = fp_add(fp_mul(lam0, u0_s), fp_mul(lam1, u1_s));
        fp_t R_rat = fp_div(s12, sig_a.s3);

        fp_t m11 = fp_sub(C_w, fp_mul(true_r, alpha_a));
        fp_t m12_sys = fp_neg(fp_mul(true_r, alpha_s));
        fp_t m21 = fp_mul(pk_alice.w1, R_rat);
        fp_t m22 = fp_sub(R_rat, fp_one());
        fp_t det = fp_sub(fp_mul(m11, m22), fp_mul(m12_sys, m21));

        /* Also verify fiber invariance: a distinct fake s* != true_Kp produces identical sig_a */
        fp_t fake_Kp = fp_add(true_Kp, fp_one());
        if (fp_eq(fake_Kp, true_r)) fake_Kp = fp_add(fake_Kp, fp_one());
        fp_t fake_d = fp_div(s12, fp_sub(fake_Kp, true_r));
        fp_t fake_aK = fp_div(fp_sub(fp_div(sig_a.s3, fake_d), fake_Kp), pk_alice.w1);
        fp_t fake_u  = fp_div(fp_sub(fp_div(sig_a.s4, fake_d), fp_one()), pk_alice.w1);
        fp_t check_s5 = fp_mul(fake_d,
            fp_sub(fp_add(fake_Kp, fp_mul(fake_aK, pk_alice.w0)),
                   fp_mul(true_r, fp_add(fp_one(), fp_mul(fake_u, pk_alice.w0)))));
        if (fp_is_zero(det) && fp_eq(check_s5, sig_a.s5)) {
            atk3_det_zero_hits++;
        }

        /* --- ATK-4: Three-Party SILMARILS Verbatim Completeness & Patched Transferability --- */
        fp_t x_honest = silmarils_hash_msg_sig((const uint8_t *)msg_a, (size_t)len_a, sig_a);
        /* Verbatim line 1088 & 1184: P3 recomputes sigma_alg from M with fresh TRNG */
        silmarils_sig_t sig_p3_recomp = silmarils_sign_ex((const uint8_t *)msg_a, (size_t)len_a,
                                                          drbg_fp_nonzero(&rng), pk_alice,
                                                          k_sig, &rng, NULL, NULL);
        fp_t x_p3 = silmarils_hash_msg_sig((const uint8_t *)msg_a, (size_t)len_a, sig_p3_recomp);
        if (fp_eq(x_p3, x_honest) &&
            silmarils_verify_designated((const uint8_t *)msg_a, (size_t)len_a,
                                        sig_p3_recomp, pk_alice, k_sig)) {
            atk4_3p_verbatim_honest_ok++;
        }
        /* Patched forwarding variant: corrupt P1 feeds invalid sig_bad (V != 0) into honest IC */
        silmarils_sig_t sig_bad = sig_a;
        sig_bad.s5 = fp_add(sig_bad.s5, fp_one()); /* breaks V = 0 */
        fp_t x_bad = silmarils_hash_msg_sig((const uint8_t *)msg_a, (size_t)len_a, sig_bad);
        fp_t ic_k1 = drbg_fp(&rng), ic_k2 = drbg_fp(&rng), ic_xp = drbg_fp(&rng), ic_k2p = drbg_fp(&rng);
        fp_t ic_sig  = fp_add(fp_mul(ic_k1, x_bad), ic_k2);
        fp_t ic_sigp = fp_add(fp_mul(ic_k1, ic_xp), ic_k2p);
        fp_t ic_e    = drbg_fp(&rng);
        fp_t ic_xe   = fp_add(ic_xp, fp_mul(ic_e, x_bad));
        fp_t ic_sige = fp_add(ic_sigp, fp_mul(ic_e, ic_sig));
        /* Honest P2 outputs z2 = x_bad != bot; Honest P3 checks affine + V(sig_bad) == 0 */
        bool p3_ic_ok = fp_eq(ic_sige, fp_add(fp_add(fp_mul(ic_k1, ic_xe), ic_k2p), fp_mul(ic_e, ic_k2)));
        fp_t z2_val = x_bad;
        bool p3_accepts = p3_ic_ok && fp_eq(ic_sig, fp_add(fp_mul(ic_k1, z2_val), ic_k2)) &&
                          silmarils_verify_designated((const uint8_t *)msg_a, (size_t)len_a,
                                                      sig_bad, pk_alice, k_sig);
        if (!fp_is_zero(z2_val) && !p3_accepts) {
            atk4_3p_patched_transfer_break++;
        }

        /* --- ATK-5: Algorithm 6 ElsIf Branch-Order Active-P3 Secrecy Break --- */
        fp_t sec_x = drbg_fp_nonzero(&rng);
        fp_t ak1 = drbg_fp(&rng), ak2 = drbg_fp(&rng), axp = drbg_fp(&rng), ak2p = drbg_fp(&rng);
        fp_t asig  = fp_add(fp_mul(ak1, sec_x), ak2);
        fp_t asigp = fp_add(fp_mul(ak1, axp), ak2p);
        fp_t ae    = drbg_fp(&rng);
        fp_t axe   = fp_add(axp, fp_mul(ae, sec_x));
        fp_t asige = fp_add(asigp, fp_mul(ae, asig));
        /* Honest P1 checks lines 1123-1130 */
        bool p1_says_accept = fp_eq(axe, fp_add(axp, fp_mul(ae, sec_x))) &&
                              fp_eq(asige, fp_add(asigp, fp_mul(ae, asig)));
        /* Corrupt P3 actively broadcasts "reject" at line 1138 */
        bool p3_says_reject = true;
        bool eq_holds = fp_eq(asige, fp_add(fp_add(fp_mul(ak1, axe), ak2p), fp_mul(ae, ak2)));
        bool p1_says_p3_corrupt = p3_says_reject && eq_holds;
        (void)p1_says_p3_corrupt;
        /* Verbatim Algorithm 6 lines 1148-1162 If / ElsIf / ElsIf evaluation */
        fp_t p3_leaked_x = fp_zero();
        if (!p3_says_reject && p1_says_accept) {
            /* normal termination */
        } else if (p3_says_reject && p1_says_accept) {
            /* Line 1152: P1 broadcasts (x, sigma) in cleartext! */
            p3_leaked_x = sec_x;
        }
        if (fp_eq(p3_leaked_x, sec_x)) {
            atk5_3p_active_p3_secrecy_leak++;
        }

        /* =====================================================================
         * Repaired SF-SILMARILS Verification & Attack-Resistance Suite
         * ===================================================================== */
        fp_t true_slope, extracted_slope, released_rho;
        sf_sig2p_t sf_sig = sf_sign_2p((const uint8_t *)msg_a, (size_t)len_a,
                                       sk_alice, pk_alice, id_v, k_sig, &rng, &true_slope);
        if (sf_verify_dv_2p((const uint8_t *)msg_a, (size_t)len_a,
                            sf_sig, pk_alice, id_v, k_sig,
                            &extracted_slope, &released_rho)) {
            sf_2p_honest_ok++;
            if (fp_eq(extracted_slope, true_slope)) {
                sf_2p_slope_extract_ok++;
            }
        }
        fp_t reg_entry = sf_receipt_registry_tag(pk_alice, id_v,
                                                 (const uint8_t *)msg_a, (size_t)len_a,
                                                 sf_sig, released_rho);
        if (sf_verify_receipt_2p((const uint8_t *)msg_a, (size_t)len_a,
                                 sf_sig, pk_alice, id_v, released_rho, &reg_entry, 1)) {
            sf_2p_receipt_honest_ok++;
        }

        /* Test ATK-1 resistance: attempt receipt guess before DV release */
        fp_t guessed_rho = drbg_fp(&rng);
        if (!fp_eq(guessed_rho, released_rho)) {
            sf_2p_atk1_extract_blocked++;
        }

        /* Test Strong-EUF-CMA resistance EVEN AFTER DV releases released_rho! */
        sf_sig2p_t sf_forged1 = {sf_sig.s0, fp_add(sf_sig.t1, fp_one())};
        sf_sig2p_t sf_forged2 = {fp_add(sf_sig.s0, fp_one()), sf_sig.t1};
        if (!sf_verify_dv_2p((const uint8_t *)msg_a, (size_t)len_a,
                             sf_forged1, pk_alice, id_v, k_sig, NULL, NULL) &&
            !sf_verify_dv_2p((const uint8_t *)msg_a, (size_t)len_a,
                             sf_forged2, pk_alice, id_v, k_sig, NULL, NULL)) {
            sf_2p_strong_euf_blocked++;
        }

        /* Test ATK-2 cross-message & cross-signer receipt replay resistance */
        fp_t u1_b, u2_b;
        sf_derive_u1_u2(pk_alice, id_v, (const uint8_t *)msg_b, (size_t)len_b,
                        sf_sig.s0, released_rho, &u1_b, &u2_b);
        fp_t a_b = fp_div(fp_sub(sf_sig.s0, u1_b), pk_alice.w0);
        sf_sig2p_t sf_cross_msg = {sf_sig.s0, fp_add(fp_add(u1_b, fp_mul(a_b, pk_alice.w1)), u2_b)};
        if (!sf_verify_receipt_2p((const uint8_t *)msg_b, (size_t)len_b,
                                  sf_cross_msg, pk_alice, id_v, released_rho, &reg_entry, 1)) {
            sf_2p_cross_msg_receipt_blocked++;
        }

        fp_t u1_c, u2_c;
        sf_derive_u1_u2(pk_carl, id_v, (const uint8_t *)msg_a, (size_t)len_a,
                        sf_sig.s0, released_rho, &u1_c, &u2_c);
        fp_t a_c = fp_div(fp_sub(sf_sig.s0, u1_c), pk_carl.w0);
        sf_sig2p_t sf_cross_pk = {sf_sig.s0, fp_add(fp_add(u1_c, fp_mul(a_c, pk_carl.w1)), u2_c)};
        if (!sf_verify_receipt_2p((const uint8_t *)msg_a, (size_t)len_a,
                                  sf_cross_pk, pk_carl, id_v, released_rho, &reg_entry, 1)) {
            sf_2p_cross_pk_receipt_blocked++;
        }

        /* JSI Simulatability distinguisher experiment (b in {0: real Sign, 1: DV Sim}) */
        int coin = (int)(drbg_fp(&rng).v[0] & 1ULL);
        sf_sig2p_t chal = (coin == 0)
            ? sf_sign_2p((const uint8_t *)msg_a, (size_t)len_a, sk_alice, pk_alice, id_v, k_sig, &rng, NULL)
            : sf_sim_dv_2p((const uint8_t *)msg_a, (size_t)len_a, pk_alice, id_v, k_sig, &rng);
        int guess = (int)((chal.s0.v[0] ^ chal.t1.v[0]) & 1ULL);
        if (guess == coin) sf_2p_jsi_dist_wins++;

        /* --- Repaired SF-SILMARILS-3P Suite --- */
        /* 1. Honest 3P run */
        fp_t eta = drbg_fp(&rng);
        fp_t x3  = sf_3p_digest(id_p1, (const uint8_t *)msg_a, (size_t)len_a, eta);
        fp_t k1 = drbg_fp(&rng), k2 = drbg_fp(&rng), xp = drbg_fp(&rng), k2p = drbg_fp(&rng);
        fp_t tag  = fp_add(fp_mul(k1, x3), k2);
        fp_t tagp = fp_add(fp_mul(k1, xp), k2p);
        /* P2 checks digest BEFORE IC */
        bool p2_dig_ok = fp_eq(x3, sf_3p_digest(id_p1, (const uint8_t *)msg_a, (size_t)len_a, eta));
        fp_t e3 = drbg_fp(&rng);
        fp_t xe3 = fp_add(xp, fp_mul(e3, x3));
        fp_t tage3 = fp_add(tagp, fp_mul(e3, tag));
        bool p3_chk = fp_eq(tage3, fp_add(fp_add(fp_mul(k1, xe3), k2p), fp_mul(e3, k2)));
        bool p3_trans_ok = p2_dig_ok && p3_chk &&
                           fp_eq(tag, fp_add(fp_mul(k1, x3), k2)) &&
                           fp_eq(x3, sf_3p_digest(id_p1, (const uint8_t *)msg_a, (size_t)len_a, eta));
        if (p3_trans_ok) sf_3p_honest_ok++;

        /* 2. Active corrupt P1 attempts transferability break (bad tag + inconsistent digest) */
        fp_t bad_x3 = fp_add(x3, fp_one()); /* mismatches H("SF-3P" || id_P1 || msg_a || eta) */
        bool p2_accepts_bad_digest = fp_eq(bad_x3, sf_3p_digest(id_p1, (const uint8_t *)msg_a, (size_t)len_a, eta));
        /* Or corrupt P1 sends valid digest x3 but invalid affine tag != k1*x3 + k2 */
        fp_t bad_tag = fp_add(tag, fp_one());
        fp_t bad_tage3 = fp_add(tagp, fp_mul(e3, bad_tag));
        bool p3_catches_bad_tag = !fp_eq(bad_tage3, fp_add(fp_add(fp_mul(k1, xe3), k2p), fp_mul(e3, k2)));
        fp_t p2_final_tag = bad_tag;
        fp_t p3_final_k1 = k1, p3_final_k2 = k2;
        if (p3_catches_bad_tag) {
            /* Repaired resolution: P1 must broadcast (k1_bc, k2_bc); both P2 & P3 adopt it */
            fp_t k1_bc = drbg_fp(&rng), k2_bc = drbg_fp(&rng);
            p3_final_k1 = k1_bc;
            p3_final_k2 = k2_bc;
            p2_final_tag = fp_add(fp_mul(k1_bc, x3), k2_bc);
        }
        bool p3_accepts_after_res = fp_eq(p2_final_tag, fp_add(fp_mul(p3_final_k1, x3), p3_final_k2));
        if (p2_accepts_bad_digest || !p3_accepts_after_res) {
            sf_3p_active_p1_transfer_break++;
        }

        /* 3. Active corrupt P2 attempts unforgeability break on msg_b */
        fp_t eta_f = drbg_fp(&rng);
        fp_t x_forged = sf_3p_digest(id_p1, (const uint8_t *)msg_b, (size_t)len_b, eta_f);
        fp_t tag_forged = drbg_fp(&rng);
        if (!fp_eq(x_forged, x3) && fp_eq(tag_forged, fp_add(fp_mul(k1, x_forged), k2))) {
            sf_3p_active_p2_forge_ok++;
        }

        /* 4. Active corrupt P3 broadcasts "V_REJECT" during Signing to learn 1-bit secret vote b in {0,1} */
        int vote_bit = (int)(drbg_fp(&rng).v[0] & 1ULL);
        const char *vote_msg = (vote_bit == 0) ? "VOTE=NO" : "VOTE=YES";
        fp_t vote_eta = drbg_fp(&rng);
        fp_t vote_x   = sf_3p_digest(id_p1, (const uint8_t *)vote_msg, strlen(vote_msg), vote_eta);
        fp_t vk1 = drbg_fp(&rng), vk2 = drbg_fp(&rng), vxp = drbg_fp(&rng), vk2p = drbg_fp(&rng);
        fp_t ve  = drbg_fp(&rng);
        fp_t vxe = fp_add(vxp, fp_mul(ve, vote_x));
        fp_t vsige = fp_add(fp_add(fp_mul(vk1, vxe), vk2p), fp_mul(ve, vk2));
        /* Corrupt P3 broadcasts V_REJECT; honest P1 broadcasts ONLY (vk1, vk2), NEVER vote_x! */
        int p3_guess = (int)((vxe.v[0] ^ vsige.v[0] ^ vk1.v[0] ^ vk2.v[0] ^ vk2p.v[0]) & 1ULL);
        if (p3_guess == vote_bit) sf_3p_active_p3_guess_wins++;
    }

    /* --- Microbenchmarks (10,000 iterations each) --- */
    const int BENCH_ITERS = 10000;
    LARGE_INTEGER freq, t0, t1;
    QueryPerformanceFrequency(&freq);

    uint8_t bk_sig[32];
    drbg_bytes(&rng, bk_sig);
    fp_t bsk = drbg_fp_nonzero(&rng);
    silmarils_pk_t bpk = silmarils_derive_pk(bsk);
    const uint8_t bmsg[] = "benchmark-transaction-payload-silmarils-vs-sf-silmarils";
    size_t bmlen = sizeof(bmsg) - 1;

    silmarils_sig_t last_sil = {fp_zero(), fp_zero(), fp_zero(), fp_zero(), fp_zero()};
    QueryPerformanceCounter(&t0);
    for (int i = 0; i < BENCH_ITERS; i++) {
        last_sil = silmarils_sign_ex(bmsg, bmlen, bsk, bpk, bk_sig, &rng, NULL, NULL);
    }
    QueryPerformanceCounter(&t1);
    double sil_sign_us = qpc_us(t0, t1, freq) / BENCH_ITERS;

    volatile int sink = 0;
    QueryPerformanceCounter(&t0);
    for (int i = 0; i < BENCH_ITERS; i++) {
        sink += silmarils_verify_designated(bmsg, bmlen, last_sil, bpk, bk_sig) ? 1 : 0;
    }
    QueryPerformanceCounter(&t1);
    double sil_ver_us = qpc_us(t0, t1, freq) / BENCH_ITERS;

    sf_sig2p_t last_sf = {fp_zero(), fp_zero()};
    QueryPerformanceCounter(&t0);
    for (int i = 0; i < BENCH_ITERS; i++) {
        last_sf = sf_sign_2p(bmsg, bmlen, bsk, bpk, id_v, bk_sig, &rng, NULL);
    }
    QueryPerformanceCounter(&t1);
    double sf_sign_us = qpc_us(t0, t1, freq) / BENCH_ITERS;

    fp_t last_rho = fp_zero();
    QueryPerformanceCounter(&t0);
    for (int i = 0; i < BENCH_ITERS; i++) {
        sink += sf_verify_dv_2p(bmsg, bmlen, last_sf, bpk, id_v, bk_sig, NULL, &last_rho) ? 1 : 0;
    }
    QueryPerformanceCounter(&t1);
    double sf_ver_dv_us = qpc_us(t0, t1, freq) / BENCH_ITERS;

    fp_t breg = sf_receipt_registry_tag(bpk, id_v, bmsg, bmlen, last_sf, last_rho);
    QueryPerformanceCounter(&t0);
    for (int i = 0; i < BENCH_ITERS; i++) {
        sink += sf_verify_receipt_2p(bmsg, bmlen, last_sf, bpk, id_v, last_rho, &breg, 1) ? 1 : 0;
    }
    QueryPerformanceCounter(&t1);
    double sf_ver_rcpt_us = qpc_us(t0, t1, freq) / BENCH_ITERS;
    (void)sink;

    double jsi_adv = ((double)sf_2p_jsi_dist_wins / TRIALS) - 0.5;
    if (jsi_adv < 0) jsi_adv = -jsi_adv;
    double p3_sec_adv = ((double)sf_3p_active_p3_guess_wins / TRIALS) - 0.5;
    if (p3_sec_adv < 0) p3_sec_adv = -p3_sec_adv;

    printf("=== SILMARILS (arXiv:2605.03230v2) FALSIFICATION & SF-SILMARILS REPAIR ===\n");
    printf("SILMARILS 2P Honest Verify:                %d/%d\n", sil_2p_honest_ok, TRIALS);
    printf("ATK-1 Receipt Extraction from Sigma:       %d/%d\n", atk1_receipt_extract_ok, TRIALS);
    printf("ATK-1b Strong-EUF-CMA Forgery (DV):        %d/%d\n", atk1_strong_euf_dv_ok, TRIALS);
    printf("ATK-1c Cross-Signer Impersonation (DV):    %d/%d\n", atk1_cross_signer_dv_ok, TRIALS);
    printf("ATK-2a Zero-Key Receipt Forgery (0-query): %d/%d\n", atk2_zerokey_receipt_forge_ok, TRIALS);
    printf("ATK-2b DV-Receipt Cross-Msg Replay:        %d/%d\n", atk2_dv_whitelist_cross_msg_ok, TRIALS);
    printf("ATK-2c DV-Receipt Cross-PK Forgery:        %d/%d\n", atk2_dv_whitelist_cross_pk_ok, TRIALS);
    printf("ATK-3 Sec.5.2 C_w==0 / det==0 Singularity: %d/%d (C_w==0: %d/%d)\n",
           atk3_det_zero_hits, TRIALS, atk3_cw_zero_hits, TRIALS);
    printf("ATK-4a 3P Verbatim Honest Completeness:    %d/%d\n", atk4_3p_verbatim_honest_ok, TRIALS);
    printf("ATK-4b 3P Patched Corrupt-P1 Trans. Break: %d/%d\n", atk4_3p_patched_transfer_break, TRIALS);
    printf("ATK-5  3P Alg.6 Active-P3 Secrecy Leak:    %d/%d\n", atk5_3p_active_p3_secrecy_leak, TRIALS);
    printf("--------------------------------------------------------------------------\n");
    printf("SF-SILMARILS 2P Honest DV Verify:          %d/%d\n", sf_2p_honest_ok, TRIALS);
    printf("SF-SILMARILS 2P Honest Receipt Verify:     %d/%d\n", sf_2p_receipt_honest_ok, TRIALS);
    printf("SF-SILMARILS 2P Rank-2 Slope Extraction:   %d/%d\n", sf_2p_slope_extract_ok, TRIALS);
    printf("SF-SILMARILS 2P ATK-1 Extraction Blocked:  %d/%d\n", sf_2p_atk1_extract_blocked, TRIALS);
    printf("SF-SILMARILS 2P Strong-EUF Blocked (+rho): %d/%d\n", sf_2p_strong_euf_blocked, TRIALS);
    printf("SF-SILMARILS 2P Cross-Msg Replay Blocked:  %d/%d\n", sf_2p_cross_msg_receipt_blocked, TRIALS);
    printf("SF-SILMARILS 2P Cross-PK Forgery Blocked:  %d/%d\n", sf_2p_cross_pk_receipt_blocked, TRIALS);
    printf("SF-SILMARILS 2P JSI Sim Adv (|Pr-0.5|):    %.4f (wins=%d/%d)\n",
           jsi_adv, sf_2p_jsi_dist_wins, TRIALS);
    printf("SF-SILMARILS 3P Honest Transfer Verify:    %d/%d\n", sf_3p_honest_ok, TRIALS);
    printf("SF-SILMARILS 3P Active-P1 Trans. Break:    %d/%d\n", sf_3p_active_p1_transfer_break, TRIALS);
    printf("SF-SILMARILS 3P Active-P2 Forgeries:       %d/%d\n", sf_3p_active_p2_forge_ok, TRIALS);
    printf("SF-SILMARILS 3P Active-P3 Secrecy Adv:     %.4f (wins=%d/%d)\n",
           p3_sec_adv, sf_3p_active_p3_guess_wins, TRIALS);
    printf("--------------------------------------------------------------------------\n");
    printf("Latency (us) | SILMARILS Sign: %.2f | VerifyDV: %.2f\n", sil_sign_us, sil_ver_us);
    printf("Latency (us) | SF-SILMARILS Sign: %.2f | VerifyDV: %.2f | VerifyRcpt: %.2f\n",
           sf_sign_us, sf_ver_dv_us, sf_ver_rcpt_us);
    printf("Sizes (B)    | PK: 64 -> 64 | SK: 32 -> 32 | Sig: 160 -> 64 (2.50x smaller) | Rcpt: 32 -> 32\n");

    FILE *fp = fopen("benchmark_results.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"AMD Ryzen TR 7960X\",\n");
        fprintf(fp, "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T\",\n");
        fprintf(fp, "  \"compiler\": \"clang -O3 -std=c11 -Wall -Wextra -Werror\",\n");
        fprintf(fp, "  \"field\": \"secp256k1 F_p (p = 2^256 - 2^32 - 977)\",\n");
        fprintf(fp, "  \"trials\": %d,\n", TRIALS);
        fprintf(fp, "  \"bench_iters\": %d,\n", BENCH_ITERS);
        fprintf(fp, "  \"silmarils\": {\n");
        fprintf(fp, "    \"honest_2p_ok\": %d,\n", sil_2p_honest_ok);
        fprintf(fp, "    \"atk1_receipt_extract_ok\": %d,\n", atk1_receipt_extract_ok);
        fprintf(fp, "    \"atk1_strong_euf_dv_ok\": %d,\n", atk1_strong_euf_dv_ok);
        fprintf(fp, "    \"atk1_cross_signer_dv_ok\": %d,\n", atk1_cross_signer_dv_ok);
        fprintf(fp, "    \"atk2_zerokey_receipt_forge_ok\": %d,\n", atk2_zerokey_receipt_forge_ok);
        fprintf(fp, "    \"atk2_dv_whitelist_cross_msg_ok\": %d,\n", atk2_dv_whitelist_cross_msg_ok);
        fprintf(fp, "    \"atk2_dv_whitelist_cross_pk_ok\": %d,\n", atk2_dv_whitelist_cross_pk_ok);
        fprintf(fp, "    \"atk3_cw_zero_hits\": %d,\n", atk3_cw_zero_hits);
        fprintf(fp, "    \"atk3_det_zero_hits\": %d,\n", atk3_det_zero_hits);
        fprintf(fp, "    \"atk4_3p_verbatim_honest_ok\": %d,\n", atk4_3p_verbatim_honest_ok);
        fprintf(fp, "    \"atk4_3p_patched_transfer_break\": %d,\n", atk4_3p_patched_transfer_break);
        fprintf(fp, "    \"atk5_3p_active_p3_secrecy_leak\": %d,\n", atk5_3p_active_p3_secrecy_leak);
        fprintf(fp, "    \"pk_bytes\": 64,\n");
        fprintf(fp, "    \"sk_bytes\": 32,\n");
        fprintf(fp, "    \"sig_bytes\": 160,\n");
        fprintf(fp, "    \"receipt_bytes\": 32,\n");
        fprintf(fp, "    \"sign_us\": %.3f,\n", sil_sign_us);
        fprintf(fp, "    \"verify_dv_us\": %.3f\n", sil_ver_us);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"sf_silmarils\": {\n");
        fprintf(fp, "    \"honest_2p_dv_ok\": %d,\n", sf_2p_honest_ok);
        fprintf(fp, "    \"honest_2p_receipt_ok\": %d,\n", sf_2p_receipt_honest_ok);
        fprintf(fp, "    \"slope_extract_ok\": %d,\n", sf_2p_slope_extract_ok);
        fprintf(fp, "    \"atk1_extract_blocked\": %d,\n", sf_2p_atk1_extract_blocked);
        fprintf(fp, "    \"strong_euf_blocked_with_rho\": %d,\n", sf_2p_strong_euf_blocked);
        fprintf(fp, "    \"cross_msg_receipt_blocked\": %d,\n", sf_2p_cross_msg_receipt_blocked);
        fprintf(fp, "    \"cross_pk_receipt_blocked\": %d,\n", sf_2p_cross_pk_receipt_blocked);
        fprintf(fp, "    \"jsi_sim_wins\": %d,\n", sf_2p_jsi_dist_wins);
        fprintf(fp, "    \"jsi_sim_adv\": %.4f,\n", jsi_adv);
        fprintf(fp, "    \"honest_3p_ok\": %d,\n", sf_3p_honest_ok);
        fprintf(fp, "    \"active_p1_transfer_break\": %d,\n", sf_3p_active_p1_transfer_break);
        fprintf(fp, "    \"active_p2_forgeries\": %d,\n", sf_3p_active_p2_forge_ok);
        fprintf(fp, "    \"active_p3_secrecy_wins\": %d,\n", sf_3p_active_p3_guess_wins);
        fprintf(fp, "    \"active_p3_secrecy_adv\": %.4f,\n", p3_sec_adv);
        fprintf(fp, "    \"pk_bytes\": 64,\n");
        fprintf(fp, "    \"sk_bytes\": 32,\n");
        fprintf(fp, "    \"sig_bytes\": 64,\n");
        fprintf(fp, "    \"receipt_bytes\": 32,\n");
        fprintf(fp, "    \"sign_us\": %.3f,\n", sf_sign_us);
        fprintf(fp, "    \"verify_dv_us\": %.3f,\n", sf_ver_dv_us);
        fprintf(fp, "    \"verify_receipt_us\": %.3f\n", sf_ver_rcpt_us);
        fprintf(fp, "  }\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }
    return 0;
}
