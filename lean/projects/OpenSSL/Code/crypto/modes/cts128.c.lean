import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Cts128

open C99

c_tu_begin sourceTU "crypto/modes/cts128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_proto void CRYPTO_cbc128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_proto void CRYPTO_cbc128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_fn size_t CRYPTO_cts128_encrypt_block(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t residue;
  size_t n;
  if (len <= 16)
    return 0;
  if ((residue = len % 16) == 0)
    residue = 16;
  len -= residue;
  CRYPTO_cbc128_encrypt(in, out, len, key, ivec, block);
  in += len;
  out += len;
  for (n = 0; n < residue; ++n)
    ivec[n] ^= in[n];
  (*block)(ivec, ivec, key);
  memcpy(out, out - 16, residue);
  memcpy(out - 16, ivec, 16);
  return len + residue;
}

c_fn size_t CRYPTO_nistcts128_encrypt_block(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t residue;
  size_t n;
  if (len < 16)
    return 0;
  residue = len % 16;
  len -= residue;
  CRYPTO_cbc128_encrypt(in, out, len, key, ivec, block);
  if (residue == 0)
    return len;
  in += len;
  out += len;
  for (n = 0; n < residue; ++n)
    ivec[n] ^= in[n];
  (*block)(ivec, ivec, key);
  memcpy(out - 16 + residue, ivec, 16);
  return len + residue;
}

c_union c2lean_anon_1 {
  size_t align;
  unsigned char c[16];
};

c_fn size_t CRYPTO_cts128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, cbc128_f cbc) {
  size_t residue;
  union c2lean_anon_1 tmp;
  if (len <= 16)
    return 0;
  if ((residue = len % 16) == 0)
    residue = 16;
  len -= residue;
  (*cbc)(in, out, len, key, ivec, 1);
  in += len;
  out += len;
  memset(tmp.c, 0, (sizeof((tmp))));
  memcpy(tmp.c, in, residue);
  memcpy(out, out - 16, residue);
  (*cbc)(tmp.c, out - 16, 16, key, ivec, 1);
  return len + residue;
}

c_union c2lean_anon_2 {
  size_t align;
  unsigned char c[16];
};

c_fn size_t CRYPTO_nistcts128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, cbc128_f cbc) {
  size_t residue;
  union c2lean_anon_2 tmp;
  if (len < 16)
    return 0;
  residue = len % 16;
  len -= residue;
  (*cbc)(in, out, len, key, ivec, 1);
  if (residue == 0)
    return len;
  in += len;
  out += len;
  memset(tmp.c, 0, (sizeof((tmp))));
  memcpy(tmp.c, in, residue);
  (*cbc)(tmp.c, out - 16 + residue, 16, key, ivec, 1);
  return len + residue;
}

c_union c2lean_anon_3 {
  size_t align;
  unsigned char c[32];
};

c_fn size_t CRYPTO_cts128_decrypt_block(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t residue;
  size_t n;
  union c2lean_anon_3 tmp;
  if (len <= 16)
    return 0;
  if ((residue = len % 16) == 0)
    residue = 16;
  len -= 16 + residue;
  if (len) {
    CRYPTO_cbc128_decrypt(in, out, len, key, ivec, block);
    in += len;
    out += len;
  }
  (*block)(in, tmp.c + 16, key);
  memcpy(tmp.c, tmp.c + 16, 16);
  memcpy(tmp.c, in + 16, residue);
  (*block)(tmp.c, tmp.c, key);
  for (n = 0; n < 16; ++n) {
    unsigned char c = in[n];
    out[n] = tmp.c[n] ^ ivec[n];
    ivec[n] = c;
  }
  for (residue += 16; n < residue; ++n)
    out[n] = tmp.c[n] ^ in[n];
  return 16 + len + residue;
}

c_union c2lean_anon_4 {
  size_t align;
  unsigned char c[32];
};

c_fn size_t CRYPTO_nistcts128_decrypt_block(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t residue;
  size_t n;
  union c2lean_anon_4 tmp;
  if (len < 16)
    return 0;
  residue = len % 16;
  if (residue == 0) {
    CRYPTO_cbc128_decrypt(in, out, len, key, ivec, block);
    return len;
  }
  len -= 16 + residue;
  if (len) {
    CRYPTO_cbc128_decrypt(in, out, len, key, ivec, block);
    in += len;
    out += len;
  }
  (*block)(in + residue, tmp.c + 16, key);
  memcpy(tmp.c, tmp.c + 16, 16);
  memcpy(tmp.c, in, residue);
  (*block)(tmp.c, tmp.c, key);
  for (n = 0; n < 16; ++n) {
    unsigned char c = in[n];
    out[n] = tmp.c[n] ^ ivec[n];
    ivec[n] = in[n + residue];
    tmp.c[n] = c;
  }
  for (residue += 16; n < residue; ++n)
    out[n] = tmp.c[n] ^ tmp.c[n - 16];
  return 16 + len + residue;
}

c_union c2lean_anon_5 {
  size_t align;
  unsigned char c[32];
};

c_fn size_t CRYPTO_cts128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, cbc128_f cbc) {
  size_t residue;
  union c2lean_anon_5 tmp;
  if (len <= 16)
    return 0;
  if ((residue = len % 16) == 0)
    residue = 16;
  len -= 16 + residue;
  if (len) {
    (*cbc)(in, out, len, key, ivec, 0);
    in += len;
    out += len;
  }
  memset(tmp.c, 0, (sizeof((tmp))));
  (*cbc)(in, tmp.c, 16, key, tmp.c + 16, 0);
  memcpy(tmp.c, in + 16, residue);
  (*cbc)(tmp.c, tmp.c, 32, key, ivec, 0);
  memcpy(out, tmp.c, 16 + residue);
  return 16 + len + residue;
}

c_union c2lean_anon_6 {
  size_t align;
  unsigned char c[32];
};

c_fn size_t CRYPTO_nistcts128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, cbc128_f cbc) {
  size_t residue;
  union c2lean_anon_6 tmp;
  if (len < 16)
    return 0;
  residue = len % 16;
  if (residue == 0) {
    (*cbc)(in, out, len, key, ivec, 0);
    return len;
  }
  len -= 16 + residue;
  if (len) {
    (*cbc)(in, out, len, key, ivec, 0);
    in += len;
    out += len;
  }
  memset(tmp.c, 0, (sizeof((tmp))));
  (*cbc)(in + residue, tmp.c, 16, key, tmp.c + 16, 0);
  memcpy(tmp.c, in, residue);
  (*cbc)(tmp.c, tmp.c, 32, key, ivec, 0);
  memcpy(out, tmp.c, 16 + residue);
  return 16 + len + residue;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Cts128
