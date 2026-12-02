import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAes.AesIge

open C99

c_tu_begin sourceTU "crypto/aes/aes_ige.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_struct c2lean_anon_1 {
  unsigned long data[2];
};

c_typedef __c_aligned(1) struct c2lean_anon_1 aes_block_t;

c_fn void AES_ige_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc) {
  size_t n;
  size_t len = length / 16;
  if (length == 0)
    return;
  (void)((in && out && key && ivec) ? 0 : (OPENSSL_die("assertion failed: in && out && key && ivec", "crypto/aes/aes_ige.c", 58), 1));
  (void)(((1 == enc) || (0 == enc)) ? 0 : (OPENSSL_die("assertion failed: (AES_ENCRYPT == enc) || (AES_DECRYPT == enc)", "crypto/aes/aes_ige.c", 59), 1));
  (void)(((length % 16) == 0) ? 0 : (OPENSSL_die("assertion failed: (length % AES_BLOCK_SIZE) == 0", "crypto/aes/aes_ige.c", 60), 1));
  if (1 == enc) {
    if (in != out && (1 || ((size_t)in | (size_t)out | (size_t)ivec) % (sizeof(long)) == 0)) {
      aes_block_t * ivp = (aes_block_t *)ivec;
      aes_block_t * iv2p = (aes_block_t *)(ivec + 16);
      while (len) {
        aes_block_t * inp = (aes_block_t *)in;
        aes_block_t * outp = (aes_block_t *)out;
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          outp->data[n] = inp->data[n] ^ ivp->data[n];
        AES_encrypt((unsigned char *)outp->data, (unsigned char *)outp->data, key);
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          outp->data[n] ^= iv2p->data[n];
        ivp = outp;
        iv2p = inp;
        .-len;
        in += 16;
        out += 16;
      }
      memcpy(ivec, ivp->data, 16);
      memcpy(ivec + 16, iv2p->data, 16);
    } else {
      aes_block_t tmp;
      aes_block_t tmp2;
      aes_block_t iv;
      aes_block_t iv2;
      (iv) = *(const aes_block_t *)(ivec);
      (iv2) = *(const aes_block_t *)(ivec + 16);
      while (len) {
        (tmp) = *(const aes_block_t *)(in);
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          tmp2.data[n] = tmp.data[n] ^ iv.data[n];
        AES_encrypt((unsigned char *)tmp2.data, (unsigned char *)tmp2.data, key);
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          tmp2.data[n] ^= iv2.data[n];
        *(aes_block_t *)(out) = (tmp2);
        iv = tmp2;
        iv2 = tmp;
        .-len;
        in += 16;
        out += 16;
      }
      memcpy(ivec, iv.data, 16);
      memcpy(ivec + 16, iv2.data, 16);
    }
  } else {
    if (in != out && (1 || ((size_t)in | (size_t)out | (size_t)ivec) % (sizeof(long)) == 0)) {
      aes_block_t * ivp = (aes_block_t *)ivec;
      aes_block_t * iv2p = (aes_block_t *)(ivec + 16);
      while (len) {
        aes_block_t tmp;
        aes_block_t * inp = (aes_block_t *)in;
        aes_block_t * outp = (aes_block_t *)out;
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          tmp.data[n] = inp->data[n] ^ iv2p->data[n];
        AES_decrypt((unsigned char *)tmp.data, (unsigned char *)outp->data, key);
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          outp->data[n] ^= ivp->data[n];
        ivp = inp;
        iv2p = outp;
        .-len;
        in += 16;
        out += 16;
      }
      memcpy(ivec, ivp->data, 16);
      memcpy(ivec + 16, iv2p->data, 16);
    } else {
      aes_block_t tmp;
      aes_block_t tmp2;
      aes_block_t iv;
      aes_block_t iv2;
      (iv) = *(const aes_block_t *)(ivec);
      (iv2) = *(const aes_block_t *)(ivec + 16);
      while (len) {
        (tmp) = *(const aes_block_t *)(in);
        tmp2 = tmp;
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          tmp.data[n] ^= iv2.data[n];
        AES_decrypt((unsigned char *)tmp.data, (unsigned char *)tmp.data, key);
        for (n = 0; n < (16 / (sizeof(unsigned long))); ++n)
          tmp.data[n] ^= iv.data[n];
        *(aes_block_t *)(out) = (tmp);
        iv = tmp2;
        iv2 = tmp;
        .-len;
        in += 16;
        out += 16;
      }
      memcpy(ivec, iv.data, 16);
      memcpy(ivec + 16, iv2.data, 16);
    }
  }
}

c_fn void AES_bi_ige_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, const AES_KEY * key2, const unsigned char * ivec, int enc) {
  size_t n;
  size_t len = length;
  unsigned char tmp[16];
  unsigned char tmp2[16];
  unsigned char tmp3[16];
  unsigned char prev[16];
  const unsigned char * iv;
  const unsigned char * iv2;
  (void)((in && out && key && ivec) ? 0 : (OPENSSL_die("assertion failed: in && out && key && ivec", "crypto/aes/aes_ige.c", 194), 1));
  (void)(((1 == enc) || (0 == enc)) ? 0 : (OPENSSL_die("assertion failed: (AES_ENCRYPT == enc) || (AES_DECRYPT == enc)", "crypto/aes/aes_ige.c", 195), 1));
  (void)(((length % 16) == 0) ? 0 : (OPENSSL_die("assertion failed: (length % AES_BLOCK_SIZE) == 0", "crypto/aes/aes_ige.c", 196), 1));
  if (1 == enc) {
    iv = ivec;
    iv2 = ivec + 16;
    while (len >= 16) {
      for (n = 0; n < 16; ++n)
        out[n] = in[n] ^ iv[n];
      AES_encrypt(out, out, key);
      for (n = 0; n < 16; ++n)
        out[n] ^= iv2[n];
      iv = out;
      memcpy(prev, in, 16);
      iv2 = prev;
      len -= 16;
      in += 16;
      out += 16;
    }
    iv = ivec + 16 * 2;
    iv2 = ivec + 16 * 3;
    len = length;
    while (len >= 16) {
      out -= 16;
      memcpy(tmp, out, 16);
      for (n = 0; n < 16; ++n)
        out[n] ^= iv[n];
      AES_encrypt(out, out, key);
      for (n = 0; n < 16; ++n)
        out[n] ^= iv2[n];
      iv = out;
      memcpy(prev, tmp, 16);
      iv2 = prev;
      len -= 16;
    }
  } else {
    iv = ivec + 16 * 2;
    iv2 = ivec + 16 * 3;
    in += length;
    out += length;
    while (len >= 16) {
      in -= 16;
      out -= 16;
      memcpy(tmp, in, 16);
      memcpy(tmp2, in, 16);
      for (n = 0; n < 16; ++n)
        tmp[n] ^= iv2[n];
      AES_decrypt(tmp, out, key);
      for (n = 0; n < 16; ++n)
        out[n] ^= iv[n];
      memcpy(tmp3, tmp2, 16);
      iv = tmp3;
      iv2 = out;
      len -= 16;
    }
    iv = ivec;
    iv2 = ivec + 16;
    len = length;
    while (len >= 16) {
      memcpy(tmp, out, 16);
      memcpy(tmp2, out, 16);
      for (n = 0; n < 16; ++n)
        tmp[n] ^= iv2[n];
      AES_decrypt(tmp, out, key);
      for (n = 0; n < 16; ++n)
        out[n] ^= iv[n];
      memcpy(tmp3, tmp2, 16);
      iv = tmp3;
      iv2 = out;
      len -= 16;
      in += 16;
      out += 16;
    }
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoAes.AesIge
