import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Encode

open C99

c_tu_begin sourceTU "crypto/evp/encode.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_struct evp_Encode_Ctx_st {
  int num;
  unsigned char enc_data[80];
  int line_num;
  unsigned int flags;
};

c_proto size_t encode_base64_avx2(EVP_ENCODE_CTX * ctx, unsigned char * out, const unsigned char * src, int srclen, int newlines, int * wrap_cnt);

c_proto int decode_base64_avx2(EVP_ENCODE_CTX * ctx, unsigned char * dst, const unsigned char * src, int srclen, int swallow_ws, int * consumed_out);

c_proto size_t evp_encodeblock_int(EVP_ENCODE_CTX * ctx, unsigned char * t, const unsigned char * f, int dlen, int * wrap_cnt);

c_proto static unsigned char conv_ascii2bin(unsigned char a, const unsigned char * table);

c_proto static int evp_decodeblock_int(EVP_ENCODE_CTX * ctx, unsigned char * t, const unsigned char * f, int n, int eof);

c_global static const unsigned char data_ascii2bin[128] = {
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 224, 240, 255, 255, 241, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  224, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 62, 255, 242, 255, 63,
  52, 53, 54, 55, 56, 57, 58, 59,
  60, 61, 255, 255, 255, 0, 255, 255,
  255, 0, 1, 2, 3, 4, 5, 6,
  7, 8, 9, 10, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 21, 22,
  23, 24, 25, 255, 255, 255, 255, 255,
  255, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 36, 37, 38, 39, 40,
  41, 42, 43, 44, 45, 46, 47, 48,
  49, 50, 51, 255, 255, 255, 255, 255
};

c_global static const unsigned char srpdata_ascii2bin[128] = {
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 224, 240, 255, 255, 241, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  224, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 242, 62, 63,
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 255, 255, 255, 0, 255, 255,
  255, 10, 11, 12, 13, 14, 15, 16,
  17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 255, 255, 255, 255, 255,
  255, 36, 37, 38, 39, 40, 41, 42,
  43, 44, 45, 46, 47, 48, 49, 50,
  51, 52, 53, 54, 55, 56, 57, 58,
  59, 60, 61, 255, 255, 255, 255, 255
};

c_fn static unsigned char conv_ascii2bin(unsigned char a, const unsigned char * table) {
  if (a & 128)
    return 255;
  return table[a];
}

c_fn EVP_ENCODE_CTX * EVP_ENCODE_CTX_new(void) {
  return CRYPTO_zalloc((sizeof(EVP_ENCODE_CTX)), "crypto/evp/encode.c", 107);
}

c_fn void EVP_ENCODE_CTX_free(EVP_ENCODE_CTX * ctx) {
  CRYPTO_free(ctx, "crypto/evp/encode.c", 112);
}

c_fn int EVP_ENCODE_CTX_copy(EVP_ENCODE_CTX * dctx, const EVP_ENCODE_CTX * sctx) {
  memcpy(dctx, sctx, (sizeof(EVP_ENCODE_CTX)));
  return 1;
}

c_fn int EVP_ENCODE_CTX_num(EVP_ENCODE_CTX * ctx) {
  return ctx->num;
}

c_fn void evp_encode_ctx_set_flags(EVP_ENCODE_CTX * ctx, unsigned int flags) {
  ctx->flags = flags;
}

c_fn void EVP_EncodeInit(EVP_ENCODE_CTX * ctx) {
  ctx->num = 0;
  ctx->line_num = 0;
  ctx->flags = 0;
}

c_fn int EVP_EncodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl) {
  int i;
  size_t j;
  size_t total = 0;
  *outl = 0;
  if (inl <= 0)
    return 0;
  ((void)(0));
  if (48 - ctx->num > inl) {
    memcpy(&(ctx->enc_data[ctx->num]), in, inl);
    ctx->num += inl;
    return 1;
  }
  if (ctx->num != 0) {
    i = 48 - ctx->num;
    memcpy(&(ctx->enc_data[ctx->num]), in, i);
    in += i;
    inl -= i;
    int wrap_cnt = 0;
    j = evp_encodeblock_int(ctx, out, ctx->enc_data, 48, &wrap_cnt);
    ctx->num = 0;
    out += j;
    total = j;
    *out = '\x00';
  }
  int wrap_cnt = 0;
  if (48 % 3 != 0) {
    j = evp_encodeblock_int(ctx, out, in, inl - (inl % 48), &wrap_cnt);
  } else {
    if (((OPENSSL_ia32cap_P[2] & (1U << 5)) != 0)) {
      const int newlines = !(ctx->flags & 1) ? 48 : 0;
      j = encode_base64_avx2(ctx, (unsigned char *)out, (const unsigned char *)in, inl - (inl % 48), newlines, &wrap_cnt);
    } else {
      j = evp_encodeblock_int(ctx, out, in, inl - (inl % 48), &wrap_cnt);
    }
  }
  in += inl - (inl % 48);
  inl -= inl - (inl % 48);
  out += j;
  total += j;
  if ((ctx->flags & 1) == 0 && 48 % 3 != 0) {
    *(out++) = '\x0a';
    total++;
  }
  *out = '\x00';
  if (total > 2147483647) {
    *outl = 0;
    return 0;
  }
  if (inl != 0)
    memcpy(&(ctx->enc_data[0]), in, inl);
  ctx->num = inl;
  *outl = (int)total;
  return 1;
}

c_fn void EVP_EncodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl) {
  size_t ret = 0;
  int wrap_cnt = 0;
  if (ctx->num != 0) {
    ret = evp_encodeblock_int(ctx, out, ctx->enc_data, ctx->num, &wrap_cnt);
    if (ret > 0) {
      if ((ctx->flags & 1) == 0)
        out[ret++] = '\x0a';
      out[ret] = '\x00';
      ctx->num = 0;
    }
  }
  *outl = (int)ret;
}

c_fn int EVP_EncodeBlock(unsigned char * t, const unsigned char * f, int dlen) {
  int wrap_cnt = 0;
  if (t == ((void *)0) || dlen < 0 || (dlen > 0 && f == ((void *)0)))
    return 0;
  if (((OPENSSL_ia32cap_P[2] & (1U << 5)) != 0))
    return (int)encode_base64_avx2(((void *)0), t, f, dlen, 0, &wrap_cnt);
  return (int)evp_encodeblock_int(((void *)0), t, f, dlen, &wrap_cnt);
}

c_fn void EVP_DecodeInit(EVP_ENCODE_CTX * ctx) {
  ctx->num = 0;
  ctx->line_num = 0;
  ctx->flags = 0;
}

c_fn int EVP_DecodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl) {
  int seof = 0;
  int eof = 0;
  int rv = -1;
  int ret = 0;
  int i;
  int v;
  int tmp;
  int n;
  int decoded_len;
  unsigned char * d;
  const unsigned char * table;
  n = ctx->num;
  d = ctx->enc_data;
  if (n > 0 && d[n - 1] == '=') {
    eof++;
    if (n > 1 && d[n - 2] == '=')
      eof++;
  }
  if (inl == 0) {
    rv = 0;
    goto end;
  }
  if ((ctx->flags & 2) != 0)
    table = srpdata_ascii2bin;
  else
    table = data_ascii2bin;
  if (((OPENSSL_ia32cap_P[2] & (1U << 5)) != 0) && eof == 0 && n == 0 && inl >= 64) {
    int fast_consumed = 0;
    int decoded = decode_base64_avx2(ctx, out, in, inl, 1, &fast_consumed);
    if (!__builtin_expect(!!((decoded >= 0) != 0), 1)) {
      rv = -1;
      goto end;
    }
    ret += decoded;
    out += decoded;
    in += fast_consumed;
    inl -= fast_consumed;
    n = ctx->num;
    d = ctx->enc_data;
  }
  for (i = 0; i < inl; i++) {
    tmp = *(in++);
    v = conv_ascii2bin(tmp, table);
    if (v == 255) {
      rv = -1;
      goto end;
    }
    if (tmp == '=') {
      eof++;
    } else
      if (eof > 0 && (!(((v) | 19) == 243))) {
        rv = -1;
        goto end;
      }
    if (eof > 2) {
      rv = -1;
      goto end;
    }
    if (v == 242) {
      seof = 1;
      goto tail;
    }
    if ((!(((v) | 19) == 243))) {
      if (n >= 64) {
        rv = -1;
        goto end;
      }
      (void)((n < (int)(sizeof((ctx->enc_data)))) ? 0 : (OPENSSL_die("assertion failed: n < (int)sizeof(ctx->enc_data)", "crypto/evp/encode.c", 353), 1));
      d[n++] = tmp;
    }
    if (n == 64) {
      decoded_len = evp_decodeblock_int(ctx, out, d, n, eof);
      n = 0;
      if (decoded_len < 0 || (decoded_len == 0 && eof > 0)) {
        rv = -1;
        goto end;
      }
      ret += decoded_len;
      out += decoded_len;
    }
  }
  tail:
  if (n > 0) {
    if ((n & 3) == 0) {
      decoded_len = evp_decodeblock_int(ctx, out, d, n, eof);
      n = 0;
      if (decoded_len < 0 || (decoded_len == 0 && eof > 0)) {
        rv = -1;
        goto end;
      }
      ret += decoded_len;
    } else
      if (seof) {
        rv = -1;
        goto end;
      }
  }
  rv = seof || (n == 0 && eof) ? 0 : 1;
  end:
  *outl = ret;
  ctx->num = n;
  return rv;
}

c_fn static inline int evp_decodeblock_trim(const unsigned char * * f, int n, const unsigned char * table) {
  while ((n > 0) && (conv_ascii2bin(**f, table) == 224)) {
    (*f)++;
    n.-;
  }
  while ((n > 3) && ((((conv_ascii2bin((*f)[n - 1], table)) | 19) == 243)))
    n.-;
  return n;
}

c_fn static int evp_decodeblock_int(EVP_ENCODE_CTX * ctx, unsigned char * t, const unsigned char * f, int n, int eof) {
  int i;
  int ret = 0;
  int a;
  int b;
  int c;
  int d;
  unsigned long l;
  const unsigned char * table;
  if (eof < -1 || eof > 2 || n < 0 || (n > 0 && (f == ((void *)0) || t == ((void *)0))))
    return -1;
  if (ctx != ((void *)0) && (ctx->flags & 2) != 0)
    table = srpdata_ascii2bin;
  else
    table = data_ascii2bin;
  n = evp_decodeblock_trim(&f, n, table);
  if (n % 4 != 0)
    return -1;
  if (n == 0)
    return 0;
  for (i = 0; i < n - 4; i += 4) {
    a = conv_ascii2bin(*(f++), table);
    b = conv_ascii2bin(*(f++), table);
    c = conv_ascii2bin(*(f++), table);
    d = conv_ascii2bin(*(f++), table);
    if ((a | b | c | d) & 128)
      return -1;
    l = ((((unsigned long)a) << 18L) | (((unsigned long)b) << 12L) | (((unsigned long)c) << 6L) | (((unsigned long)d)));
    *(t++) = (unsigned char)(l >> 16L) & 255;
    *(t++) = (unsigned char)(l >> 8L) & 255;
    *(t++) = (unsigned char)(l) & 255;
    ret += 3;
  }
  a = conv_ascii2bin(*(f++), table);
  b = conv_ascii2bin(*(f++), table);
  c = conv_ascii2bin(*(f++), table);
  d = conv_ascii2bin(*(f++), table);
  if ((a | b | c | d) & 128)
    return -1;
  l = ((((unsigned long)a) << 18L) | (((unsigned long)b) << 12L) | (((unsigned long)c) << 6L) | (((unsigned long)d)));
  if (eof == -1)
    eof = (c == '=') + (d == '=');
  switch (eof) {
  case 2:
    *t = (unsigned char)(l >> 16L) & 255;
  break;
  case 1:
    *(t++) = (unsigned char)(l >> 16L) & 255;
  *t = (unsigned char)(l >> 8L) & 255;
  break;
  case 0:
    *(t++) = (unsigned char)(l >> 16L) & 255;
  *(t++) = (unsigned char)(l >> 8L) & 255;
  *t = (unsigned char)(l) & 255;
  break;
  }
  ret += 3 - eof;
  return ret;
}

c_fn int EVP_DecodeBlock(unsigned char * t, const unsigned char * f, int n) {
  if (n < 0 || (n > 0 && (f == ((void *)0) || t == ((void *)0))))
    return -1;
  if (((OPENSSL_ia32cap_P[2] & (1U << 5)) != 0) && n >= 64) {
    const unsigned char * fx = f;
    int nx = evp_decodeblock_trim(&fx, n, data_ascii2bin);
    if (nx % 4 != 0)
      return -1;
    if (nx >= 64) {
      EVP_ENCODE_CTX tmpctx;
      int consumed = 0;
      int result;
      int rem;
      memset(&tmpctx, 0, (sizeof((tmpctx))));
      result = decode_base64_avx2(&tmpctx, t, fx, nx, 0, &consumed);
      if (consumed == nx)
        return result;
      if (conv_ascii2bin(fx[consumed], data_ascii2bin) == 224)
        return -1;
      rem = evp_decodeblock_int(((void *)0), t + result, fx + consumed, nx - consumed, 0);
      return rem >= 0 ? result + rem : -1;
    }
  }
  return evp_decodeblock_int(((void *)0), t, f, n, 0);
}

c_fn int EVP_DecodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl) {
  int i;
  *outl = 0;
  if (ctx->num != 0) {
    i = evp_decodeblock_int(ctx, out, ctx->enc_data, ctx->num, -1);
    if (i < 0)
      return -1;
    ctx->num = 0;
    *outl = i;
    return 1;
  } else
    return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Encode
