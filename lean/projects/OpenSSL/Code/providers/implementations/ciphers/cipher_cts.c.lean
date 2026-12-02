import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherCts

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_cts.c"


c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_typedef unsigned long size_t;

c_global extern const char *const OSSL_CIPHER_PARAM_cts_mode;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_struct ossl_cipher_get_ctx_param_list_st {
  OSSL_PARAM * keylen;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * pad;
  OSSL_PARAM * num;
  OSSL_PARAM * iv;
  OSSL_PARAM * updiv;
  OSSL_PARAM * tlsmac;
};

c_proto int ossl_cipher_common_get_ctx_params(PROV_CIPHER_CTX * ctx, const struct ossl_cipher_get_ctx_param_list_st * p);

c_proto const char * ossl_cipher_cbc_cts_mode_id2name(unsigned int id);

c_proto int ossl_cipher_cbc_cts_mode_name2id(const char * name);

c_struct cipher_cts_get_ctx_param_list_st {
  struct ossl_cipher_get_ctx_param_list_st common;
  OSSL_PARAM * mode;
};

c_struct cipher_cts_set_ctx_param_list_st {
  OSSL_PARAM * mode;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cipher_cts_get_ctx_params_list[6] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cts_mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cipher_cts_get_ctx_params_decoder(const OSSL_PARAM * p, struct cipher_cts_get_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_cts_mode ? 3555 : s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 3555:
          goto ossl_cipher_param_cts_mode;
        case 3146:
          goto ossl_cipher_param_iv;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 3138:
          goto ossl_cipher_param_updated_iv;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ts_mode", s + 1) == 0), 1)) {
          ossl_cipher_param_cts_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 89, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'i':
        switch (s[1]) {
        default:
          break;
        case 'v':
          switch (s[2]) {
          default:
            break;
          case 'l':
            if (__builtin_expect(!!(strcmp("en", s + 3) == 0), 1)) {
              ossl_cipher_param_ivlen:
              if (__builtin_expect(!!(r->common.ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 119, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->common.ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->common.iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 130, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->common.iv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->common.keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 143, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->common.updiv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 155, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.updiv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cipher_cts_set_ctx_params_list[2] = { { (("cts_mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cipher_cts_set_ctx_params_decoder(const OSSL_PARAM * p, struct cipher_cts_set_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_cts_mode ? 3555 : -1) {
        default:
          break;
        case 3555:
          goto ossl_cipher_param_cts_mode;
        }
      if (__builtin_expect(!!(strcmp("cts_mode", s + 0) == 0), 1)) {
        ossl_cipher_param_cts_mode:
        if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_cts.inc", 203, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->mode = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_typedef union {
  size_t align;
  unsigned char c[16];
} aligned_16bytes;

c_struct cts_mode_name2id_st {
  unsigned int id;
  const char * name;
};

c_typedef struct cts_mode_name2id_st CTS_MODE_NAME2ID;

c_global static CTS_MODE_NAME2ID cts_modes[3] = { { 0, "CS1" }, { 1, "CS2" }, { 2, "CS3" } };

c_fn const char * ossl_cipher_cbc_cts_mode_id2name(unsigned int id) {
  size_t i;
  for (i = 0; i < ((sizeof((cts_modes))) / (sizeof(((cts_modes)[0])))); ++i) {
    if (cts_modes[i].id == id)
      return cts_modes[i].name;
  }
  return ((void *)0);
}

c_fn int ossl_cipher_cbc_cts_mode_name2id(const char * name) {
  size_t i;
  for (i = 0; i < ((sizeof((cts_modes))) / (sizeof(((cts_modes)[0])))); ++i) {
    if (OPENSSL_strcasecmp(name, cts_modes[i].name) == 0)
      return (int)cts_modes[i].id;
  }
  return -1;
}

c_fn int ossl_cipher_cbc_cts_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct cipher_cts_get_ctx_param_list_st p;
  if (ctx == ((void *)0) || !cipher_cts_get_ctx_params_decoder(params, &p))
    return 0;
  if (!ossl_cipher_common_get_ctx_params(ctx, &p.common))
    return 0;
  if (p.mode != ((void *)0)) {
    const char * name = ossl_cipher_cbc_cts_mode_id2name(ctx->cts_mode);
    if (name == ((void *)0) || !OSSL_PARAM_set_utf8_string(p.mode, name)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_cts.c", 129, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_cipher_cbc_cts_gettable_ctx_params(void * cctx, void * provctx) {
  return cipher_cts_get_ctx_params_list;
}

c_fn int ossl_cipher_cbc_cts_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct cipher_cts_set_ctx_param_list_st p;
  if (ctx == ((void *)0) || !cipher_cts_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.mode != ((void *)0)) {
    int id;
    if (p.mode->data_type != 4 || p.mode->data == ((void *)0) || (id = ossl_cipher_cbc_cts_mode_name2id(p.mode->data)) < 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_cts.c", 156, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
    ctx->cts_mode = (unsigned int)id;
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_cipher_cbc_cts_settable_ctx_params(void * cctx, void * provctx) {
  return cipher_cts_set_ctx_params_list;
}

c_fn static size_t cts128_cs1_encrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  aligned_16bytes tmp_in;
  size_t residue;
  residue = len % 16;
  len -= residue;
  if (!ctx->hw->cipher(ctx, out, in, len))
    return 0;
  if (residue == 0)
    return len;
  in += len;
  out += len;
  memset(tmp_in.c, 0, (sizeof((tmp_in))));
  memcpy(tmp_in.c, in, residue);
  if (!ctx->hw->cipher(ctx, out - 16 + residue, tmp_in.c, 16))
    return 0;
  return len + residue;
}

c_fn static void do_xor(const unsigned char * in1, const unsigned char * in2, size_t len, unsigned char * out) {
  size_t i;
  for (i = 0; i < len; ++i)
    out[i] = in1[i] ^ in2[i];
}

c_fn static size_t cts128_cs1_decrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  aligned_16bytes mid_iv;
  aligned_16bytes ct_mid;
  aligned_16bytes cn;
  aligned_16bytes pt_last;
  size_t residue;
  residue = len % 16;
  if (residue == 0) {
    if (!ctx->hw->cipher(ctx, out, in, len))
      return 0;
    return len;
  }
  len -= 16 + residue;
  if (len > 0) {
    if (!ctx->hw->cipher(ctx, out, in, len))
      return 0;
    in += len;
    out += len;
  }
  memcpy(mid_iv.c, ctx->iv, 16);
  memcpy(cn.c, in + residue, 16);
  memset(ctx->iv, 0, 16);
  if (!ctx->hw->cipher(ctx, pt_last.c, in + residue, 16))
    return 0;
  memcpy(ct_mid.c, in, residue);
  memcpy(ct_mid.c + residue, pt_last.c + residue, 16 - residue);
  do_xor(ct_mid.c, pt_last.c, residue, out + 16);
  memcpy(ctx->iv, mid_iv.c, 16);
  if (!ctx->hw->cipher(ctx, out, ct_mid.c, 16))
    return 0;
  memcpy(ctx->iv, cn.c, 16);
  return len + 16 + residue;
}

c_fn static size_t cts128_cs3_encrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  aligned_16bytes tmp_in;
  size_t residue;
  if (len < 16)
    return 0;
  if (len == 16)
    return ctx->hw->cipher(ctx, out, in, len) ? len : 0;
  residue = len % 16;
  if (residue == 0)
    residue = 16;
  len -= residue;
  if (!ctx->hw->cipher(ctx, out, in, len))
    return 0;
  in += len;
  out += len;
  memset(tmp_in.c, 0, (sizeof((tmp_in))));
  memcpy(tmp_in.c, in, residue);
  memcpy(out, out - 16, residue);
  if (!ctx->hw->cipher(ctx, out - 16, tmp_in.c, 16))
    return 0;
  return len + residue;
}

c_fn static size_t cts128_cs3_decrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  aligned_16bytes mid_iv;
  aligned_16bytes ct_mid;
  aligned_16bytes cn;
  aligned_16bytes pt_last;
  size_t residue;
  if (len < 16)
    return 0;
  if (len == 16)
    return ctx->hw->cipher(ctx, out, in, len) ? len : 0;
  residue = len % 16;
  if (residue == 0)
    residue = 16;
  len -= 16 + residue;
  if (len > 0) {
    if (!ctx->hw->cipher(ctx, out, in, len))
      return 0;
    in += len;
    out += len;
  }
  memcpy(mid_iv.c, ctx->iv, 16);
  memcpy(cn.c, in, 16);
  memset(ctx->iv, 0, 16);
  if (!ctx->hw->cipher(ctx, pt_last.c, in, 16))
    return 0;
  memcpy(ct_mid.c, in + 16, residue);
  if (residue != 16)
    memcpy(ct_mid.c + residue, pt_last.c + residue, 16 - residue);
  do_xor(ct_mid.c, pt_last.c, residue, out + 16);
  memcpy(ctx->iv, mid_iv.c, 16);
  if (!ctx->hw->cipher(ctx, out, ct_mid.c, 16))
    return 0;
  memcpy(ctx->iv, cn.c, 16);
  return len + 16 + residue;
}

c_fn static size_t cts128_cs2_encrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  if (len % 16 == 0) {
    if (!ctx->hw->cipher(ctx, out, in, len))
      return 0;
    return len;
  }
  return cts128_cs3_encrypt(ctx, in, out, len);
}

c_fn static size_t cts128_cs2_decrypt(PROV_CIPHER_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  if (len % 16 == 0) {
    if (!ctx->hw->cipher(ctx, out, in, len))
      return 0;
    return len;
  }
  return cts128_cs3_decrypt(ctx, in, out, len);
}

c_fn int ossl_cipher_cbc_cts_block_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  size_t sz = 0;
  if (inl < 16)
    return 0;
  if (outsize < inl)
    return 0;
  if (out == ((void *)0)) {
    *outl = inl;
    return 1;
  }
  if (ctx->updated == 1)
    return 0;
  if (ctx->enc) {
    if (ctx->cts_mode == 0)
      sz = cts128_cs1_encrypt(ctx, in, out, inl);
    else
      if (ctx->cts_mode == 1)
        sz = cts128_cs2_encrypt(ctx, in, out, inl);
      else
        if (ctx->cts_mode == 2)
          sz = cts128_cs3_encrypt(ctx, in, out, inl);
  } else {
    if (ctx->cts_mode == 0)
      sz = cts128_cs1_decrypt(ctx, in, out, inl);
    else
      if (ctx->cts_mode == 1)
        sz = cts128_cs2_decrypt(ctx, in, out, inl);
      else
        if (ctx->cts_mode == 2)
          sz = cts128_cs3_decrypt(ctx, in, out, inl);
  }
  if (sz == 0)
    return 0;
  ctx->updated = 1;
  *outl = sz;
  return 1;
}

c_fn int ossl_cipher_cbc_cts_block_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  *outl = 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherCts
