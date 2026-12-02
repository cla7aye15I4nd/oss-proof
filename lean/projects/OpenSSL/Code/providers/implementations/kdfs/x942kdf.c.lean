import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.X942kdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/x942kdf.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_global extern const char *const OSSL_KDF_PARAM_cek_alg;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_ukm;

c_global extern const char *const OSSL_KDF_PARAM_x942_acvpinfo;

c_global extern const char *const OSSL_KDF_PARAM_x942_partyuinfo;

c_global extern const char *const OSSL_KDF_PARAM_x942_partyvinfo;

c_global extern const char *const OSSL_KDF_PARAM_x942_supp_privinfo;

c_global extern const char *const OSSL_KDF_PARAM_x942_supp_pubinfo;

c_global extern const char *const OSSL_KDF_PARAM_x942_use_keybits;

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_null_der_int(WPACKET * pkt) {
  pkt->staticbuf = ((void *)0);
  pkt->buf = ((void *)0);
  pkt->maxsize = (18446744073709551615UL);
  pkt->endfirst = 1;
  return wpacket_intern_init_len(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_der_int(WPACKET * pkt, unsigned char * buf, size_t len) {
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = len;
  pkt->endfirst = 1;
  return wpacket_intern_init_len(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_null_der(WPACKET * pkt) {
  return WPACKET_init_null_der_int(pkt);
}

c_fn static inline int WPACKET_init_der(WPACKET * pkt, unsigned char * buf, size_t len) {
  return WPACKET_init_der_int(pkt, buf, len);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_proto int ossl_DER_w_precompiled(WPACKET * pkt, int tag, const unsigned char * precompiled, size_t precompiled_n);

c_proto int ossl_DER_w_octet_string(WPACKET * pkt, int tag, const unsigned char * data, size_t data_n);

c_proto int ossl_DER_w_octet_string_uint32(WPACKET * pkt, int tag, uint32_t value);

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_global extern const unsigned char ossl_der_oid_id_alg_CMS3DESwrap[13];

c_global extern const unsigned char ossl_der_oid_id_aes128_wrap[11];

c_global extern const unsigned char ossl_der_oid_id_aes192_wrap[11];

c_global extern const unsigned char ossl_der_oid_id_aes256_wrap[11];

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sshkdf_set_ctx_params_list[13] = {
  { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("ukm")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("acvp-info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("partyu-info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("partyv-info")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("supp-pubinfo")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("supp-privinfo")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("use-keybits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("cekalg")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct sshkdf_set_ctx_params_st {
  OSSL_PARAM * acvp;
  OSSL_PARAM * cekalg;
  OSSL_PARAM * digest;
  OSSL_PARAM * kbits;
  OSSL_PARAM * priv;
  OSSL_PARAM * propq;
  OSSL_PARAM * pub;
  OSSL_PARAM * secret;
  OSSL_PARAM * uinfo;
  OSSL_PARAM * vinfo;
};

c_pp "__attribute__((unused))"
c_fn static int sshkdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct sshkdf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cek_alg ? 3851 : s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_secret ? 3872 : s == OSSL_KDF_PARAM_ukm ? 3710 : s == OSSL_KDF_PARAM_x942_acvpinfo ? 3428 : s == OSSL_KDF_PARAM_x942_partyuinfo ? 2912 : s == OSSL_KDF_PARAM_x942_partyvinfo ? 2924 : s == OSSL_KDF_PARAM_x942_supp_privinfo ? 2243 : s == OSSL_KDF_PARAM_x942_supp_pubinfo ? 2663 : s == OSSL_KDF_PARAM_x942_use_keybits ? 2936 : -1) {
        default:
          break;
        case 3851:
          goto ossl_kdf_param_cek_alg;
        case 1366:
          goto ossl_kdf_param_digest;
        case 1142:
          goto ossl_kdf_param_key;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3872:
          goto ossl_kdf_param_secret;
        case 3710:
          goto ossl_kdf_param_ukm;
        case 3428:
          goto ossl_kdf_param_x942_acvpinfo;
        case 2912:
          goto ossl_kdf_param_x942_partyuinfo;
        case 2924:
          goto ossl_kdf_param_x942_partyvinfo;
        case 2243:
          goto ossl_kdf_param_x942_supp_privinfo;
        case 2663:
          goto ossl_kdf_param_x942_supp_pubinfo;
        case 2936:
          goto ossl_kdf_param_x942_use_keybits;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("cvp-info", s + 1) == 0), 1)) {
          ossl_kdf_param_x942_acvpinfo:
          if (__builtin_expect(!!(r->acvp != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 125, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->acvp = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ekalg", s + 1) == 0), 1)) {
          ossl_kdf_param_cek_alg:
          if (__builtin_expect(!!(r->cekalg != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cekalg = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 149, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'y':
            switch (s[3]) {
            default:
              break;
            case '-':
              break;
            case '\x00':
              ossl_kdf_param_key:
              if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 186, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->secret = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'r':
            switch (s[3]) {
            default:
              break;
            case 't':
              switch (s[4]) {
              default:
                break;
              case 'y':
                switch (s[5]) {
                default:
                  break;
                case 'u':
                  if (__builtin_expect(!!(strcmp("-info", s + 6) == 0), 1)) {
                    ossl_kdf_param_x942_partyuinfo:
                    if (__builtin_expect(!!(r->uinfo != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 220, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->uinfo = (OSSL_PARAM *)p;
                  }
                break;
                case 'v':
                  if (__builtin_expect(!!(strcmp("-info", s + 6) == 0), 1)) {
                    ossl_kdf_param_x942_partyvinfo:
                    if (__builtin_expect(!!(r->vinfo != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 232, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->vinfo = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 248, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("cret", s + 2) == 0), 1)) {
            ossl_kdf_param_secret:
            if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 265, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->secret = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          switch (s[2]) {
          default:
            break;
          case 'p':
            switch (s[3]) {
            default:
              break;
            case 'p':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'p':
                  switch (s[6]) {
                  default:
                    break;
                  case 'r':
                    if (__builtin_expect(!!(strcmp("ivinfo", s + 7) == 0), 1)) {
                      ossl_kdf_param_x942_supp_privinfo:
                      if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 297, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->priv = (OSSL_PARAM *)p;
                    }
                  break;
                  case 'u':
                    if (__builtin_expect(!!(strcmp("binfo", s + 7) == 0), 1)) {
                      ossl_kdf_param_x942_supp_pubinfo:
                      if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 309, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->pub = (OSSL_PARAM *)p;
                    }
                  }
                }
              }
            }
          }
        }
      break;
      case 'u':
        switch (s[1]) {
        default:
          break;
        case 'k':
          if (__builtin_expect(!!(strcmp("m", s + 2) == 0), 1)) {
            ossl_kdf_param_ukm:
            if (__builtin_expect(!!(r->uinfo != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 331, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->uinfo = (OSSL_PARAM *)p;
          }
        break;
        case 's':
          if (__builtin_expect(!!(strcmp("e-keybits", s + 2) == 0), 1)) {
            ossl_kdf_param_x942_use_keybits:
            if (__builtin_expect(!!(r->kbits != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 343, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->kbits = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sshkdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sshkdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int sshkdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct sshkdf_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_kdf_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_kdf_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x942kdf.inc", 423, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * x942kdf_new(void * arg0);

c_proto static void * x942kdf_dup(void * arg0);

c_proto static void x942kdf_free(void * arg0);

c_proto static void x942kdf_reset(void * arg0);

c_proto static int x942kdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * x942kdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int x942kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * x942kdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int x942kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_typedef struct {
  void * provctx;
  PROV_DIGEST digest;
  unsigned char * secret;
  size_t secret_len;
  unsigned char * acvpinfo;
  size_t acvpinfo_len;
  unsigned char * partyuinfo;
  unsigned char * partyvinfo;
  unsigned char * supp_pubinfo;
  unsigned char * supp_privinfo;
  size_t partyuinfo_len;
  size_t partyvinfo_len;
  size_t supp_pubinfo_len;
  size_t supp_privinfo_len;
  size_t dkm_len;
  const unsigned char * cek_oid;
  size_t cek_oid_len;
  int use_keybits;
} KDF_X942;

c_struct c2lean_anon_1 {
  const char * name;
  const unsigned char * oid;
  size_t oid_len;
  size_t keklen;
};

c_global static const struct c2lean_anon_1 kek_algs[4] = { { "AES-128-WRAP", ossl_der_oid_id_aes128_wrap, 11, 16 }, { "AES-192-WRAP", ossl_der_oid_id_aes192_wrap, 11, 24 }, { "AES-256-WRAP", ossl_der_oid_id_aes256_wrap, 11, 32 }, { "DES3-WRAP", ossl_der_oid_id_alg_CMS3DESwrap, 13, 24 } };

c_fn static int find_alg_id(OSSL_LIB_CTX * libctx, const char * algname, const char * propq, size_t * id) {
  int ret = 1;
  size_t i;
  EVP_CIPHER * cipher;
  cipher = EVP_CIPHER_fetch(libctx, algname, propq);
  if (cipher != ((void *)0)) {
    for (i = 0; i < ((sizeof((kek_algs))) / (sizeof(((kek_algs)[0])))); i++) {
      if (EVP_CIPHER_is_a(cipher, kek_algs[i].name)) {
        *id = i;
        goto end;
      }
    }
  }
  ret = 0;
  (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 100, __func__), ERR_set_error)((57), (145), ((void *)0));
  end:
  EVP_CIPHER_free(cipher);
  return ret;
}

c_fn static int DER_w_keyinfo(WPACKET * pkt, const unsigned char * der_oid, size_t der_oidlen, unsigned char * * pcounter) {
  return ossl_DER_w_begin_sequence(pkt, -1) && ossl_DER_w_octet_string_uint32(pkt, -1, 1) && (pcounter == ((void *)0) || (*pcounter = WPACKET_get_curr(pkt)) != ((void *)0)) && ossl_DER_w_precompiled(pkt, -1, der_oid, der_oidlen) && ossl_DER_w_end_sequence(pkt, -1);
}

c_fn static int der_encode_sharedinfo(WPACKET * pkt, unsigned char * buf, size_t buflen, const unsigned char * der_oid, size_t der_oidlen, const unsigned char * acvp, size_t acvplen, const unsigned char * partyu, size_t partyulen, const unsigned char * partyv, size_t partyvlen, const unsigned char * supp_pub, size_t supp_publen, const unsigned char * supp_priv, size_t supp_privlen, uint32_t keylen_bits, unsigned char * * pcounter) {
  return (buf != ((void *)0) ? WPACKET_init_der(pkt, buf, buflen) : WPACKET_init_null_der(pkt)) && ossl_DER_w_begin_sequence(pkt, -1) && (supp_priv == ((void *)0) || ossl_DER_w_octet_string(pkt, 3, supp_priv, supp_privlen)) && (supp_pub == ((void *)0) || ossl_DER_w_octet_string(pkt, 2, supp_pub, supp_publen)) && (keylen_bits == 0 || ossl_DER_w_octet_string_uint32(pkt, 2, keylen_bits)) && (partyv == ((void *)0) || ossl_DER_w_octet_string(pkt, 1, partyv, partyvlen)) && (partyu == ((void *)0) || ossl_DER_w_octet_string(pkt, 0, partyu, partyulen)) && (acvp == ((void *)0) || ossl_DER_w_precompiled(pkt, -1, acvp, acvplen)) && DER_w_keyinfo(pkt, der_oid, der_oidlen, pcounter) && ossl_DER_w_end_sequence(pkt, -1) && WPACKET_finish(pkt);
}

c_fn static int x942_encode_otherinfo(size_t keylen, const unsigned char * cek_oid, size_t cek_oid_len, const unsigned char * acvp, size_t acvp_len, const unsigned char * partyu, size_t partyu_len, const unsigned char * partyv, size_t partyv_len, const unsigned char * supp_pub, size_t supp_pub_len, const unsigned char * supp_priv, size_t supp_priv_len, unsigned char * * der, size_t * der_len, unsigned char * * out_ctr) {
  int ret = 0;
  unsigned char * pcounter = ((void *)0);
  unsigned char * der_buf = ((void *)0);
  size_t der_buflen = 0;
  WPACKET pkt;
  uint32_t keylen_bits;
  if (keylen > 16777215)
    return 0;
  keylen_bits = (uint32_t)(8 * keylen);
  if (!der_encode_sharedinfo(&pkt, ((void *)0), 0, cek_oid, cek_oid_len, acvp, acvp_len, partyu, partyu_len, partyv, partyv_len, supp_pub, supp_pub_len, supp_priv, supp_priv_len, keylen_bits, ((void *)0)) || !WPACKET_get_total_written(&pkt, &der_buflen))
    goto err;
  WPACKET_cleanup(&pkt);
  der_buf = CRYPTO_zalloc(der_buflen, "providers/implementations/kdfs/x942kdf.c", 234);
  if (der_buf == ((void *)0))
    goto err;
  if (!der_encode_sharedinfo(&pkt, der_buf, der_buflen, cek_oid, cek_oid_len, acvp, acvp_len, partyu, partyu_len, partyv, partyv_len, supp_pub, supp_pub_len, supp_priv, supp_priv_len, keylen_bits, &pcounter))
    goto err;
  if (WPACKET_get_curr(&pkt) != der_buf)
    goto err;
  if (pcounter == ((void *)0) || pcounter[0] != 4 || pcounter[1] != 4)
    goto err;
  *out_ctr = (pcounter + 2);
  *der = der_buf;
  der_buf = ((void *)0);
  *der_len = der_buflen;
  ret = 1;
  err:
  CRYPTO_free(der_buf, "providers/implementations/kdfs/x942kdf.c", 267);
  WPACKET_cleanup(&pkt);
  return ret;
}

c_fn static int x942kdf_hash_kdm(const EVP_MD * kdf_md, const unsigned char * z, size_t z_len, const unsigned char * other, size_t other_len, unsigned char * ctr, unsigned char * derived_key, size_t derived_key_len) {
  int ret = 0;
  int hlen;
  size_t counter;
  size_t out_len;
  size_t len = derived_key_len;
  unsigned char mac[64];
  unsigned char * out = derived_key;
  EVP_MD_CTX * ctx = ((void *)0);
  EVP_MD_CTX * ctx_init = ((void *)0);
  if (z_len > (1 << 30) || other_len > (1 << 30) || derived_key_len > (1 << 30) || derived_key_len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 288, __func__), ERR_set_error)((57), (142), ((void *)0));
    return 0;
  }
  hlen = EVP_MD_get_size(kdf_md);
  if (hlen <= 0)
    return 0;
  out_len = (size_t)hlen;
  ctx = EVP_MD_CTX_new();
  ctx_init = EVP_MD_CTX_new();
  if (ctx == ((void *)0) || ctx_init == ((void *)0))
    goto end;
  if (!EVP_DigestInit(ctx_init, kdf_md))
    goto end;
  for (counter = 1; ; counter++) {
    ctr[0] = (unsigned char)((counter >> 24) & 255);
    ctr[1] = (unsigned char)((counter >> 16) & 255);
    ctr[2] = (unsigned char)((counter >> 8) & 255);
    ctr[3] = (unsigned char)(counter & 255);
    if (!EVP_MD_CTX_copy_ex(ctx, ctx_init) || !EVP_DigestUpdate(ctx, z, z_len) || !EVP_DigestUpdate(ctx, other, other_len))
      goto end;
    if (len >= out_len) {
      if (!EVP_DigestFinal_ex(ctx, out, ((void *)0)))
        goto end;
      out += out_len;
      len -= out_len;
      if (len == 0)
        break;
    } else {
      if (!EVP_DigestFinal_ex(ctx, mac, ((void *)0)))
        goto end;
      memcpy(out, mac, len);
      break;
    }
  }
  ret = 1;
  end:
  EVP_MD_CTX_free(ctx);
  EVP_MD_CTX_free(ctx_init);
  OPENSSL_cleanse(mac, (sizeof((mac))));
  return ret;
}

c_fn static void * x942kdf_new(void * provctx) {
  KDF_X942 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/x942kdf.c", 351);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  ctx->use_keybits = 1;
  return ctx;
}

c_fn static void x942kdf_reset(void * vctx) {
  KDF_X942 * ctx = (KDF_X942 *)vctx;
  void * provctx = ctx->provctx;
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_clear_free(ctx->secret, ctx->secret_len, "providers/implementations/kdfs/x942kdf.c", 367);
  CRYPTO_clear_free(ctx->acvpinfo, ctx->acvpinfo_len, "providers/implementations/kdfs/x942kdf.c", 368);
  CRYPTO_clear_free(ctx->partyuinfo, ctx->partyuinfo_len, "providers/implementations/kdfs/x942kdf.c", 369);
  CRYPTO_clear_free(ctx->partyvinfo, ctx->partyvinfo_len, "providers/implementations/kdfs/x942kdf.c", 370);
  CRYPTO_clear_free(ctx->supp_pubinfo, ctx->supp_pubinfo_len, "providers/implementations/kdfs/x942kdf.c", 371);
  CRYPTO_clear_free(ctx->supp_privinfo, ctx->supp_privinfo_len, "providers/implementations/kdfs/x942kdf.c", 372);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
  ctx->use_keybits = 1;
}

c_fn static void x942kdf_free(void * vctx) {
  KDF_X942 * ctx = (KDF_X942 *)vctx;
  if (ctx != ((void *)0)) {
    x942kdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/x942kdf.c", 384);
  }
}

c_fn static void * x942kdf_dup(void * vctx) {
  const KDF_X942 * src = (const KDF_X942 *)vctx;
  KDF_X942 * dest;
  dest = x942kdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->secret, src->secret_len, &dest->secret, &dest->secret_len) || !ossl_prov_memdup(src->acvpinfo, src->acvpinfo_len, &dest->acvpinfo, &dest->acvpinfo_len) || !ossl_prov_memdup(src->partyuinfo, src->partyuinfo_len, &dest->partyuinfo, &dest->partyuinfo_len) || !ossl_prov_memdup(src->partyvinfo, src->partyvinfo_len, &dest->partyvinfo, &dest->partyvinfo_len) || !ossl_prov_memdup(src->supp_pubinfo, src->supp_pubinfo_len, &dest->supp_pubinfo, &dest->supp_pubinfo_len) || !ossl_prov_memdup(src->supp_privinfo, src->supp_privinfo_len, &dest->supp_privinfo, &dest->supp_privinfo_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->cek_oid = src->cek_oid;
    dest->cek_oid_len = src->cek_oid_len;
    dest->dkm_len = src->dkm_len;
    dest->use_keybits = src->use_keybits;
  }
  return dest;
  err:
  x942kdf_free(dest);
  return ((void *)0);
}

c_fn static int x942kdf_set_buffer(unsigned char * * out, size_t * out_len, const OSSL_PARAM * p) {
  if (p->data_size == 0 || p->data == ((void *)0))
    return 1;
  CRYPTO_free(*out, "providers/implementations/kdfs/x942kdf.c", 430);
  *out = ((void *)0);
  return OSSL_PARAM_get_octet_string(p, (void * *)out, 0, out_len);
}

c_fn static size_t x942kdf_size(KDF_X942 * ctx) {
  int len;
  const EVP_MD * md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 441, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  len = EVP_MD_get_size(md);
  return (len <= 0) ? 0 : (size_t)len;
}

c_fn static int x942kdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_X942 * ctx = (KDF_X942 *)vctx;
  const EVP_MD * md;
  int ret = 0;
  unsigned char * ctr;
  unsigned char * der = ((void *)0);
  size_t der_len = 0;
  if (!ossl_prov_is_running() || !x942kdf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->use_keybits && ctx->supp_pubinfo != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 484, __func__), ERR_set_error)((57), (198), ((void *)0));
    return 0;
  }
  if (ctx->acvpinfo != ((void *)0) && (ctx->partyuinfo != ((void *)0) || ctx->partyvinfo != ((void *)0) || ctx->supp_pubinfo != ((void *)0) || ctx->supp_privinfo != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 496, __func__), ERR_set_error)((57), (115), ((void *)0));
    return 0;
  }
  if (ctx->secret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 500, __func__), ERR_set_error)((57), (132), ((void *)0));
    return 0;
  }
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 505, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->cek_oid == ((void *)0) || ctx->cek_oid_len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 509, __func__), ERR_set_error)((57), (144), ((void *)0));
    return 0;
  }
  if (ctx->partyuinfo != ((void *)0) && ctx->partyuinfo_len >= (1 << 30)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 517, __func__), ERR_set_error)((57), (200), ((void *)0));
    return 0;
  }
  if (!x942_encode_otherinfo(ctx->use_keybits ? ctx->dkm_len : 0, ctx->cek_oid, ctx->cek_oid_len, ctx->acvpinfo, ctx->acvpinfo_len, ctx->partyuinfo, ctx->partyuinfo_len, ctx->partyvinfo, ctx->partyvinfo_len, ctx->supp_pubinfo, ctx->supp_pubinfo_len, ctx->supp_privinfo, ctx->supp_privinfo_len, &der, &der_len, &ctr)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 529, __func__), ERR_set_error)((57), (141), ((void *)0));
    return 0;
  }
  ret = x942kdf_hash_kdm(md, ctx->secret, ctx->secret_len, der, der_len, ctr, key, keylen);
  CRYPTO_free(der, "providers/implementations/kdfs/x942kdf.c", 534);
  return ret;
}

c_fn static int x942kdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct sshkdf_set_ctx_params_st p;
  KDF_X942 * ctx = vctx;
  OSSL_LIB_CTX * provctx;
  const char * cekalg;
  const char * propq = ((void *)0);
  const EVP_MD * md;
  size_t id;
  if (ctx == ((void *)0) || !sshkdf_set_ctx_params_decoder(params, &p))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!1)
    return 0;
  if (p.digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, provctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/x942kdf.c", 560, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p.secret != ((void *)0)) {
    if (!x942kdf_set_buffer(&ctx->secret, &ctx->secret_len, p.secret))
      return 0;
  }
  if (p.acvp != ((void *)0) && !x942kdf_set_buffer(&ctx->acvpinfo, &ctx->acvpinfo_len, p.acvp))
    return 0;
  if (p.uinfo != ((void *)0) && !x942kdf_set_buffer(&ctx->partyuinfo, &ctx->partyuinfo_len, p.uinfo))
    return 0;
  if (p.vinfo != ((void *)0) && !x942kdf_set_buffer(&ctx->partyvinfo, &ctx->partyvinfo_len, p.vinfo))
    return 0;
  if (p.kbits != ((void *)0) && !OSSL_PARAM_get_int(p.kbits, &ctx->use_keybits))
    return 0;
  if (p.pub != ((void *)0)) {
    if (!x942kdf_set_buffer(&ctx->supp_pubinfo, &ctx->supp_pubinfo_len, p.pub))
      return 0;
    ctx->use_keybits = 0;
  }
  if (p.priv != ((void *)0) && !x942kdf_set_buffer(&ctx->supp_privinfo, &ctx->supp_privinfo_len, p.priv))
    return 0;
  if (p.cekalg != ((void *)0)) {
    if (!OSSL_PARAM_get_utf8_string_ptr(p.cekalg, &cekalg))
      return 0;
    if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p.propq, &propq))
      return 0;
    if (find_alg_id(provctx, cekalg, propq, &id) == 0)
      return 0;
    ctx->cek_oid = kek_algs[id].oid;
    ctx->cek_oid_len = kek_algs[id].oid_len;
    ctx->dkm_len = kek_algs[id].keklen;
  }
  return 1;
}

c_fn static const OSSL_PARAM * x942kdf_settable_ctx_params(void * ctx, void * provctx) {
  return sshkdf_set_ctx_params_list;
}

c_fn static int x942kdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_X942 * ctx = (KDF_X942 *)vctx;
  struct sshkdf_get_ctx_params_st p;
  if (ctx == ((void *)0) || !sshkdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, x942kdf_size(ctx)))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * x942kdf_gettable_ctx_params(void * ctx, void * provctx) {
  return sshkdf_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_x942_kdf_functions[10] = {
  { 1, (void (*)(void))x942kdf_new }, { 2, (void (*)(void))x942kdf_dup }, { 3, (void (*)(void))x942kdf_free }, { 4, (void (*)(void))x942kdf_reset }, { 5, (void (*)(void))x942kdf_derive }, { 8, (void (*)(void))x942kdf_settable_ctx_params }, { 11, (void (*)(void))x942kdf_set_ctx_params }, { 7, (void (*)(void))x942kdf_gettable_ctx_params },
  { 10, (void (*)(void))x942kdf_get_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.X942kdf
