import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.MlKemCodecs

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/ml_kem_codecs.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __ssize_t ssize_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef ssize_t ossl_ssize_t;

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u16_be(unsigned char * out, uint16_t val) {
  uint16_t t = __bswap_16(val);
  memcpy(out, (unsigned char *)&t, 2);
  return out + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u32_be(unsigned char * out, uint32_t val) {
  uint32_t t = __bswap_32(val);
  memcpy(out, (unsigned char *)&t, 4);
  return out + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u16_be(uint16_t * val, const unsigned char * in) {
  uint16_t t;
  memcpy((unsigned char *)&t, in, 2);
  *val = __bswap_16(t);
  return in + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u32_be(uint32_t * val, const unsigned char * in) {
  uint32_t t;
  memcpy((unsigned char *)&t, in, 4);
  *val = __bswap_32(t);
  return in + 4;
}

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_input_formats;

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_output_formats;

c_proto int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_proto const ML_KEM_VINFO * ossl_ml_kem_get_vinfo(int evp_type);

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto ML_KEM_KEY * ossl_ml_kem_key_new(OSSL_LIB_CTX * libctx, const char * properties, int evp_type);

c_proto void ossl_ml_kem_key_free(ML_KEM_KEY * key);

c_proto int ossl_ml_kem_parse_public_key(const uint8_t * in, size_t len, ML_KEM_KEY * key);

c_proto ML_KEM_KEY * ossl_ml_kem_set_seed(const uint8_t * seed, size_t seedlen, ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_public_key(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_private_key(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_seed(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto const char * ossl_prov_ctx_get_param(PROV_CTX * ctx, const char * name, const char * defval);

c_proto ML_KEM_KEY * ossl_prov_ml_kem_new(PROV_CTX * provctx, const char * propq, int evp_type);

c_typedef struct {
  const uint8_t asn1_prefix[22];
} ML_COMMON_SPKI_FMT;

c_typedef struct {
  const char * p8_name;
  size_t p8_bytes;
  int p8_shift;
  uint32_t p8_magic;
  uint16_t seed_magic;
  size_t seed_offset;
  size_t seed_length;
  uint32_t priv_magic;
  size_t priv_offset;
  size_t priv_length;
  size_t pub_offset;
  size_t pub_length;
} ML_COMMON_PKCS8_FMT;

c_typedef struct {
  const ML_COMMON_SPKI_FMT * spkifmt;
  const ML_COMMON_PKCS8_FMT * p8fmt;
} ML_COMMON_CODEC;

c_typedef struct {
  const ML_COMMON_PKCS8_FMT * fmt;
  int pref;
} ML_COMMON_PKCS8_FMT_PREF;

c_proto ML_COMMON_PKCS8_FMT_PREF * ossl_ml_common_pkcs8_fmt_order(const char * algorithm_name, const ML_COMMON_PKCS8_FMT * p8fmt, const char * direction, const char * formats);

c_global static const ML_COMMON_SPKI_FMT ml_kem_512_spkifmt = { {
    48, 130, 3, 50, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 4,
    1, 3, 130, 3, 33, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_kem_512_p8fmt[6] = { {
    "seed-priv", 1706, 0, 813827750, 1088, 6, 64, 75630176,
    74, 1632, 0, 0
  }, {
    "priv-only", 1636, 0, 75630176, 0, 0, 0, 0,
    4, 1632, 0, 0
  }, {
    "oqskeypair", 2436, 0, 75630976, 0, 0, 0, 0,
    4, 1632, 1636, 800
  }, {
    "seed-only", 66, 2, 32832, 0, 2, 64, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 1632, 4, 0, 0, 0, 0, 0,
    0, 1632, 0, 0
  }, {
    "bare-seed", 64, 4, 0, 0, 0, 64, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_SPKI_FMT ml_kem_768_spkifmt = { {
    48, 130, 4, 178, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 4,
    2, 3, 130, 4, 161, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_kem_768_p8fmt[6] = { {
    "seed-priv", 2474, 0, 813828518, 1088, 6, 64, 75630944,
    74, 2400, 0, 0
  }, {
    "priv-only", 2404, 0, 75630944, 0, 0, 0, 0,
    4, 2400, 0, 0
  }, {
    "oqskeypair", 3588, 0, 75632128, 0, 0, 0, 0,
    4, 2400, 2404, 1184
  }, {
    "seed-only", 66, 2, 32832, 0, 2, 64, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 2400, 4, 0, 0, 0, 0, 0,
    0, 2400, 0, 0
  }, {
    "bare-seed", 64, 4, 0, 0, 0, 64, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_SPKI_FMT ml_kem_1024_spkifmt = { {
    48, 130, 6, 50, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 4,
    3, 3, 130, 6, 33, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_kem_1024_p8fmt[6] = { {
    "seed-priv", 3242, 0, 813829286, 1088, 6, 64, 75631712,
    74, 3168, 0, 0
  }, {
    "priv-only", 3172, 0, 75631712, 0, 0, 0, 0,
    4, 3168, 0, 0
  }, {
    "oqskeypair", 4740, 0, 75633280, 0, 0, 0, 0,
    4, 3168, 3172, 1568
  }, {
    "seed-only", 66, 2, 32832, 0, 2, 64, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 3168, 4, 0, 0, 0, 0, 0,
    0, 3168, 0, 0
  }, {
    "bare-seed", 64, 4, 0, 0, 0, 64, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_CODEC codecs[3] = { { &ml_kem_512_spkifmt, ml_kem_512_p8fmt }, { &ml_kem_768_spkifmt, ml_kem_768_p8fmt }, { &ml_kem_1024_spkifmt, ml_kem_1024_p8fmt } };

c_fn static const ML_COMMON_CODEC * ml_kem_get_codec(int evp_type) {
  switch (evp_type) {
  case 1454:
    return &codecs[0];
  case 1455:
    return &codecs[1];
  case 1456:
    return &codecs[2];
  }
  return ((void *)0);
}

c_fn ML_KEM_KEY * ossl_ml_kem_d2i_PUBKEY(const uint8_t * pubenc, int publen, int evp_type, PROV_CTX * provctx, const char * propq) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  const ML_KEM_VINFO * v;
  const ML_COMMON_CODEC * codec;
  const ML_COMMON_SPKI_FMT * vspki;
  ML_KEM_KEY * ret;
  if ((v = ossl_ml_kem_get_vinfo(evp_type)) == ((void *)0) || (codec = ml_kem_get_codec(evp_type)) == ((void *)0))
    return ((void *)0);
  vspki = codec->spkifmt;
  if (publen != 22 + (ossl_ssize_t)v->pubkey_bytes || memcmp(pubenc, vspki->asn1_prefix, 22) != 0)
    return ((void *)0);
  publen -= 22;
  pubenc += 22;
  if ((ret = ossl_ml_kem_key_new(libctx, propq, evp_type)) == ((void *)0))
    return ((void *)0);
  if (!ossl_ml_kem_parse_public_key(pubenc, (size_t)publen, ret)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 129, __func__), ERR_set_error)(57, 141, "error parsing %s public key from input SPKI", v->algorithm_name);
    ossl_ml_kem_key_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn ML_KEM_KEY * ossl_ml_kem_d2i_PKCS8(const uint8_t * prvenc, int prvlen, int evp_type, PROV_CTX * provctx, const char * propq) {
  const ML_KEM_VINFO * v;
  const ML_COMMON_CODEC * codec;
  ML_COMMON_PKCS8_FMT_PREF * fmt_slots = ((void *)0);
  ML_COMMON_PKCS8_FMT_PREF * slot;
  const ML_COMMON_PKCS8_FMT * p8fmt;
  ML_KEM_KEY * key = ((void *)0);
  ML_KEM_KEY * ret = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  const uint8_t * buf;
  const uint8_t * pos;
  const X509_ALGOR * alg = ((void *)0);
  const char * formats;
  int len;
  int ptype;
  uint32_t magic;
  uint16_t seed_magic;
  if ((v = ossl_ml_kem_get_vinfo(evp_type)) == ((void *)0) || (codec = ml_kem_get_codec(evp_type)) == ((void *)0))
    return 0;
  if ((p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &prvenc, prvlen)) == ((void *)0))
    return 0;
  if (!PKCS8_pkey_get0(((void *)0), &buf, &len, &alg, p8inf))
    goto end;
  if (OBJ_obj2nid(alg->algorithm) != evp_type)
    goto end;
  formats = ossl_prov_ctx_get_param(provctx, OSSL_PKEY_PARAM_ml_kem_input_formats, ((void *)0));
  fmt_slots = ossl_ml_common_pkcs8_fmt_order(v->algorithm_name, codec->p8fmt, "input", formats);
  if (fmt_slots == ((void *)0))
    goto end;
  X509_ALGOR_get0(((void *)0), &ptype, ((void *)0), alg);
  if (ptype != -1) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 183, __func__), ERR_set_error)(57, 249, "unexpected parameters with a PKCS#8 %s private key", v->algorithm_name);
    goto end;
  }
  if ((ossl_ssize_t)len < (ossl_ssize_t)(sizeof((magic))))
    goto end;
  pos = OPENSSL_load_u32_be(&magic, buf);
  for (slot = fmt_slots; (p8fmt = slot->fmt) != ((void *)0); ++slot) {
    if (len != (ossl_ssize_t)p8fmt->p8_bytes)
      continue;
    if (p8fmt->p8_shift == (sizeof((magic))) || (magic >> (p8fmt->p8_shift * 8)) == p8fmt->p8_magic) {
      pos -= p8fmt->p8_shift;
      break;
    }
  }
  if (p8fmt == ((void *)0) || (p8fmt->seed_length > 0 && p8fmt->seed_length != (32 * 2)) || (p8fmt->priv_length > 0 && p8fmt->priv_length != v->prvkey_bytes) || (p8fmt->pub_length > 0 && p8fmt->pub_length != v->pubkey_bytes)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 206, __func__), ERR_set_error)(57, 246, "no matching enabled %s private key input formats", v->algorithm_name);
    goto end;
  }
  if (p8fmt->seed_length > 0) {
    if (pos + (sizeof(uint16_t)) == buf + p8fmt->seed_offset) {
      pos = OPENSSL_load_u16_be(&seed_magic, pos);
      if (seed_magic != p8fmt->seed_magic)
        goto end;
    } else
      if (pos != buf + p8fmt->seed_offset) {
        goto end;
      }
    pos += (32 * 2);
  }
  if (p8fmt->priv_length > 0) {
    if (pos + (sizeof(uint32_t)) == buf + p8fmt->priv_offset) {
      pos = OPENSSL_load_u32_be(&magic, pos);
      if (magic != p8fmt->priv_magic)
        goto end;
    } else
      if (pos != buf + p8fmt->priv_offset) {
        goto end;
      }
    pos += v->prvkey_bytes;
  }
  if (p8fmt->pub_length > 0) {
    if (pos != buf + p8fmt->pub_offset)
      goto end;
    pos += v->pubkey_bytes;
  }
  if (pos != buf + len)
    goto end;
  if ((key = ossl_prov_ml_kem_new(provctx, propq, evp_type)) == ((void *)0))
    goto end;
  if (p8fmt->seed_length > 0) {
    if (!ossl_ml_kem_set_seed(buf + p8fmt->seed_offset, (32 * 2), key)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 252, __func__), ERR_set_error)(60, (259 | ((1 << 18L) | (2 << 18L))), "error storing %s private key seed", v->algorithm_name);
      goto end;
    }
  }
  if (p8fmt->priv_length > 0) {
    if ((key->encoded_dk = CRYPTO_secure_malloc(p8fmt->priv_length, "providers/implementations/encode_decode/ml_kem_codecs.c", 259)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 260, __func__), ERR_set_error)(57, 158, "error parsing %s private key", v->algorithm_name);
      goto end;
    }
    memcpy(key->encoded_dk, buf + p8fmt->priv_offset, p8fmt->priv_length);
  }
  ret = key;
  end:
  CRYPTO_free(fmt_slots, "providers/implementations/encode_decode/ml_kem_codecs.c", 271);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  if (ret == ((void *)0))
    ossl_ml_kem_key_free(key);
  return ret;
}

c_fn int ossl_ml_kem_i2d_pubkey(const ML_KEM_KEY * key, unsigned char * * out) {
  size_t publen;
  if (!((key)->t != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 284, __func__), ERR_set_error)(57, 220, "no %s public key data available", key->vinfo->algorithm_name);
    return 0;
  }
  publen = key->vinfo->pubkey_bytes;
  if ((*out = CRYPTO_malloc(publen, "providers/implementations/encode_decode/ml_kem_codecs.c", 291)) == ((void *)0))
    return 0;
  if (!ossl_ml_kem_encode_public_key(*out, publen, key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 294, __func__), ERR_set_error)(59, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s public key", key->vinfo->algorithm_name);
    CRYPTO_free(*out, "providers/implementations/encode_decode/ml_kem_codecs.c", 297);
    return 0;
  }
  return (int)publen;
}

c_fn int ossl_ml_kem_i2d_prvkey(const ML_KEM_KEY * key, uint8_t * * out, PROV_CTX * provctx, const char * formats) {
  const ML_KEM_VINFO * v = key->vinfo;
  const ML_COMMON_CODEC * codec;
  ML_COMMON_PKCS8_FMT_PREF * fmt_slots;
  ML_COMMON_PKCS8_FMT_PREF * slot;
  const ML_COMMON_PKCS8_FMT * p8fmt;
  uint8_t * buf = ((void *)0);
  uint8_t * pos;
  int len = (32 * 2);
  int have_seed = ((key)->d != ((void *)0));
  int ret = 0;
  if ((codec = ml_kem_get_codec(v->evp_type)) == ((void *)0))
    return 0;
  if (!((key)->s != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 322, __func__), ERR_set_error)(57, 221, "no %s private key data available", key->vinfo->algorithm_name);
    return 0;
  }
  if (formats == ((void *)0)) {
    if ((key->prov_flags & (1 << 3)) == 0)
      have_seed = 0;
    formats = ossl_prov_ctx_get_param(provctx, OSSL_PKEY_PARAM_ml_kem_output_formats, ((void *)0));
  }
  fmt_slots = ossl_ml_common_pkcs8_fmt_order(v->algorithm_name, codec->p8fmt, "output", formats);
  if (fmt_slots == ((void *)0))
    return 0;
  for (slot = fmt_slots; (p8fmt = slot->fmt) != ((void *)0); ++slot)
    if (have_seed || p8fmt->seed_length == 0)
      break;
  if (p8fmt == ((void *)0) || (p8fmt->seed_length > 0 && p8fmt->seed_length != (32 * 2)) || (p8fmt->priv_length > 0 && p8fmt->priv_length != v->prvkey_bytes) || (p8fmt->pub_length > 0 && p8fmt->pub_length != v->pubkey_bytes)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 349, __func__), ERR_set_error)(57, 246, "no matching enabled %s private key output formats", v->algorithm_name);
    goto end;
  }
  len = (int)p8fmt->p8_bytes;
  if (out == ((void *)0)) {
    ret = len;
    goto end;
  }
  if ((pos = buf = CRYPTO_malloc((size_t)len, "providers/implementations/encode_decode/ml_kem_codecs.c", 361)) == ((void *)0))
    goto end;
  switch (p8fmt->p8_shift) {
  case 0:
    pos = OPENSSL_store_u32_be(pos, p8fmt->p8_magic);
  break;
  case 2:
    pos = OPENSSL_store_u16_be(pos, (uint16_t)p8fmt->p8_magic);
  break;
  case 4:
    break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 374, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", v->algorithm_name);
  goto end;
  }
  if (p8fmt->seed_length != 0) {
    if (pos + (sizeof(uint16_t)) == buf + p8fmt->seed_offset)
      pos = OPENSSL_store_u16_be(pos, p8fmt->seed_magic);
    if (pos != buf + p8fmt->seed_offset || !ossl_ml_kem_encode_seed(pos, (32 * 2), key)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 389, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", v->algorithm_name);
      goto end;
    }
    pos += (32 * 2);
  }
  if (p8fmt->priv_length != 0) {
    if (pos + (sizeof(uint32_t)) == buf + p8fmt->priv_offset)
      pos = OPENSSL_store_u32_be(pos, p8fmt->priv_magic);
    if (pos != buf + p8fmt->priv_offset || !ossl_ml_kem_encode_private_key(pos, v->prvkey_bytes, key)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 401, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", v->algorithm_name);
      goto end;
    }
    pos += v->prvkey_bytes;
  }
  if (p8fmt->pub_length != 0) {
    if (pos != buf + p8fmt->pub_offset || !ossl_ml_kem_encode_public_key(pos, v->pubkey_bytes, key)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 413, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", v->algorithm_name);
      goto end;
    }
    pos += v->pubkey_bytes;
  }
  if (pos == buf + len) {
    *out = buf;
    ret = len;
  }
  end:
  CRYPTO_free(fmt_slots, "providers/implementations/encode_decode/ml_kem_codecs.c", 427);
  if (ret == 0)
    CRYPTO_free(buf, "providers/implementations/encode_decode/ml_kem_codecs.c", 429);
  return ret;
}

c_fn int ossl_ml_kem_key_to_text(BIO * out, const ML_KEM_KEY * key, int selection) {
  uint8_t seed[64];
  uint8_t * prvenc = ((void *)0);
  uint8_t * pubenc = ((void *)0);
  size_t publen;
  size_t prvlen;
  const char * type_label = ((void *)0);
  int ret = 0;
  if (out == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 441, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  type_label = key->vinfo->algorithm_name;
  publen = key->vinfo->pubkey_bytes;
  prvlen = key->vinfo->prvkey_bytes;
  if ((selection & 1) != 0 && (((key)->s != ((void *)0)) || ((key)->d != ((void *)0)))) {
    if (BIO_printf(out, "%s Private-Key:\x0a", type_label) <= 0)
      return 0;
    if (((key)->d != ((void *)0))) {
      if (!ossl_ml_kem_encode_seed(seed, (sizeof((seed))), key))
        goto end;
      if (!ossl_bio_print_labeled_buf(out, "seed:", seed, (sizeof((seed)))))
        goto end;
    }
    if (((key)->s != ((void *)0))) {
      if ((prvenc = CRYPTO_malloc(prvlen, "providers/implementations/encode_decode/ml_kem_codecs.c", 461)) == ((void *)0))
        return 0;
      if (!ossl_ml_kem_encode_private_key(prvenc, prvlen, key))
        goto end;
      if (!ossl_bio_print_labeled_buf(out, "dk:", prvenc, prvlen))
        goto end;
    }
    ret = 1;
  }
  if (((key)->t != ((void *)0))) {
    if (ret == 0 && BIO_printf(out, "%s Public-Key:\x0a", type_label) <= 0)
      goto end;
    if ((pubenc = CRYPTO_malloc(key->vinfo->pubkey_bytes, "providers/implementations/encode_decode/ml_kem_codecs.c", 477)) == ((void *)0) || !ossl_ml_kem_encode_public_key(pubenc, publen, key) || !ossl_bio_print_labeled_buf(out, "ek:", pubenc, publen))
      goto end;
    ret = 1;
  }
  if (ret == 0)
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_kem_codecs.c", 486, __func__), ERR_set_error)(57, 128, "no %s key material available", type_label);
  end:
  CRYPTO_free(pubenc, "providers/implementations/encode_decode/ml_kem_codecs.c", 491);
  CRYPTO_free(prvenc, "providers/implementations/encode_decode/ml_kem_codecs.c", 492);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.MlKemCodecs
