import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.MlDsaCodecs

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/ml_dsa_codecs.c"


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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_global extern const char *const OSSL_PKEY_PARAM_ml_dsa_input_formats;

c_global extern const char *const OSSL_PKEY_PARAM_ml_dsa_output_formats;

c_proto int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen);

c_struct ml_dsa_params_st {
  const char * alg;
  int evp_type;
  int tau;
  int bit_strength;
  int gamma1;
  int gamma2;
  size_t k;
  size_t l;
  int eta;
  int beta;
  int omega;
  int security_category;
  size_t sk_len;
  size_t pk_len;
  size_t sig_len;
};

c_typedef struct ml_dsa_params_st ML_DSA_PARAMS;

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto const ML_DSA_PARAMS * ossl_ml_dsa_params_get(int evp_type);

c_proto const ML_DSA_PARAMS * ossl_ml_dsa_key_params(const ML_DSA_KEY * key);

c_proto ML_DSA_KEY * ossl_ml_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, int evp_type);

c_proto void ossl_ml_dsa_key_free(ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_pub(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_priv(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_seed(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_get_prov_flags(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_set_prekey(ML_DSA_KEY * key, int flags_set, int flags_clr, const uint8_t * seed, size_t seed_len, const uint8_t * sk, size_t sk_len);

c_proto int ossl_ml_dsa_pk_decode(ML_DSA_KEY * key, const uint8_t * in, size_t in_len);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto const char * ossl_prov_ctx_get_param(PROV_CTX * ctx, const char * name, const char * defval);

c_proto ML_DSA_KEY * ossl_prov_ml_dsa_new(PROV_CTX * provctx, const char * propq, int evp_type);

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

c_global static const ML_COMMON_SPKI_FMT ml_dsa_44_spkifmt = { {
    48, 130, 5, 50, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 3,
    17, 3, 130, 5, 33, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_dsa_44_p8fmt[6] = { {
    "seed-priv", 2602, 0, 813828646, 1056, 6, 32, 75631104,
    42, 2560, 0, 0
  }, {
    "priv-only", 2564, 0, 75631104, 0, 0, 0, 0,
    4, 2560, 0, 0
  }, {
    "oqskeypair", 3876, 0, 75632416, 0, 0, 0, 0,
    4, 2560, 2564, 1312
  }, {
    "seed-only", 34, 2, 32800, 0, 2, 32, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 2560, 4, 0, 0, 0, 0, 0,
    0, 2560, 0, 0
  }, {
    "bare-seed", 32, 4, 0, 0, 0, 32, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_SPKI_FMT ml_dsa_65_spkifmt = { {
    48, 130, 7, 178, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 3,
    18, 3, 130, 7, 161, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_dsa_65_p8fmt[6] = { {
    "seed-priv", 4074, 0, 813830118, 1056, 6, 32, 75632576,
    42, 4032, 0, 0
  }, {
    "priv-only", 4036, 0, 75632576, 0, 0, 0, 0,
    4, 4032, 0, 0
  }, {
    "oqskeypair", 5988, 0, 75634528, 0, 0, 0, 0,
    4, 4032, 4036, 1952
  }, {
    "seed-only", 34, 2, 32800, 0, 2, 32, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 4032, 4, 0, 0, 0, 0, 0,
    0, 4032, 0, 0
  }, {
    "bare-seed", 32, 4, 0, 0, 0, 32, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_SPKI_FMT ml_dsa_87_spkifmt = { {
    48, 130, 10, 50, 48, 11, 6, 9,
    96, 134, 72, 1, 101, 3, 4, 3,
    19, 3, 130, 10, 33, 0
  } };

c_global static const ML_COMMON_PKCS8_FMT ml_dsa_87_p8fmt[6] = { {
    "seed-priv", 4938, 0, 813830982, 1056, 6, 32, 75633440,
    42, 4896, 0, 0
  }, {
    "priv-only", 4900, 0, 75633440, 0, 0, 0, 0,
    4, 4896, 0, 0
  }, {
    "oqskeypair", 7492, 0, 75636032, 0, 0, 0, 0,
    4, 4896, 4900, 2592
  }, {
    "seed-only", 34, 2, 32800, 0, 2, 32, 0,
    0, 0, 0, 0
  }, {
    "bare-priv", 4896, 4, 0, 0, 0, 0, 0,
    0, 4896, 0, 0
  }, {
    "bare-seed", 32, 4, 0, 0, 0, 32, 0,
    0, 0, 0, 0
  } };

c_global static const ML_COMMON_CODEC codecs[3] = { { &ml_dsa_44_spkifmt, ml_dsa_44_p8fmt }, { &ml_dsa_65_spkifmt, ml_dsa_65_p8fmt }, { &ml_dsa_87_spkifmt, ml_dsa_87_p8fmt } };

c_fn static const ML_COMMON_CODEC * ml_dsa_get_codec(int evp_type) {
  switch (evp_type) {
  case 1457:
    return &codecs[0];
  case 1458:
    return &codecs[1];
  case 1459:
    return &codecs[2];
  }
  return ((void *)0);
}

c_fn ML_DSA_KEY * ossl_ml_dsa_d2i_PUBKEY(const uint8_t * pk, int pk_len, int evp_type, PROV_CTX * provctx, const char * propq) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  const ML_COMMON_CODEC * codec;
  const ML_DSA_PARAMS * params;
  ML_DSA_KEY * ret;
  if ((params = ossl_ml_dsa_params_get(evp_type)) == ((void *)0) || (codec = ml_dsa_get_codec(evp_type)) == ((void *)0))
    return ((void *)0);
  if (pk_len != 22 + (ossl_ssize_t)params->pk_len || memcmp(pk, codec->spkifmt->asn1_prefix, 22) != 0)
    return ((void *)0);
  pk_len -= 22;
  pk += 22;
  if ((ret = ossl_ml_dsa_key_new(libctx, propq, evp_type)) == ((void *)0))
    return ((void *)0);
  if (!ossl_ml_dsa_pk_decode(ret, pk, (size_t)pk_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 131, __func__), ERR_set_error)(57, 141, "error parsing %s public key from input SPKI", params->alg);
    ossl_ml_dsa_key_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn ML_DSA_KEY * ossl_ml_dsa_d2i_PKCS8(const uint8_t * prvenc, int prvlen, int evp_type, PROV_CTX * provctx, const char * propq) {
  const ML_DSA_PARAMS * v;
  const ML_COMMON_CODEC * codec;
  ML_COMMON_PKCS8_FMT_PREF * fmt_slots = ((void *)0);
  ML_COMMON_PKCS8_FMT_PREF * slot;
  const ML_COMMON_PKCS8_FMT * p8fmt;
  ML_DSA_KEY * key = ((void *)0);
  ML_DSA_KEY * ret = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  const uint8_t * buf;
  const uint8_t * pos;
  const X509_ALGOR * alg = ((void *)0);
  const char * formats;
  int len;
  int ptype;
  uint32_t magic;
  uint16_t seed_magic;
  const uint8_t * seed = ((void *)0);
  const uint8_t * priv = ((void *)0);
  if ((v = ossl_ml_dsa_params_get(evp_type)) == ((void *)0) || (codec = ml_dsa_get_codec(evp_type)) == ((void *)0))
    return 0;
  if ((p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &prvenc, prvlen)) == ((void *)0))
    return 0;
  if (!PKCS8_pkey_get0(((void *)0), &buf, &len, &alg, p8inf))
    goto end;
  if (OBJ_obj2nid(alg->algorithm) != evp_type)
    goto end;
  formats = ossl_prov_ctx_get_param(provctx, OSSL_PKEY_PARAM_ml_dsa_input_formats, ((void *)0));
  fmt_slots = ossl_ml_common_pkcs8_fmt_order(v->alg, codec->p8fmt, "input", formats);
  if (fmt_slots == ((void *)0))
    goto end;
  X509_ALGOR_get0(((void *)0), &ptype, ((void *)0), alg);
  if (ptype != -1) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 187, __func__), ERR_set_error)(57, 249, "unexpected parameters with a PKCS#8 %s private key", v->alg);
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
  if (p8fmt == ((void *)0) || (p8fmt->seed_length > 0 && p8fmt->seed_length != 32) || (p8fmt->priv_length > 0 && p8fmt->priv_length != v->sk_len) || (p8fmt->pub_length > 0 && p8fmt->pub_length != v->pk_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 210, __func__), ERR_set_error)(57, 245, "no matching enabled %s private key input formats", v->alg);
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
    pos += 32;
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
    pos += v->sk_len;
  }
  if (p8fmt->pub_length > 0) {
    if (pos != buf + p8fmt->pub_offset)
      goto end;
    pos += v->pk_len;
  }
  if (pos != buf + len)
    goto end;
  if ((key = ossl_prov_ml_dsa_new(provctx, propq, evp_type)) == ((void *)0))
    goto end;
  if (p8fmt->seed_length > 0)
    seed = buf + p8fmt->seed_offset;
  if (p8fmt->priv_length > 0)
    priv = buf + p8fmt->priv_offset;
  if (ossl_ml_dsa_set_prekey(key, 0, 0, seed, 32, priv, v->sk_len))
    ret = key;
  end:
  CRYPTO_free(fmt_slots, "providers/implementations/encode_decode/ml_dsa_codecs.c", 263);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  if (ret == ((void *)0))
    ossl_ml_dsa_key_free(key);
  return ret;
}

c_fn int ossl_ml_dsa_i2d_pubkey(const ML_DSA_KEY * key, unsigned char * * out) {
  const ML_DSA_PARAMS * params = ossl_ml_dsa_key_params(key);
  const uint8_t * pk = ossl_ml_dsa_key_get_pub(key);
  if (pk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 277, __func__), ERR_set_error)(57, 220, "no %s public key data available", params->alg);
    return 0;
  }
  if (out != ((void *)0) && (*out = CRYPTO_memdup((pk), params->pk_len, "providers/implementations/encode_decode/ml_dsa_codecs.c", 282)) == ((void *)0))
    return 0;
  return (int)params->pk_len;
}

c_fn int ossl_ml_dsa_i2d_prvkey(const ML_DSA_KEY * key, uint8_t * * out, PROV_CTX * provctx, const char * formats) {
  const ML_DSA_PARAMS * params = ossl_ml_dsa_key_params(key);
  const ML_COMMON_CODEC * codec;
  ML_COMMON_PKCS8_FMT_PREF * fmt_slots;
  ML_COMMON_PKCS8_FMT_PREF * slot;
  const ML_COMMON_PKCS8_FMT * p8fmt;
  uint8_t * buf = ((void *)0);
  uint8_t * pos;
  int len = 32;
  int ret = 0;
  const uint8_t * seed = ossl_ml_dsa_key_get_seed(key);
  const uint8_t * sk = ossl_ml_dsa_key_get_priv(key);
  if ((codec = ml_dsa_get_codec(params->evp_type)) == ((void *)0))
    return 0;
  if (sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 306, __func__), ERR_set_error)(57, 221, "no %s private key data available", params->alg);
    return 0;
  }
  if (formats == ((void *)0)) {
    if ((ossl_ml_dsa_key_get_prov_flags(key) & (1 << 1)) == 0)
      seed = ((void *)0);
    formats = ossl_prov_ctx_get_param(provctx, OSSL_PKEY_PARAM_ml_dsa_output_formats, ((void *)0));
  }
  fmt_slots = ossl_ml_common_pkcs8_fmt_order(params->alg, codec->p8fmt, "output", formats);
  if (fmt_slots == ((void *)0))
    return 0;
  for (slot = fmt_slots; (p8fmt = slot->fmt) != ((void *)0); ++slot)
    if (seed != ((void *)0) || p8fmt->seed_length == 0)
      break;
  if (p8fmt == ((void *)0) || (p8fmt->seed_length > 0 && p8fmt->seed_length != 32) || (p8fmt->priv_length > 0 && p8fmt->priv_length != params->sk_len) || (p8fmt->pub_length > 0 && p8fmt->pub_length != params->pk_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 333, __func__), ERR_set_error)(57, 245, "no matching enabled %s private key output formats", params->alg);
    goto end;
  }
  len = (int)p8fmt->p8_bytes;
  if (out == ((void *)0)) {
    ret = len;
    goto end;
  }
  if ((pos = buf = CRYPTO_malloc((size_t)len, "providers/implementations/encode_decode/ml_dsa_codecs.c", 345)) == ((void *)0))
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
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 358, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", params->alg);
  goto end;
  }
  if (p8fmt->seed_length != 0) {
    if (pos + (sizeof(uint16_t)) == buf + p8fmt->seed_offset)
      pos = OPENSSL_store_u16_be(pos, p8fmt->seed_magic);
    if (pos != buf + p8fmt->seed_offset) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 371, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", params->alg);
      goto end;
    }
    memcpy(pos, seed, 32);
    pos += 32;
  }
  if (p8fmt->priv_length != 0) {
    if (pos + (sizeof(uint32_t)) == buf + p8fmt->priv_offset)
      pos = OPENSSL_store_u32_be(pos, p8fmt->priv_magic);
    if (pos != buf + p8fmt->priv_offset) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 382, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", params->alg);
      goto end;
    }
    memcpy(pos, sk, params->sk_len);
    pos += params->sk_len;
  }
  if (p8fmt->pub_length != 0) {
    if (pos != buf + p8fmt->pub_offset) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 393, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "error encoding %s private key", params->alg);
      goto end;
    }
    memcpy(pos, ossl_ml_dsa_key_get_pub(key), params->pk_len);
    pos += params->pk_len;
  }
  if (pos == buf + len) {
    *out = buf;
    ret = len;
  }
  end:
  CRYPTO_free(fmt_slots, "providers/implementations/encode_decode/ml_dsa_codecs.c", 407);
  if (ret == 0)
    CRYPTO_free(buf, "providers/implementations/encode_decode/ml_dsa_codecs.c", 409);
  return ret;
}

c_fn int ossl_ml_dsa_key_to_text(BIO * out, const ML_DSA_KEY * key, int selection) {
  const ML_DSA_PARAMS * params;
  const uint8_t * seed;
  const uint8_t * sk;
  const uint8_t * pk;
  if (out == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 419, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  params = ossl_ml_dsa_key_params(key);
  pk = ossl_ml_dsa_key_get_pub(key);
  sk = ossl_ml_dsa_key_get_priv(key);
  seed = ossl_ml_dsa_key_get_seed(key);
  if (pk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 429, __func__), ERR_set_error)(57, 128, "no %s key material available", params->alg);
    return 0;
  }
  if ((selection & 1) != 0) {
    if (sk == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_dsa_codecs.c", 436, __func__), ERR_set_error)(57, 128, "no %s key material available", params->alg);
      return 0;
    }
    if (BIO_printf(out, "%s Private-Key:\x0a", params->alg) <= 0)
      return 0;
    if (seed != ((void *)0) && !ossl_bio_print_labeled_buf(out, "seed:", seed, 32))
      return 0;
    if (!ossl_bio_print_labeled_buf(out, "priv:", sk, params->sk_len))
      return 0;
  } else
    if ((selection & 2) != 0) {
      if (BIO_printf(out, "%s Public-Key:\x0a", params->alg) <= 0)
        return 0;
    }
  if (!ossl_bio_print_labeled_buf(out, "pub:", pk, params->pk_len))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.MlDsaCodecs
