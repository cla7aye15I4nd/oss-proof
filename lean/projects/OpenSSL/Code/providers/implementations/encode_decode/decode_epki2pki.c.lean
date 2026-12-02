import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodeEpki2pki

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_epki2pki.c"


c_typedef unsigned long size_t;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_input_type;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len);

c_proto void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_proto unsigned char * PKCS12_pbe_crypt_ex(const X509_ALGOR * algor, const char * pass, int passlen, const unsigned char * in, int inlen, unsigned char * * data, int * datalen, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_proto int ossl_epki2pki_der_decode(unsigned char * der, long der_len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM epki2pki_set_ctx_params_list[2] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct epki2pki_set_ctx_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int epki2pki_set_ctx_params_decoder(const OSSL_PARAM * p, struct epki2pki_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DECODER_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1599:
          goto ossl_decoder_param_properties;
        }
      if (__builtin_expect(!!(strcmp("properties", s + 0) == 0), 1)) {
        ossl_decoder_param_properties:
        if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_epki2pki.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto static void * epki2pki_newctx(void * arg0);

c_proto static void epki2pki_freectx(void * arg0);

c_proto static int epki2pki_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_proto static const OSSL_PARAM * epki2pki_settable_ctx_params(void * arg0);

c_proto static int epki2pki_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_struct epki2pki_ctx_st {
  PROV_CTX * provctx;
  char propq[256];
};

c_fn static void * epki2pki_newctx(void * provctx) {
  struct epki2pki_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_epki2pki.c", 47);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void epki2pki_freectx(void * vctx) {
  struct epki2pki_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_epki2pki.c", 58);
}

c_fn static const OSSL_PARAM * epki2pki_settable_ctx_params(void * provctx) {
  return epki2pki_set_ctx_params_list;
}

c_fn static int epki2pki_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct epki2pki_ctx_st * ctx = vctx;
  struct epki2pki_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !epki2pki_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->propq;
  if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((ctx->propq)))))
    return 0;
  return 1;
}

c_fn static int epki2pki_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct epki2pki_ctx_st * ctx = vctx;
  BUF_MEM * mem = ((void *)0);
  unsigned char * der = ((void *)0);
  long der_len = 0;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  int ok = 0;
  if (in == ((void *)0))
    return 0;
  ok = (asn1_d2i_read_bio(in, &mem) >= 0);
  BIO_free(in);
  if (!ok)
    return 1;
  der = (unsigned char *)mem->data;
  der_len = (long)mem->length;
  CRYPTO_free(mem, "providers/implementations/encode_decode/decode_epki2pki.c", 111);
  ok = ossl_epki2pki_der_decode(der, der_len, selection, data_cb, data_cbarg, pw_cb, pw_cbarg, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
  CRYPTO_free(der, "providers/implementations/encode_decode/decode_epki2pki.c", 116);
  return ok;
}

c_fn int ossl_epki2pki_der_decode(unsigned char * der, long der_len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * pder = der;
  unsigned char * new_der = ((void *)0);
  X509_SIG * p8 = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  const X509_ALGOR * alg = ((void *)0);
  int ok = 1;
  ERR_set_mark();
  if ((p8 = d2i_X509_SIG(((void *)0), &pder, der_len)) != ((void *)0)) {
    char pbuf[1024];
    size_t plen = 0;
    ERR_clear_last_mark();
    if (!pw_cb(pbuf, (sizeof((pbuf))), &plen, ((void *)0), pw_cbarg)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_epki2pki.c", 140, __func__), ERR_set_error)((57), (159), ((void *)0));
      ok = 0;
    } else {
      const ASN1_OCTET_STRING * oct;
      int new_der_len = 0;
      X509_SIG_get0(p8, &alg, &oct);
      if (!PKCS12_pbe_crypt_ex(alg, pbuf, (int)plen, oct->data, oct->length, &new_der, &new_der_len, 0, libctx, propq)) {
        ok = 0;
      } else {
        der = new_der;
        der_len = new_der_len;
      }
      alg = ((void *)0);
    }
    X509_SIG_free(p8);
  } else {
    ERR_pop_to_mark();
  }
  ERR_set_mark();
  pder = der;
  p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &pder, der_len);
  ERR_pop_to_mark();
  if (p8inf != ((void *)0) && PKCS8_pkey_get0(((void *)0), ((void *)0), ((void *)0), &alg, p8inf)) {
    char keytype[50];
    OSSL_PARAM params[6];
    OSSL_PARAM * p = params;
    int objtype = 2;
    OBJ_obj2txt(keytype, (sizeof((keytype))), alg->algorithm, 0);
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, keytype, 0);
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_input_type, "DER", 0);
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, "PrivateKeyInfo", 0);
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_data, der, der_len);
    *p++ = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &objtype);
    *p = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
  }
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  CRYPTO_free(new_der, "providers/implementations/encode_decode/decode_epki2pki.c", 193);
  return ok;
}

c_global const OSSL_DISPATCH ossl_EncryptedPrivateKeyInfo_der_to_der_decoder_functions[6] = { { 1, (void (*)(void))epki2pki_newctx }, { 2, (void (*)(void))epki2pki_freectx }, { 11, (void (*)(void))epki2pki_decode }, { 6, (void (*)(void))epki2pki_settable_ctx_params }, { 5, (void (*)(void))epki2pki_set_ctx_params }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodeEpki2pki
