import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodeSpki2typespki

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_spki2typespki.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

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

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_input_type;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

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

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto X509_PUBKEY * ossl_d2i_X509_PUBKEY_INTERNAL(const unsigned char * * pp, long len, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_X509_PUBKEY_INTERNAL_free(X509_PUBKEY * xpub);

c_proto int ossl_x509_algor_is_sm2(const X509_ALGOR * palg);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_spki2typespki_der_decode(unsigned char * der, long len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_read_der(PROV_CTX * provctx, OSSL_CORE_BIO * cin, unsigned char * * data, long * len);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM spki2typespki_set_ctx_params_list[2] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct spki2typespki_set_ctx_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int spki2typespki_set_ctx_params_decoder(const OSSL_PARAM * p, struct spki2typespki_set_ctx_params_st * r) {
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
          (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_spki2typespki.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * spki2typespki_newctx(void * arg0);

c_proto static void spki2typespki_freectx(void * arg0);

c_proto static int spki2typespki_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_proto static const OSSL_PARAM * spki2typespki_settable_ctx_params(void * arg0);

c_proto static int spki2typespki_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_struct spki2typespki_ctx_st {
  PROV_CTX * provctx;
  char propq[256];
};

c_fn static void * spki2typespki_newctx(void * provctx) {
  struct spki2typespki_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_spki2typespki.c", 44);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void spki2typespki_freectx(void * vctx) {
  struct spki2typespki_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_spki2typespki.c", 55);
}

c_fn static const OSSL_PARAM * spki2typespki_settable_ctx_params(void * provctx) {
  return spki2typespki_set_ctx_params_list;
}

c_fn static int spki2typespki_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct spki2typespki_ctx_st * ctx = vctx;
  struct spki2typespki_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !spki2typespki_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->propq;
  if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((ctx->propq)))))
    return 0;
  return 1;
}

c_fn static int spki2typespki_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct spki2typespki_ctx_st * ctx = vctx;
  unsigned char * der;
  long len;
  int ok = 0;
  if (!ossl_read_der(ctx->provctx, cin, &der, &len))
    return 1;
  ok = ossl_spki2typespki_der_decode(der, len, selection, data_cb, data_cbarg, pw_cb, pw_cbarg, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
  CRYPTO_free(der, "providers/implementations/encode_decode/decode_spki2typespki.c", 95);
  return ok;
}

c_fn int ossl_spki2typespki_der_decode(unsigned char * der, long len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * derp = der;
  X509_PUBKEY * xpub = ((void *)0);
  X509_ALGOR * algor = ((void *)0);
  const ASN1_OBJECT * oid = ((void *)0);
  char dataname[50];
  OSSL_PARAM params[6];
  OSSL_PARAM * p = params;
  int objtype = 2;
  int ok = 0;
  xpub = ossl_d2i_X509_PUBKEY_INTERNAL(&derp, len, libctx, propq);
  if (xpub == ((void *)0)) {
    ok = 1;
    goto end;
  }
  if (!X509_PUBKEY_get0_param(((void *)0), ((void *)0), ((void *)0), &algor, xpub))
    goto end;
  X509_ALGOR_get0(&oid, ((void *)0), ((void *)0), algor);
  dataname[0] = '\x00';
  if (OBJ_obj2nid(oid) == 408 && ossl_x509_algor_is_sm2(algor))
    OPENSSL_strlcpy(dataname, "SM2", (sizeof((dataname))));
  if (dataname[0] == '\x00' && OBJ_obj2nid(oid) == 919)
    OPENSSL_strlcpy(dataname, "RSA", (sizeof((dataname))));
  if (dataname[0] == '\x00' && OBJ_obj2txt(dataname, (sizeof((dataname))), oid, 0) <= 0)
    goto end;
  ossl_X509_PUBKEY_INTERNAL_free(xpub);
  xpub = ((void *)0);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, dataname, 0);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_input_type, "DER", 0);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, "SubjectPublicKeyInfo", 0);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_data, der, len);
  *p++ = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &objtype);
  *p = OSSL_PARAM_construct_end();
  ok = data_cb(params, data_cbarg);
  end:
  ossl_X509_PUBKEY_INTERNAL_free(xpub);
  return ok;
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_der_decoder_functions[6] = { { 1, (void (*)(void))spki2typespki_newctx }, { 2, (void (*)(void))spki2typespki_freectx }, { 11, (void (*)(void))spki2typespki_decode }, { 6, (void (*)(void))spki2typespki_settable_ctx_params }, { 5, (void (*)(void))spki2typespki_set_ctx_params }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodeSpki2typespki
