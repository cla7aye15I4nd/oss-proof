import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsVerifyCtx

open C99

c_tu_begin sourceTU "crypto/ts/ts_verify_ctx.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_proto void BIO_free_all(BIO * a);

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_fwd struct stack_st_X509;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_proto void X509_STORE_free(X509_STORE * xs);

c_proto extern X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * a);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_req_st;

c_typedef struct TS_req_st TS_REQ;

c_fwd struct TS_verify_ctx;

c_typedef struct TS_verify_ctx TS_VERIFY_CTX;

c_proto TS_VERIFY_CTX * TS_VERIFY_CTX_new(void);

c_proto void TS_VERIFY_CTX_init(TS_VERIFY_CTX * ctx);

c_proto void TS_VERIFY_CTX_free(TS_VERIFY_CTX * ctx);

c_proto void TS_VERIFY_CTX_cleanup(TS_VERIFY_CTX * ctx);

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_struct TS_req_st {
  ASN1_INTEGER * version;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_OBJECT * policy_id;
  ASN1_INTEGER * nonce;
  ASN1_BOOLEAN cert_req;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct TS_verify_ctx {
  unsigned int flags;
  X509_STORE * store;
  struct stack_st_X509 * certs;
  ASN1_OBJECT * policy;
  X509_ALGOR * md_alg;
  unsigned char * imprint;
  unsigned int imprint_len;
  BIO * data;
  ASN1_INTEGER * nonce;
  GENERAL_NAME * tsa_name;
};

c_fn TS_VERIFY_CTX * TS_VERIFY_CTX_new(void) {
  TS_VERIFY_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/ts/ts_verify_ctx.c", 17);
  return ctx;
}

c_fn void TS_VERIFY_CTX_init(TS_VERIFY_CTX * ctx) {
  (void)((ctx != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: ctx != NULL", "crypto/ts/ts_verify_ctx.c", 24), 1));
  memset(ctx, 0, (sizeof((*ctx))));
}

c_fn void TS_VERIFY_CTX_free(TS_VERIFY_CTX * ctx) {
  if (!ctx)
    return;
  TS_VERIFY_CTX_cleanup(ctx);
  CRYPTO_free(ctx, "crypto/ts/ts_verify_ctx.c", 34);
}

c_fn int TS_VERIFY_CTX_add_flags(TS_VERIFY_CTX * ctx, int f) {
  ctx->flags |= f;
  return ctx->flags;
}

c_fn int TS_VERIFY_CTX_set_flags(TS_VERIFY_CTX * ctx, int f) {
  ctx->flags = f;
  return ctx->flags;
}

c_fn BIO * TS_VERIFY_CTX_set_data(TS_VERIFY_CTX * ctx, BIO * b) {
  ctx->data = b;
  return ctx->data;
}

c_fn int TS_VERIFY_CTX_set0_data(TS_VERIFY_CTX * ctx, BIO * b) {
  BIO_free_all(ctx->data);
  ctx->data = b;
  return 1;
}

c_fn X509_STORE * TS_VERIFY_CTX_set_store(TS_VERIFY_CTX * ctx, X509_STORE * s) {
  ctx->store = s;
  return ctx->store;
}

c_fn int TS_VERIFY_CTX_set0_store(TS_VERIFY_CTX * ctx, X509_STORE * s) {
  X509_STORE_free(ctx->store);
  ctx->store = s;
  return 1;
}

c_fn struct stack_st_X509 * TS_VERIFY_CTX_set_certs(TS_VERIFY_CTX * ctx, struct stack_st_X509 * certs) {
  ctx->certs = certs;
  return ctx->certs;
}

c_fn int TS_VERIFY_CTX_set0_certs(TS_VERIFY_CTX * ctx, struct stack_st_X509 * certs) {
  OSSL_STACK_OF_X509_free(ctx->certs);
  ctx->certs = certs;
  return 1;
}

c_fn unsigned char * TS_VERIFY_CTX_set_imprint(TS_VERIFY_CTX * ctx, unsigned char * hexstr, long len) {
  CRYPTO_free(ctx->imprint, "crypto/ts/ts_verify_ctx.c", 99);
  ctx->imprint = hexstr;
  ctx->imprint_len = len;
  return ctx->imprint;
}

c_fn int TS_VERIFY_CTX_set0_imprint(TS_VERIFY_CTX * ctx, unsigned char * hexstr, long len) {
  CRYPTO_free(ctx->imprint, "crypto/ts/ts_verify_ctx.c", 109);
  ctx->imprint = hexstr;
  ctx->imprint_len = len;
  return 1;
}

c_fn void TS_VERIFY_CTX_cleanup(TS_VERIFY_CTX * ctx) {
  if (!ctx)
    return;
  X509_STORE_free(ctx->store);
  OSSL_STACK_OF_X509_free(ctx->certs);
  ASN1_OBJECT_free(ctx->policy);
  X509_ALGOR_free(ctx->md_alg);
  CRYPTO_free(ctx->imprint, "crypto/ts/ts_verify_ctx.c", 126);
  BIO_free_all(ctx->data);
  ASN1_INTEGER_free(ctx->nonce);
  GENERAL_NAME_free(ctx->tsa_name);
  TS_VERIFY_CTX_init(ctx);
}

c_fn TS_VERIFY_CTX * TS_REQ_to_TS_VERIFY_CTX(TS_REQ * req, TS_VERIFY_CTX * ctx) {
  TS_VERIFY_CTX * ret = ctx;
  ASN1_OBJECT * policy;
  TS_MSG_IMPRINT * imprint;
  X509_ALGOR * md_alg;
  ASN1_OCTET_STRING * msg;
  const ASN1_INTEGER * nonce;
  size_t tmp;
  (void)((req != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: req != NULL", "crypto/ts/ts_verify_ctx.c", 147), 1));
  if (ret)
    TS_VERIFY_CTX_cleanup(ret);
  else
    if ((ret = TS_VERIFY_CTX_new()) == ((void *)0))
      return ((void *)0);
  ret->flags = ((1U << 0) | (1U << 1) | (1U << 2) | (1U << 3) | (1U << 5) | (1U << 6) | (1U << 7)) & ~((1U << 7) | (1U << 0));
  if ((policy = req->policy_id) != ((void *)0)) {
    if ((ret->policy = OBJ_dup(policy)) == ((void *)0))
      goto err;
  } else
    ret->flags &= ~(1U << 2);
  imprint = req->msg_imprint;
  md_alg = imprint->hash_algo;
  if ((ret->md_alg = X509_ALGOR_dup(md_alg)) == ((void *)0))
    goto err;
  msg = imprint->hashed_msg;
  tmp = ASN1_STRING_get_length(msg);
  if (tmp > 2147483647)
    goto err;
  ret->imprint_len = (unsigned int)tmp;
  if (ret->imprint_len == 0)
    goto err;
  if ((ret->imprint = CRYPTO_malloc(ret->imprint_len, "crypto/ts/ts_verify_ctx.c", 172)) == ((void *)0))
    goto err;
  memcpy(ret->imprint, ASN1_STRING_get0_data(msg), ret->imprint_len);
  if ((nonce = req->nonce) != ((void *)0)) {
    if ((ret->nonce = ASN1_INTEGER_dup(nonce)) == ((void *)0))
      goto err;
  } else
    ret->flags &= ~(1U << 5);
  return ret;
  err:
  if (ctx)
    TS_VERIFY_CTX_cleanup(ctx);
  else
    TS_VERIFY_CTX_free(ret);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsVerifyCtx
