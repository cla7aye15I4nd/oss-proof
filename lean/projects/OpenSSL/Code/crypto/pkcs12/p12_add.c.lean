import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Add

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_add.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_X509_ALGOR;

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

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void * ASN1_item_unpack_ex(const ASN1_STRING * oct, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_fwd struct stack_st_PKCS7;

c_typedef void (*sk_PKCS7_freefunc)(PKCS7 *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_sk_type(const struct stack_st_PKCS7 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS7_sk_type(struct stack_st_PKCS7 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS7_freefunc_type(sk_PKCS7_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern PKCS7 * PKCS7_new(void);

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto PKCS7 * PKCS7_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS7_set_type(PKCS7 * p7, int type);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len);

c_proto X509_ALGOR * PKCS5_pbe_set_ex(int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * libctx);

c_proto X509_ALGOR * PKCS5_pbe2_set_iv_ex(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen, unsigned char * aiv, int prf_nid, OSSL_LIB_CTX * libctx);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_fwd struct pkcs12_bag_st;

c_typedef struct pkcs12_bag_st PKCS12_BAGS;

c_proto int PKCS12_SAFEBAG_get_nid(const PKCS12_SAFEBAG * bag);

c_proto int PKCS12_SAFEBAG_get_bag_nid(const PKCS12_SAFEBAG * bag);

c_proto const ASN1_TYPE * PKCS12_SAFEBAG_get0_bag_obj(const PKCS12_SAFEBAG * bag);

c_proto PKCS8_PRIV_KEY_INFO * PKCS8_decrypt_ex(const X509_SIG * p8, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_skey_ex(const PKCS12_SAFEBAG * bag, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS7 * PKCS12_pack_p7encdata_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, struct stack_st_PKCS12_SAFEBAG * bags, OSSL_LIB_CTX * ctx, const char * propq);

c_proto void * PKCS12_item_decrypt_d2i_ex(const X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, const ASN1_OCTET_STRING * oct, int zbuf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_OCTET_STRING * PKCS12_item_i2d_encrypt_ex(X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, void * obj, int zbuf, OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern PKCS12_SAFEBAG * PKCS12_SAFEBAG_new(void);

c_proto extern PKCS12_BAGS * PKCS12_BAGS_new(void);

c_proto extern void PKCS12_BAGS_free(PKCS12_BAGS * a);

c_proto extern const ASN1_ITEM * PKCS12_SAFEBAGS_it(void);

c_proto extern const ASN1_ITEM * PKCS12_AUTHSAFES_it(void);

c_struct PKCS12_MAC_DATA_st {
  X509_SIG * dinfo;
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_struct PKCS12_st {
  ASN1_INTEGER * version;
  PKCS12_MAC_DATA * mac;
  PKCS7 * authsafes;
};

c_struct PKCS12_SAFEBAG_st {
  ASN1_OBJECT * type;
  union {
    struct pkcs12_bag_st * bag;
    struct pkcs8_priv_key_info_st * keybag;
    X509_SIG * shkeybag;
    struct stack_st_PKCS12_SAFEBAG * safes;
    ASN1_TYPE * other;
  } value;
  struct stack_st_X509_ATTRIBUTE * attrib;
};

c_struct pkcs12_bag_st {
  ASN1_OBJECT * type;
  union {
    ASN1_OCTET_STRING * x509cert;
    ASN1_OCTET_STRING * x509crl;
    ASN1_OCTET_STRING * octet;
    ASN1_IA5STRING * sdsicert;
    ASN1_TYPE * other;
  } value;
};

c_proto struct stack_st_PKCS7 * ossl_pkcs12_unpack_authsafes_ex(const PKCS12 * p12, OSSL_LIB_CTX * libctx, const char * propq);

c_proto struct stack_st_PKCS12_SAFEBAG * ossl_pkcs12_unpack_p7encdata_ex(PKCS7 * p7, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_pkcs7_SignerInfos_set_ctx(PKCS7 * p7);

c_proto void ossl_pkcs7_set0_libctx(PKCS7 * p7, OSSL_LIB_CTX * ctx);

c_proto int ossl_pkcs7_set1_propq(PKCS7 * p7, const char * propq);

c_proto OSSL_LIB_CTX * ossl_pkcs7_ctx_get0_libctx(const PKCS7_CTX * ctx);

c_proto const char * ossl_pkcs7_ctx_get0_propq(const PKCS7_CTX * ctx);

c_fn PKCS12_SAFEBAG * PKCS12_item_pack_safebag(void * obj, const ASN1_ITEM * it, int nid1, int nid2) {
  PKCS12_BAGS * bag;
  PKCS12_SAFEBAG * safebag;
  if ((nid1 != 158 && nid1 != 160 && nid1 != 159) || (nid2 != 152 && nid2 != 153 && nid2 != 154)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 30, __func__), ERR_set_error)((35), (112), ((void *)0));
    return ((void *)0);
  }
  if ((bag = PKCS12_BAGS_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 34, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  bag->type = OBJ_nid2obj(nid1);
  if (!ASN1_item_pack(obj, it, &bag->value.octet)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 39, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((safebag = PKCS12_SAFEBAG_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 43, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  safebag->value.bag = bag;
  safebag->type = OBJ_nid2obj(nid2);
  return safebag;
  err:
  PKCS12_BAGS_free(bag);
  return ((void *)0);
}

c_fn PKCS7 * PKCS12_pack_p7data(struct stack_st_PKCS12_SAFEBAG * sk) {
  PKCS7 * p7;
  if ((p7 = PKCS7_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 61, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  p7->type = OBJ_nid2obj(21);
  if ((p7->d.data = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 66, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_item_pack(sk, (PKCS12_SAFEBAGS_it()), &p7->d.data)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 71, __func__), ERR_set_error)((35), (100), ((void *)0));
    goto err;
  }
  return p7;
  err:
  PKCS7_free(p7);
  return ((void *)0);
}

c_fn struct stack_st_PKCS12_SAFEBAG * PKCS12_unpack_p7data(PKCS7 * p7) {
  if (!(OBJ_obj2nid((p7)->type) == 21)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 85, __func__), ERR_set_error)((35), (121), ((void *)0));
    return ((void *)0);
  }
  if (p7->d.data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 90, __func__), ERR_set_error)((35), (101), ((void *)0));
    return ((void *)0);
  }
  return ASN1_item_unpack_ex(p7->d.data, (PKCS12_SAFEBAGS_it()), ossl_pkcs7_ctx_get0_libctx(&p7->ctx), ossl_pkcs7_ctx_get0_propq(&p7->ctx));
}

c_fn PKCS7 * PKCS12_pack_p7encdata_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, struct stack_st_PKCS12_SAFEBAG * bags, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS7 * p7;
  X509_ALGOR * pbe;
  EVP_CIPHER * pbe_ciph = ((void *)0);
  if ((p7 = PKCS7_new_ex(ctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 111, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!PKCS7_set_type(p7, 26)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 115, __func__), ERR_set_error)((35), (120), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  pbe_ciph = EVP_CIPHER_fetch(ctx, OBJ_nid2sn(pbe_nid), propq);
  ERR_pop_to_mark();
  if (pbe_ciph != ((void *)0)) {
    pbe = PKCS5_pbe2_set_iv_ex(pbe_ciph, iter, salt, saltlen, ((void *)0), -1, ctx);
  } else {
    pbe = PKCS5_pbe_set_ex(pbe_nid, iter, salt, saltlen, ctx);
  }
  if (pbe == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 130, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  X509_ALGOR_free(p7->d.encrypted->enc_data->algorithm);
  p7->d.encrypted->enc_data->algorithm = pbe;
  ASN1_OCTET_STRING_free(p7->d.encrypted->enc_data->enc_data);
  if (!(p7->d.encrypted->enc_data->enc_data = PKCS12_item_i2d_encrypt_ex(pbe, (PKCS12_SAFEBAGS_it()), pass, passlen, bags, 1, ctx, propq))) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 138, __func__), ERR_set_error)((35), (103), ((void *)0));
    goto err;
  }
  EVP_CIPHER_free(pbe_ciph);
  return p7;
  err:
  PKCS7_free(p7);
  EVP_CIPHER_free(pbe_ciph);
  return ((void *)0);
}

c_fn PKCS7 * PKCS12_pack_p7encdata(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, struct stack_st_PKCS12_SAFEBAG * bags) {
  return PKCS12_pack_p7encdata_ex(pbe_nid, pass, passlen, salt, saltlen, iter, bags, ((void *)0), ((void *)0));
}

c_fn struct stack_st_PKCS12_SAFEBAG * ossl_pkcs12_unpack_p7encdata_ex(PKCS7 * p7, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq) {
  if (!(OBJ_obj2nid((p7)->type) == 26))
    return ((void *)0);
  if (p7->d.encrypted == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 167, __func__), ERR_set_error)((35), (101), ((void *)0));
    return ((void *)0);
  }
  return PKCS12_item_decrypt_d2i_ex(p7->d.encrypted->enc_data->algorithm, (PKCS12_SAFEBAGS_it()), pass, passlen, p7->d.encrypted->enc_data->enc_data, 1, libctx, propq);
}

c_fn struct stack_st_PKCS12_SAFEBAG * PKCS12_unpack_p7encdata(PKCS7 * p7, const char * pass, int passlen) {
  return ossl_pkcs12_unpack_p7encdata_ex(p7, pass, passlen, p7->ctx.libctx, p7->ctx.propq);
}

c_fn PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_skey_ex(const PKCS12_SAFEBAG * bag, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq) {
  if (bag == ((void *)0) || PKCS12_SAFEBAG_get_nid(bag) != 151 || bag->value.shkeybag == ((void *)0))
    return ((void *)0);
  return PKCS8_decrypt_ex(bag->value.shkeybag, pass, passlen, ctx, propq);
}

c_fn PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_skey(const PKCS12_SAFEBAG * bag, const char * pass, int passlen) {
  return PKCS12_decrypt_skey_ex(bag, pass, passlen, ((void *)0), ((void *)0));
}

c_fn PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_secretbag(const PKCS12_SAFEBAG * bag, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq) {
  const ASN1_TYPE * bag_obj;
  const unsigned char * p;
  X509_SIG * p8enc = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  if (PKCS12_SAFEBAG_get_nid(bag) != 154)
    return ((void *)0);
  if (PKCS12_SAFEBAG_get_bag_nid(bag) != 151)
    return ((void *)0);
  bag_obj = PKCS12_SAFEBAG_get0_bag_obj(bag);
  if (bag_obj == ((void *)0) || bag_obj->type != 4)
    return ((void *)0);
  p = ASN1_STRING_get0_data(bag_obj->value.octet_string);
  p8enc = d2i_X509_SIG(((void *)0), &p, (unsigned int)ASN1_STRING_get_length(bag_obj->value.octet_string));
  if (p8enc == ((void *)0))
    return ((void *)0);
  p8inf = PKCS8_decrypt_ex(p8enc, pass, passlen, ctx, propq);
  X509_SIG_free(p8enc);
  return p8inf;
}

c_fn int PKCS12_pack_authsafes(PKCS12 * p12, struct stack_st_PKCS7 * safes) {
  if (p12 == ((void *)0) || p12->authsafes == ((void *)0) || !(OBJ_obj2nid((p12->authsafes)->type) == 21)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 235, __func__), ERR_set_error)((35), (121), ((void *)0));
    return 0;
  }
  if (ASN1_item_pack(safes, (PKCS12_AUTHSAFES_it()), &p12->authsafes->d.data))
    return 1;
  return 0;
}

c_fn struct stack_st_PKCS7 * ossl_pkcs12_unpack_authsafes_ex(const PKCS12 * p12, OSSL_LIB_CTX * libctx, const char * propq) {
  struct stack_st_PKCS7 * p7s;
  PKCS7 * p7;
  int i;
  if (!(OBJ_obj2nid((p12->authsafes)->type) == 21)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 252, __func__), ERR_set_error)((35), (121), ((void *)0));
    return ((void *)0);
  }
  if (p12->authsafes->d.data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_add.c", 257, __func__), ERR_set_error)((35), (101), ((void *)0));
    return ((void *)0);
  }
  p7s = ASN1_item_unpack_ex(p12->authsafes->d.data, (PKCS12_AUTHSAFES_it()), libctx, propq);
  if (p7s != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_sk_type(p7s)); i++) {
      p7 = ((PKCS7 *)OPENSSL_sk_value(ossl_check_const_PKCS7_sk_type(p7s), (i)));
      ossl_pkcs7_set0_libctx(p7, libctx);
      if (!ossl_pkcs7_set1_propq(p7, propq))
        goto err;
      ossl_pkcs7_SignerInfos_set_ctx(p7);
    }
  }
  return p7s;
  err:
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(p7s), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  return ((void *)0);
}

c_fn struct stack_st_PKCS7 * PKCS12_unpack_authsafes(const PKCS12 * p12) {
  PKCS7_CTX * p7ctx;
  p7ctx = &p12->authsafes->ctx;
  return ossl_pkcs12_unpack_authsafes_ex(p12, ossl_pkcs7_ctx_get0_libctx(p7ctx), ossl_pkcs7_ctx_get0_propq(p7ctx));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Add
