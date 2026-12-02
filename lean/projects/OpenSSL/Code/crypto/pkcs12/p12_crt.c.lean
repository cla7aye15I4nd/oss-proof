import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Crt

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_crt.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const EVP_MD * EVP_sha1(void);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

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

c_typedef PKCS7 * (*sk_PKCS7_copyfunc)(const PKCS7 *);

c_fn static inline void sk_PKCS7_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_PKCS7_freefunc freefunc = (sk_PKCS7_freefunc)freefunc_arg;
  freefunc((PKCS7 *)ptr);
}

c_fn static inline void * sk_PKCS7_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_PKCS7_copyfunc copyfunc = (sk_PKCS7_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const PKCS7 *)ptr);
}

c_fn static inline int sk_PKCS7_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const PKCS7 *const *, const PKCS7 *const *) = (int (*)(const PKCS7 *const *, const PKCS7 *const *))(cmp);
  const PKCS7 *const * at = (const PKCS7 *const *)a;
  const PKCS7 *const * bt = (const PKCS7 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline PKCS7 * ossl_check_PKCS7_type(PKCS7 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS7_sk_type(struct stack_st_PKCS7 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS7_freefunc_type(sk_PKCS7_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto int X509_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto const unsigned char * X509_alias_get0(const X509 * x, int * len);

c_proto const unsigned char * X509_keyid_get0(const X509 * x, int * len);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto int EVP_PKEY_get_attr_by_NID(const EVP_PKEY * key, int nid, int lastpos);

c_proto X509_ATTRIBUTE * EVP_PKEY_get_attr(const EVP_PKEY * key, int loc);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto PKCS8_PRIV_KEY_INFO * EVP_PKEY2PKCS8(const EVP_PKEY * pkey);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_typedef void (*sk_PKCS12_SAFEBAG_freefunc)(PKCS12_SAFEBAG *);

c_typedef PKCS12_SAFEBAG * (*sk_PKCS12_SAFEBAG_copyfunc)(const PKCS12_SAFEBAG *);

c_fn static inline void sk_PKCS12_SAFEBAG_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_PKCS12_SAFEBAG_freefunc freefunc = (sk_PKCS12_SAFEBAG_freefunc)freefunc_arg;
  freefunc((PKCS12_SAFEBAG *)ptr);
}

c_fn static inline void * sk_PKCS12_SAFEBAG_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_PKCS12_SAFEBAG_copyfunc copyfunc = (sk_PKCS12_SAFEBAG_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const PKCS12_SAFEBAG *)ptr);
}

c_fn static inline int sk_PKCS12_SAFEBAG_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const PKCS12_SAFEBAG *const *, const PKCS12_SAFEBAG *const *) = (int (*)(const PKCS12_SAFEBAG *const *, const PKCS12_SAFEBAG *const *))(cmp);
  const PKCS12_SAFEBAG *const * at = (const PKCS12_SAFEBAG *const *)a;
  const PKCS12_SAFEBAG *const * bt = (const PKCS12_SAFEBAG *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline PKCS12_SAFEBAG * ossl_check_PKCS12_SAFEBAG_type(PKCS12_SAFEBAG * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS12_SAFEBAG_sk_type(struct stack_st_PKCS12_SAFEBAG * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS12_SAFEBAG_freefunc_type(sk_PKCS12_SAFEBAG_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_cert(X509 * x509);

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_secret(int type, int vtype, const unsigned char * value, int len);

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create0_p8inf(PKCS8_PRIV_KEY_INFO * p8);

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_pkcs8_encrypt_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS7 * PKCS12_pack_p7data(struct stack_st_PKCS12_SAFEBAG * sk);

c_proto PKCS7 * PKCS12_pack_p7encdata_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, struct stack_st_PKCS12_SAFEBAG * bags, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_pack_authsafes(PKCS12 * p12, struct stack_st_PKCS7 * safes);

c_proto int PKCS12_add_localkeyid(PKCS12_SAFEBAG * bag, const unsigned char * name, int namelen);

c_proto int PKCS12_add_friendlyname_utf8(PKCS12_SAFEBAG * bag, const char * name, int namelen);

c_proto int PKCS8_add_keyusage(PKCS8_PRIV_KEY_INFO * p8, int usage);

c_proto PKCS12 * PKCS12_init_ex(int mode, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_set_mac(PKCS12 * p12, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, const EVP_MD * md_type);

c_proto extern void PKCS12_free(PKCS12 * a);

c_proto extern void PKCS12_SAFEBAG_free(PKCS12_SAFEBAG * a);

c_typedef_fn int PKCS12_create_cb(PKCS12_SAFEBAG *, void *);

c_proto PKCS12 * PKCS12_create_ex(const char * pass, const char * name, EVP_PKEY * pkey, X509 * cert, struct stack_st_X509 * ca, int nid_key, int nid_cert, int iter, int mac_iter, int keytype, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS12 * PKCS12_create_ex2(const char * pass, const char * name, EVP_PKEY * pkey, X509 * cert, struct stack_st_X509 * ca, int nid_key, int nid_cert, int iter, int mac_iter, int keytype, OSSL_LIB_CTX * ctx, const char * propq, PKCS12_create_cb * cb, void * cbarg);

c_proto PKCS12_SAFEBAG * PKCS12_add_cert(struct stack_st_PKCS12_SAFEBAG * * pbags, X509 * cert);

c_proto PKCS12_SAFEBAG * PKCS12_add_key_ex(struct stack_st_PKCS12_SAFEBAG * * pbags, EVP_PKEY * key, int key_usage, int iter, int key_nid, const char * pass, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_add_safe(struct stack_st_PKCS7 * * psafes, struct stack_st_PKCS12_SAFEBAG * bags, int safe_nid, int iter, const char * pass);

c_proto int PKCS12_add_safe_ex(struct stack_st_PKCS7 * * psafes, struct stack_st_PKCS12_SAFEBAG * bags, int safe_nid, int iter, const char * pass, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS12 * PKCS12_add_safes_ex(struct stack_st_PKCS7 * safes, int p7_nid, OSSL_LIB_CTX * ctx, const char * propq);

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

c_fwd struct pkcs12_bag_st;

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

c_proto static int pkcs12_add_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, PKCS12_SAFEBAG * bag);

c_proto static int pkcs12_remove_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, PKCS12_SAFEBAG * bag);

c_proto static PKCS12_SAFEBAG * pkcs12_add_cert_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, X509 * cert, const char * name, int namelen, const unsigned char * keyid, int keyidlen);

c_fn static int copy_bag_attr(PKCS12_SAFEBAG * bag, EVP_PKEY * pkey, int nid) {
  int idx = EVP_PKEY_get_attr_by_NID(pkey, nid, -1);
  if (idx < 0)
    return 1;
  return X509at_add1_attr(&bag->attrib, EVP_PKEY_get_attr(pkey, idx)) != ((void *)0);
}

c_fn PKCS12 * PKCS12_create_ex2(const char * pass, const char * name, EVP_PKEY * pkey, X509 * cert, struct stack_st_X509 * ca, int nid_key, int nid_cert, int iter, int mac_iter, int keytype, OSSL_LIB_CTX * ctx, const char * propq, PKCS12_create_cb * cb, void * cbarg) {
  PKCS12 * p12 = ((void *)0);
  struct stack_st_PKCS7 * safes = ((void *)0);
  struct stack_st_PKCS12_SAFEBAG * bags = ((void *)0);
  PKCS12_SAFEBAG * bag = ((void *)0);
  int i;
  int cbret;
  unsigned char keyid[64];
  unsigned int keyidlen = 0;
  int namelen = -1;
  const unsigned char * pkeyid = ((void *)0);
  int pkeyidlen = -1;
  if (nid_cert == 0)
    nid_cert = 427;
  if (nid_key == 0)
    nid_key = 427;
  if (!iter)
    iter = 2048;
  if (!mac_iter)
    mac_iter = 2048;
  if (pkey == ((void *)0) && cert == ((void *)0) && ca == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_crt.c", 63, __func__), ERR_set_error)((35), (104), ((void *)0));
    return ((void *)0);
  }
  if (pkey && cert) {
    if (!X509_check_private_key(cert, pkey))
      return ((void *)0);
    if (!X509_digest(cert, EVP_sha1(), keyid, &keyidlen))
      return ((void *)0);
  }
  if (cert) {
    if (name == ((void *)0))
      name = (char *)X509_alias_get0(cert, &namelen);
    if (keyidlen > 0) {
      pkeyid = keyid;
      pkeyidlen = keyidlen;
    } else {
      pkeyid = X509_keyid_get0(cert, &pkeyidlen);
    }
    bag = pkcs12_add_cert_bag(&bags, cert, name, namelen, pkeyid, pkeyidlen);
    if (cb != ((void *)0)) {
      cbret = cb(bag, cbarg);
      if (cbret == -1) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_crt.c", 88, __func__), ERR_set_error)((35), (115), ((void *)0));
        goto err;
      } else
        if (cbret == 0) {
          pkcs12_remove_bag(&bags, bag);
        }
    }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ca)); i++) {
    if ((bag = PKCS12_add_cert(&bags, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ca), (i))))) == ((void *)0))
      goto err;
    if (cb != ((void *)0)) {
      cbret = cb(bag, cbarg);
      if (cbret == -1) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_crt.c", 103, __func__), ERR_set_error)((35), (115), ((void *)0));
        goto err;
      } else
        if (cbret == 0) {
          pkcs12_remove_bag(&bags, bag);
        }
    }
  }
  if (bags && !PKCS12_add_safe_ex(&safes, bags, nid_cert, iter, pass, ctx, propq))
    goto err;
  OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
  bags = ((void *)0);
  if (pkey) {
    bag = PKCS12_add_key_ex(&bags, pkey, keytype, iter, nid_key, pass, ctx, propq);
    if (!bag)
      goto err;
    if (!copy_bag_attr(bag, pkey, 417))
      goto err;
    if (!copy_bag_attr(bag, pkey, 856))
      goto err;
    if (name && !PKCS12_add_friendlyname_utf8(bag, name, namelen))
      goto err;
    if (keyidlen && !PKCS12_add_localkeyid(bag, keyid, keyidlen))
      goto err;
    if (cb != ((void *)0)) {
      cbret = cb(bag, cbarg);
      if (cbret == -1) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_crt.c", 136, __func__), ERR_set_error)((35), (115), ((void *)0));
        goto err;
      } else
        if (cbret == 0) {
          pkcs12_remove_bag(&bags, bag);
        }
    }
  }
  if (bags && !PKCS12_add_safe(&safes, bags, -1, 0, ((void *)0)))
    goto err;
  OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
  bags = ((void *)0);
  p12 = PKCS12_add_safes_ex(safes, 0, ctx, propq);
  if (p12 == ((void *)0))
    goto err;
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(safes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  safes = ((void *)0);
  if ((mac_iter != -1) && !PKCS12_set_mac(p12, pass, -1, ((void *)0), 0, mac_iter, ((void *)0)))
    goto err;
  return p12;
  err:
  PKCS12_free(p12);
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(safes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
  return ((void *)0);
}

c_fn PKCS12 * PKCS12_create_ex(const char * pass, const char * name, EVP_PKEY * pkey, X509 * cert, struct stack_st_X509 * ca, int nid_key, int nid_cert, int iter, int mac_iter, int keytype, OSSL_LIB_CTX * ctx, const char * propq) {
  return PKCS12_create_ex2(pass, name, pkey, cert, ca, nid_key, nid_cert, iter, mac_iter, keytype, ctx, propq, ((void *)0), ((void *)0));
}

c_fn PKCS12 * PKCS12_create(const char * pass, const char * name, EVP_PKEY * pkey, X509 * cert, struct stack_st_X509 * ca, int nid_key, int nid_cert, int iter, int mac_iter, int keytype) {
  return PKCS12_create_ex(pass, name, pkey, cert, ca, nid_key, nid_cert, iter, mac_iter, keytype, ((void *)0), ((void *)0));
}

c_fn static PKCS12_SAFEBAG * pkcs12_add_cert_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, X509 * cert, const char * name, int namelen, const unsigned char * keyid, int keyidlen) {
  PKCS12_SAFEBAG * bag = ((void *)0);
  if ((bag = PKCS12_SAFEBAG_create_cert(cert)) == ((void *)0))
    goto err;
  if (name != ((void *)0) && !PKCS12_add_friendlyname_utf8(bag, name, namelen))
    goto err;
  if (keyid != ((void *)0) && !PKCS12_add_localkeyid(bag, keyid, keyidlen))
    goto err;
  if (!pkcs12_add_bag(pbags, bag))
    goto err;
  return bag;
  err:
  PKCS12_SAFEBAG_free(bag);
  return ((void *)0);
}

c_fn PKCS12_SAFEBAG * PKCS12_add_cert(struct stack_st_PKCS12_SAFEBAG * * pbags, X509 * cert) {
  char * name = ((void *)0);
  int namelen = -1;
  const unsigned char * keyid = ((void *)0);
  int keyidlen = -1;
  name = (char *)X509_alias_get0(cert, &namelen);
  keyid = X509_keyid_get0(cert, &keyidlen);
  return pkcs12_add_cert_bag(pbags, cert, name, namelen, keyid, keyidlen);
}

c_fn PKCS12_SAFEBAG * PKCS12_add_key_ex(struct stack_st_PKCS12_SAFEBAG * * pbags, EVP_PKEY * key, int key_usage, int iter, int nid_key, const char * pass, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS12_SAFEBAG * bag = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8 = ((void *)0);
  if ((p8 = EVP_PKEY2PKCS8(key)) == ((void *)0))
    goto err;
  if (key_usage && !PKCS8_add_keyusage(p8, key_usage)) {
    PKCS8_PRIV_KEY_INFO_free(p8);
    goto err;
  }
  if (nid_key != -1) {
    bag = PKCS12_SAFEBAG_create_pkcs8_encrypt_ex(nid_key, pass, -1, ((void *)0), 0, iter, p8, ctx, propq);
  } else {
    bag = PKCS12_SAFEBAG_create0_p8inf(p8);
    if (bag != ((void *)0))
      p8 = ((void *)0);
  }
  if (p8 != ((void *)0))
    PKCS8_PRIV_KEY_INFO_free(p8);
  if (bag == ((void *)0) || !pkcs12_add_bag(pbags, bag))
    goto err;
  return bag;
  err:
  PKCS12_SAFEBAG_free(bag);
  return ((void *)0);
}

c_fn PKCS12_SAFEBAG * PKCS12_add_key(struct stack_st_PKCS12_SAFEBAG * * pbags, EVP_PKEY * key, int key_usage, int iter, int nid_key, const char * pass) {
  return PKCS12_add_key_ex(pbags, key, key_usage, iter, nid_key, pass, ((void *)0), ((void *)0));
}

c_fn PKCS12_SAFEBAG * PKCS12_add_secret(struct stack_st_PKCS12_SAFEBAG * * pbags, int nid_type, const unsigned char * value, int len) {
  PKCS12_SAFEBAG * bag = ((void *)0);
  if ((bag = PKCS12_SAFEBAG_create_secret(nid_type, 4, value, len)) == ((void *)0))
    goto err;
  if (!pkcs12_add_bag(pbags, bag))
    goto err;
  return bag;
  err:
  PKCS12_SAFEBAG_free(bag);
  return ((void *)0);
}

c_fn int PKCS12_add_safe_ex(struct stack_st_PKCS7 * * psafes, struct stack_st_PKCS12_SAFEBAG * bags, int nid_safe, int iter, const char * pass, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS7 * p7 = ((void *)0);
  int free_safes = 0;
  if (*psafes == ((void *)0)) {
    *psafes = ((struct stack_st_PKCS7 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_PKCS7_cmpfunc_thunk), sk_PKCS7_copyfunc_thunk), sk_PKCS7_freefunc_thunk));
    if (*psafes == ((void *)0))
      return 0;
    free_safes = 1;
  }
  if (nid_safe == 0)
    nid_safe = 149;
  if (nid_safe == -1)
    p7 = PKCS12_pack_p7data(bags);
  else
    p7 = PKCS12_pack_p7encdata_ex(nid_safe, pass, -1, ((void *)0), 0, iter, bags, ctx, propq);
  if (p7 == ((void *)0))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_PKCS7_sk_type(*psafes), ossl_check_PKCS7_type(p7)))
    goto err;
  return 1;
  err:
  if (free_safes) {
    OPENSSL_sk_free(ossl_check_PKCS7_sk_type(*psafes));
    *psafes = ((void *)0);
  }
  PKCS7_free(p7);
  return 0;
}

c_fn int PKCS12_add_safe(struct stack_st_PKCS7 * * psafes, struct stack_st_PKCS12_SAFEBAG * bags, int nid_safe, int iter, const char * pass) {
  return PKCS12_add_safe_ex(psafes, bags, nid_safe, iter, pass, ((void *)0), ((void *)0));
}

c_fn static int pkcs12_remove_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, PKCS12_SAFEBAG * bag) {
  PKCS12_SAFEBAG * tmp;
  if (pbags == ((void *)0) || bag == ((void *)0))
    return 1;
  if ((tmp = ((PKCS12_SAFEBAG *)OPENSSL_sk_delete_ptr(ossl_check_PKCS12_SAFEBAG_sk_type(*pbags), ossl_check_PKCS12_SAFEBAG_type(bag)))) == ((void *)0))
    return 0;
  PKCS12_SAFEBAG_free(tmp);
  return 1;
}

c_fn static int pkcs12_add_bag(struct stack_st_PKCS12_SAFEBAG * * pbags, PKCS12_SAFEBAG * bag) {
  int free_bags = 0;
  if (pbags == ((void *)0))
    return 1;
  if (*pbags == ((void *)0)) {
    *pbags = ((struct stack_st_PKCS12_SAFEBAG *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_PKCS12_SAFEBAG_cmpfunc_thunk), sk_PKCS12_SAFEBAG_copyfunc_thunk), sk_PKCS12_SAFEBAG_freefunc_thunk));
    if (*pbags == ((void *)0))
      return 0;
    free_bags = 1;
  }
  if (!OPENSSL_sk_push(ossl_check_PKCS12_SAFEBAG_sk_type(*pbags), ossl_check_PKCS12_SAFEBAG_type(bag))) {
    if (free_bags) {
      OPENSSL_sk_free(ossl_check_PKCS12_SAFEBAG_sk_type(*pbags));
      *pbags = ((void *)0);
    }
    return 0;
  }
  return 1;
}

c_fn PKCS12 * PKCS12_add_safes_ex(struct stack_st_PKCS7 * safes, int nid_p7, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS12 * p12;
  if (nid_p7 <= 0)
    nid_p7 = 21;
  p12 = PKCS12_init_ex(nid_p7, ctx, propq);
  if (p12 == ((void *)0))
    return ((void *)0);
  if (!PKCS12_pack_authsafes(p12, safes)) {
    PKCS12_free(p12);
    return ((void *)0);
  }
  return p12;
}

c_fn PKCS12 * PKCS12_add_safes(struct stack_st_PKCS7 * safes, int nid_p7) {
  return PKCS12_add_safes_ex(safes, nid_p7, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Crt
