import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Npas

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_npas.c"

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it);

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

c_struct PBEPARAM_st {
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_typedef struct PBEPARAM_st PBEPARAM;

c_struct PBE2PARAM_st {
  X509_ALGOR * keyfunc;
  X509_ALGOR * encryption;
};

c_typedef struct PBE2PARAM_st PBE2PARAM;

c_struct PBKDF2PARAM_st {
  ASN1_TYPE * salt;
  ASN1_INTEGER * iter;
  ASN1_INTEGER * keylength;
  X509_ALGOR * prf;
};

c_typedef struct PBKDF2PARAM_st PBKDF2PARAM;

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

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest);

c_proto void X509_SIG_getm(X509_SIG * sig, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pdigest);

c_proto extern void PBEPARAM_free(PBEPARAM * a);

c_proto extern const ASN1_ITEM * PBEPARAM_it(void);

c_proto extern void PBE2PARAM_free(PBE2PARAM * a);

c_proto extern const ASN1_ITEM * PBE2PARAM_it(void);

c_proto extern void PBKDF2PARAM_free(PBKDF2PARAM * a);

c_proto extern const ASN1_ITEM * PBKDF2PARAM_it(void);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_typedef void (*sk_PKCS12_SAFEBAG_freefunc)(PKCS12_SAFEBAG *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS12_SAFEBAG_sk_type(const struct stack_st_PKCS12_SAFEBAG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS12_SAFEBAG_sk_type(struct stack_st_PKCS12_SAFEBAG * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS12_SAFEBAG_freefunc_type(sk_PKCS12_SAFEBAG_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto int PKCS12_SAFEBAG_get_nid(const PKCS12_SAFEBAG * bag);

c_proto PKCS8_PRIV_KEY_INFO * PKCS8_decrypt_ex(const X509_SIG * p8, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto X509_SIG * PKCS8_encrypt_ex(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS7 * PKCS12_pack_p7data(struct stack_st_PKCS12_SAFEBAG * sk);

c_proto struct stack_st_PKCS12_SAFEBAG * PKCS12_unpack_p7data(PKCS7 * p7);

c_proto PKCS7 * PKCS12_pack_p7encdata_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, struct stack_st_PKCS12_SAFEBAG * bags, OSSL_LIB_CTX * ctx, const char * propq);

c_proto struct stack_st_PKCS12_SAFEBAG * PKCS12_unpack_p7encdata(PKCS7 * p7, const char * pass, int passlen);

c_proto int PKCS12_pack_authsafes(PKCS12 * p12, struct stack_st_PKCS7 * safes);

c_proto struct stack_st_PKCS7 * PKCS12_unpack_authsafes(const PKCS12 * p12);

c_proto int PKCS12_gen_mac(PKCS12 * p12, const char * pass, int passlen, unsigned char * mac, unsigned int * maclen);

c_proto int PKCS12_verify_mac(PKCS12 * p12, const char * pass, int passlen);

c_proto extern void PKCS12_SAFEBAG_free(PKCS12_SAFEBAG * a);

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

c_proto static int newpass_p12(PKCS12 * p12, const char * oldpass, const char * newpass);

c_proto static int newpass_bags(struct stack_st_PKCS12_SAFEBAG * bags, const char * oldpass, const char * newpass, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int newpass_bag(PKCS12_SAFEBAG * bag, const char * oldpass, const char * newpass, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int alg_get(const X509_ALGOR * alg, int * pnid, int * piter, int * psaltlen, int * cipherid);

c_fn int PKCS12_newpass(PKCS12 * p12, const char * oldpass, const char * newpass) {
  if (p12 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_npas.c", 41, __func__), ERR_set_error)((35), (105), ((void *)0));
    return 0;
  }
  if (p12->mac != ((void *)0)) {
    if (!PKCS12_verify_mac(p12, oldpass, -1)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_npas.c", 48, __func__), ERR_set_error)((35), (113), ((void *)0));
      return 0;
    }
  }
  if (!newpass_p12(p12, oldpass, newpass)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_npas.c", 53, __func__), ERR_set_error)((35), (114), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int newpass_p12(PKCS12 * p12, const char * oldpass, const char * newpass) {
  struct stack_st_PKCS7 * asafes = ((void *)0);
  struct stack_st_PKCS7 * newsafes = ((void *)0);
  struct stack_st_PKCS12_SAFEBAG * bags = ((void *)0);
  int i;
  int bagnid;
  int pbe_nid = 0;
  int pbe_iter = 0;
  int pbe_saltlen = 0;
  int cipherid = 0;
  PKCS7 * p7;
  PKCS7 * p7new = ((void *)0);
  ASN1_OCTET_STRING * p12_data_tmp = ((void *)0);
  ASN1_OCTET_STRING * macoct = ((void *)0);
  unsigned char mac[64];
  unsigned int maclen;
  int rv = 0;
  if ((asafes = PKCS12_unpack_authsafes(p12)) == ((void *)0))
    goto err;
  if ((newsafes = ((struct stack_st_PKCS7 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_PKCS7_cmpfunc_thunk), sk_PKCS7_copyfunc_thunk), sk_PKCS7_freefunc_thunk))) == ((void *)0))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_sk_type(asafes)); i++) {
    p7 = ((PKCS7 *)OPENSSL_sk_value(ossl_check_const_PKCS7_sk_type(asafes), (i)));
    bagnid = OBJ_obj2nid(p7->type);
    if (bagnid == 21) {
      bags = PKCS12_unpack_p7data(p7);
    } else
      if (bagnid == 26) {
        bags = PKCS12_unpack_p7encdata(p7, oldpass, -1);
        if (p7->d.encrypted == ((void *)0) || !alg_get(p7->d.encrypted->enc_data->algorithm, &pbe_nid, &pbe_iter, &pbe_saltlen, &cipherid))
          goto err;
      } else {
        continue;
      }
    if (bags == ((void *)0))
      goto err;
    if (!newpass_bags(bags, oldpass, newpass, p7->ctx.libctx, p7->ctx.propq))
      goto err;
    if (bagnid == 21)
      p7new = PKCS12_pack_p7data(bags);
    else
      p7new = PKCS12_pack_p7encdata_ex(cipherid != 0 ? cipherid : pbe_nid, newpass, -1, ((void *)0), pbe_saltlen, pbe_iter, bags, p7->ctx.libctx, p7->ctx.propq);
    if (p7new == ((void *)0) || !OPENSSL_sk_push(ossl_check_PKCS7_sk_type(newsafes), ossl_check_PKCS7_type(p7new))) {
      PKCS7_free(p7new);
      goto err;
    }
    OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
    bags = ((void *)0);
  }
  p12_data_tmp = p12->authsafes->d.data;
  if ((p12->authsafes->d.data = ASN1_OCTET_STRING_new()) == ((void *)0))
    goto err;
  if (!PKCS12_pack_authsafes(p12, newsafes))
    goto err;
  if (p12->mac != ((void *)0)) {
    if (!PKCS12_gen_mac(p12, newpass, -1, mac, &maclen))
      goto err;
    X509_SIG_getm(p12->mac->dinfo, ((void *)0), &macoct);
    if (!ASN1_OCTET_STRING_set(macoct, mac, maclen))
      goto err;
  }
  rv = 1;
  err:
  if (rv == 1) {
    ASN1_OCTET_STRING_free(p12_data_tmp);
  } else
    if (p12_data_tmp != ((void *)0)) {
      ASN1_OCTET_STRING_free(p12->authsafes->d.data);
      p12->authsafes->d.data = p12_data_tmp;
    }
  OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(asafes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(newsafes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  return rv;
}

c_fn static int newpass_bags(struct stack_st_PKCS12_SAFEBAG * bags, const char * oldpass, const char * newpass, OSSL_LIB_CTX * libctx, const char * propq) {
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS12_SAFEBAG_sk_type(bags)); i++) {
    if (!newpass_bag(((PKCS12_SAFEBAG *)OPENSSL_sk_value(ossl_check_const_PKCS12_SAFEBAG_sk_type(bags), (i))), oldpass, newpass, libctx, propq))
      return 0;
  }
  return 1;
}

c_fn static int newpass_bag(PKCS12_SAFEBAG * bag, const char * oldpass, const char * newpass, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_CIPHER * cipher = ((void *)0);
  PKCS8_PRIV_KEY_INFO * p8;
  X509_SIG * p8new;
  int p8_nid;
  int p8_saltlen;
  int p8_iter;
  int cipherid = 0;
  const X509_ALGOR * shalg;
  if (PKCS12_SAFEBAG_get_nid(bag) != 151)
    return 1;
  if ((p8 = PKCS8_decrypt_ex(bag->value.shkeybag, oldpass, -1, libctx, propq)) == ((void *)0))
    return 0;
  X509_SIG_get0(bag->value.shkeybag, &shalg, ((void *)0));
  if (!alg_get(shalg, &p8_nid, &p8_iter, &p8_saltlen, &cipherid)) {
    PKCS8_PRIV_KEY_INFO_free(p8);
    return 0;
  }
  if (cipherid != 0) {
    cipher = EVP_CIPHER_fetch(libctx, OBJ_nid2sn(cipherid), propq);
    if (cipher == ((void *)0)) {
      PKCS8_PRIV_KEY_INFO_free(p8);
      return 0;
    }
  }
  p8new = PKCS8_encrypt_ex(p8_nid, cipher, newpass, -1, ((void *)0), p8_saltlen, p8_iter, p8, libctx, propq);
  PKCS8_PRIV_KEY_INFO_free(p8);
  EVP_CIPHER_free(cipher);
  if (p8new == ((void *)0))
    return 0;
  X509_SIG_free(bag->value.shkeybag);
  bag->value.shkeybag = p8new;
  return 1;
}

c_fn static int alg_get(const X509_ALGOR * alg, int * pnid, int * piter, int * psaltlen, int * cipherid) {
  int ret = 0;
  int pbenid;
  int aparamtype;
  int encnid;
  int prfnid;
  const ASN1_OBJECT * aoid;
  const void * aparam;
  PBEPARAM * pbe = ((void *)0);
  PBE2PARAM * pbe2 = ((void *)0);
  PBKDF2PARAM * kdf = ((void *)0);
  X509_ALGOR_get0(&aoid, &aparamtype, &aparam, alg);
  pbenid = OBJ_obj2nid(aoid);
  switch (pbenid) {
  case 161:
    if (aparamtype == 16)
      pbe2 = ASN1_item_unpack(aparam, (PBE2PARAM_it()));
  if (pbe2 == ((void *)0))
    goto done;
  X509_ALGOR_get0(((void *)0), &aparamtype, &aparam, pbe2->keyfunc);
  X509_ALGOR_get0(&aoid, ((void *)0), ((void *)0), pbe2->encryption);
  encnid = OBJ_obj2nid(aoid);
  if (aparamtype == 16)
    kdf = ASN1_item_unpack(aparam, (PBKDF2PARAM_it()));
  if (kdf == ((void *)0))
    goto done;
  if (kdf->salt->type != 4)
    goto done;
  if (kdf->prf == ((void *)0)) {
    prfnid = 163;
  } else {
    X509_ALGOR_get0(&aoid, ((void *)0), ((void *)0), kdf->prf);
    prfnid = OBJ_obj2nid(aoid);
  }
  *psaltlen = kdf->salt->value.octet_string->length;
  *piter = ASN1_INTEGER_get(kdf->iter);
  *pnid = prfnid;
  *cipherid = encnid;
  break;
  default:
    pbe = ASN1_TYPE_unpack_sequence((PBEPARAM_it()), alg->parameter);
  if (pbe == ((void *)0))
    goto done;
  *pnid = OBJ_obj2nid(alg->algorithm);
  *piter = ASN1_INTEGER_get(pbe->iter);
  *psaltlen = pbe->salt->length;
  *cipherid = 0;
  ret = 1;
  break;
  }
  ret = 1;
  done:
  if (kdf != ((void *)0))
    PBKDF2PARAM_free(kdf);
  if (pbe2 != ((void *)0))
    PBE2PARAM_free(pbe2);
  if (pbe != ((void *)0))
    PBEPARAM_free(pbe);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Npas
