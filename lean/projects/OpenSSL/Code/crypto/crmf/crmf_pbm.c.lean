import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCrmf.CrmfPbm

open C99

c_tu_begin sourceTU "crypto/crmf/crmf_pbm.c"


c_typedef long __int64_t;

c_typedef __int64_t int64_t;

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_typedef_fn int EVP_PBE_KEYGEN(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto unsigned char * EVP_Q_mac(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const char * subalg, const OSSL_PARAM * params, const void * key, size_t keylen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outsize, size_t * outlen);

c_proto int EVP_PBE_find(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_fwd struct ossl_crmf_pbmparameter_st;

c_typedef struct ossl_crmf_pbmparameter_st OSSL_CRMF_PBMPARAMETER;

c_proto extern OSSL_CRMF_PBMPARAMETER * OSSL_CRMF_PBMPARAMETER_new(void);

c_proto extern void OSSL_CRMF_PBMPARAMETER_free(OSSL_CRMF_PBMPARAMETER * a);

c_struct ossl_crmf_pbmparameter_st {
  ASN1_OCTET_STRING * salt;
  X509_ALGOR * owf;
  ASN1_INTEGER * iterationCount;
  X509_ALGOR * mac;
};

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_fn OSSL_CRMF_PBMPARAMETER * OSSL_CRMF_pbmp_new(OSSL_LIB_CTX * libctx, size_t slen, int owfnid, size_t itercnt, int macnid) {
  OSSL_CRMF_PBMPARAMETER * pbm = ((void *)0);
  unsigned char * salt = ((void *)0);
  if ((pbm = OSSL_CRMF_PBMPARAMETER_new()) == ((void *)0))
    goto err;
  if ((salt = CRYPTO_malloc(slen, "crypto/crmf/crmf_pbm.c", 44)) == ((void *)0))
    goto err;
  if (RAND_bytes_ex(libctx, salt, slen, 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 47, __func__), ERR_set_error)((56), (107), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(pbm->salt, salt, (int)slen))
    goto err;
  if (!X509_ALGOR_set0(pbm->owf, OBJ_nid2obj(owfnid), -1, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 59, __func__), ERR_set_error)((56), (111), ((void *)0));
    goto err;
  }
  if (itercnt < 100) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 74, __func__), ERR_set_error)((56), (108), ((void *)0));
    goto err;
  }
  if (itercnt > 100000) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 78, __func__), ERR_set_error)((56), (100), ((void *)0));
    goto err;
  }
  if (!ASN1_INTEGER_set(pbm->iterationCount, (long)itercnt)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 83, __func__), ERR_set_error)((56), (102), ((void *)0));
    goto err;
  }
  if (!X509_ALGOR_set0(pbm->mac, OBJ_nid2obj(macnid), -1, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 93, __func__), ERR_set_error)((56), (110), ((void *)0));
    goto err;
  }
  CRYPTO_free(salt, "crypto/crmf/crmf_pbm.c", 97);
  return pbm;
  err:
  CRYPTO_free(salt, "crypto/crmf/crmf_pbm.c", 100);
  OSSL_CRMF_PBMPARAMETER_free(pbm);
  return ((void *)0);
}

c_fn int OSSL_CRMF_pbm_new(OSSL_LIB_CTX * libctx, const char * propq, const OSSL_CRMF_PBMPARAMETER * pbmp, const unsigned char * msg, size_t msglen, const unsigned char * sec, size_t seclen, unsigned char * * out, size_t * outlen) {
  int mac_nid;
  int hmac_md_nid = 0;
  char mdname[50];
  char hmac_mdname[50];
  EVP_MD * owf = ((void *)0);
  EVP_MD_CTX * ctx = ((void *)0);
  unsigned char basekey[64];
  unsigned int bklen = 64;
  int64_t iterations;
  unsigned char * mac_res = 0;
  int ok = 0;
  if (out == ((void *)0) || pbmp == ((void *)0) || pbmp->mac == ((void *)0) || pbmp->mac->algorithm == ((void *)0) || msg == ((void *)0) || sec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 136, __func__), ERR_set_error)((56), (109), ((void *)0));
    goto err;
  }
  if ((mac_res = CRYPTO_malloc(64, "crypto/crmf/crmf_pbm.c", 139)) == ((void *)0))
    goto err;
  OBJ_obj2txt(mdname, (sizeof((mdname))), pbmp->owf->algorithm, 0);
  if ((owf = EVP_MD_fetch(libctx, mdname, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 149, __func__), ERR_set_error)((56), (112), ((void *)0));
    goto err;
  }
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(ctx, owf, ((void *)0)))
    goto err;
  if (!EVP_DigestUpdate(ctx, sec, seclen))
    goto err;
  if (!EVP_DigestUpdate(ctx, pbmp->salt->data, pbmp->salt->length))
    goto err;
  if (!EVP_DigestFinal_ex(ctx, basekey, &bklen))
    goto err;
  if (!ASN1_INTEGER_get_int64(&iterations, pbmp->iterationCount) || iterations < 100 || iterations > 100000) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 170, __func__), ERR_set_error)((56), (100), ((void *)0));
    goto err;
  }
  while (.-iterations > 0) {
    if (!EVP_DigestInit_ex(ctx, owf, ((void *)0)))
      goto err;
    if (!EVP_DigestUpdate(ctx, basekey, bklen))
      goto err;
    if (!EVP_DigestFinal_ex(ctx, basekey, &bklen))
      goto err;
  }
  mac_nid = OBJ_obj2nid(pbmp->mac->algorithm);
  if (!EVP_PBE_find(1, mac_nid, ((void *)0), &hmac_md_nid, ((void *)0)) || OBJ_obj2txt(hmac_mdname, (sizeof((hmac_mdname))), OBJ_nid2obj(hmac_md_nid), 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_pbm.c", 195, __func__), ERR_set_error)((56), (112), ((void *)0));
    goto err;
  }
  if (EVP_Q_mac(libctx, "HMAC", propq, hmac_mdname, ((void *)0), basekey, bklen, msg, msglen, mac_res, 64, outlen) == ((void *)0))
    goto err;
  ok = 1;
  err:
  OPENSSL_cleanse(basekey, bklen);
  EVP_MD_free(owf);
  EVP_MD_CTX_free(ctx);
  if (ok == 1) {
    *out = mac_res;
    return 1;
  }
  CRYPTO_free(mac_res, "crypto/crmf/crmf_pbm.c", 216);
  if (pbmp != ((void *)0) && pbmp->mac != ((void *)0)) {
    char buf[128];
    if (OBJ_obj2txt(buf, (sizeof((buf))), pbmp->mac->algorithm, 0))
      ERR_add_error_data(1, buf);
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCrmf.CrmfPbm
