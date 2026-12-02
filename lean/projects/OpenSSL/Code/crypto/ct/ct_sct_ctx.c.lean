import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtSctCtx

open C99

c_tu_begin sourceTU "crypto/ct/ct_sct_ctx.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct sct_ctx_st;

c_typedef struct sct_ctx_st SCT_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_proto extern X509 * X509_dup(const X509 * a);

c_proto extern X509_EXTENSION * X509_EXTENSION_dup(const X509_EXTENSION * a);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern void X509_free(X509 * a);

c_proto extern int i2d_X509(const X509 * a, unsigned char * * out);

c_proto int i2d_re_X509_tbs(X509 * x, unsigned char * * pp);

c_proto int X509_set_issuer_name(X509 * x, const X509_NAME * name);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos);

c_proto const X509_EXTENSION * X509_get_ext(const X509 * x, int loc);

c_proto X509_EXTENSION * X509_delete_ext(X509 * x, int loc);

c_proto int X509_add_ext(X509 * x, const X509_EXTENSION * ex, int loc);

c_proto int X509_EXTENSION_set_data(X509_EXTENSION * ex, const ASN1_OCTET_STRING * data);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_struct sct_ctx_st {
  EVP_PKEY * pkey;
  unsigned char * pkeyhash;
  size_t pkeyhashlen;
  unsigned char * ihash;
  size_t ihashlen;
  unsigned char * certder;
  size_t certderlen;
  unsigned char * preder;
  size_t prederlen;
  uint64_t epoch_time_in_ms;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto int SCT_CTX_set1_issuer_pubkey(SCT_CTX * sctx, const X509_PUBKEY * pubkey);

c_fn SCT_CTX * SCT_CTX_new(OSSL_LIB_CTX * libctx, const char * propq) {
  SCT_CTX * sctx = CRYPTO_zalloc((sizeof((*sctx))), "crypto/ct/ct_sct_ctx.c", 25);
  if (sctx == ((void *)0))
    return ((void *)0);
  sctx->libctx = libctx;
  if (propq != ((void *)0)) {
    sctx->propq = CRYPTO_strdup(propq, "crypto/ct/ct_sct_ctx.c", 32);
    if (sctx->propq == ((void *)0)) {
      CRYPTO_free(sctx, "crypto/ct/ct_sct_ctx.c", 34);
      return ((void *)0);
    }
  }
  return sctx;
}

c_fn void SCT_CTX_free(SCT_CTX * sctx) {
  if (sctx == ((void *)0))
    return;
  EVP_PKEY_free(sctx->pkey);
  CRYPTO_free(sctx->pkeyhash, "crypto/ct/ct_sct_ctx.c", 47);
  CRYPTO_free(sctx->ihash, "crypto/ct/ct_sct_ctx.c", 48);
  CRYPTO_free(sctx->certder, "crypto/ct/ct_sct_ctx.c", 49);
  CRYPTO_free(sctx->preder, "crypto/ct/ct_sct_ctx.c", 50);
  CRYPTO_free(sctx->propq, "crypto/ct/ct_sct_ctx.c", 51);
  CRYPTO_free(sctx, "crypto/ct/ct_sct_ctx.c", 52);
}

c_fn static int ct_x509_get_ext(X509 * cert, int nid, int * is_duplicated) {
  int ret = X509_get_ext_by_NID(cert, nid, -1);
  if (is_duplicated != ((void *)0))
    *is_duplicated = ret >= 0 && X509_get_ext_by_NID(cert, nid, ret) >= 0;
  return ret;
}

c_fn static int ct_x509_cert_fixup(X509 * cert, X509 * presigner) {
  int ret = 0;
  int preidx;
  int certidx;
  int pre_akid_ext_is_dup;
  int cert_akid_ext_is_dup;
  X509_EXTENSION * new = ((void *)0);
  if (presigner == ((void *)0)) {
    ret = 1;
    goto done;
  }
  preidx = ct_x509_get_ext(presigner, 90, &pre_akid_ext_is_dup);
  certidx = ct_x509_get_ext(cert, 90, &cert_akid_ext_is_dup);
  if (preidx < -1 || certidx < -1)
    goto done;
  if (pre_akid_ext_is_dup || cert_akid_ext_is_dup)
    goto done;
  if (preidx >= 0 && certidx == -1)
    goto done;
  if (preidx == -1 && certidx >= 0)
    goto done;
  if (!X509_set_issuer_name(cert, X509_get_issuer_name(presigner)))
    goto done;
  if (preidx != -1) {
    const X509_EXTENSION * preext = X509_get_ext(presigner, preidx);
    const X509_EXTENSION * certext = X509_get_ext(cert, certidx);
    const ASN1_OCTET_STRING * preextdata;
    if (preext == ((void *)0) || certext == ((void *)0))
      goto done;
    if ((new = X509_EXTENSION_dup(certext)) == ((void *)0))
      goto done;
    preextdata = X509_EXTENSION_get_data(preext);
    if (preextdata == ((void *)0) || !X509_EXTENSION_set_data(new, preextdata))
      goto done;
    X509_EXTENSION_free(X509_delete_ext(cert, certidx));
    certext = ((void *)0);
    if (!X509_add_ext(cert, new, certidx))
      goto done;
    ret = 1;
  }
  done:
  X509_EXTENSION_free(new);
  return ret;
}

c_fn int SCT_CTX_set1_cert(SCT_CTX * sctx, X509 * cert, X509 * presigner) {
  unsigned char * certder = ((void *)0);
  unsigned char * preder = ((void *)0);
  X509 * pretmp = ((void *)0);
  int certderlen = 0;
  int prederlen = 0;
  int idx = -1;
  int poison_ext_is_dup;
  int sct_ext_is_dup;
  int poison_idx = ct_x509_get_ext(cert, 952, &poison_ext_is_dup);
  if (poison_ext_is_dup)
    goto err;
  if (poison_idx == -1) {
    if (presigner != ((void *)0))
      goto err;
    certderlen = i2d_X509(cert, &certder);
    if (certderlen < 0)
      goto err;
  }
  idx = ct_x509_get_ext(cert, 951, &sct_ext_is_dup);
  if (sct_ext_is_dup)
    goto err;
  if (idx >= 0 && poison_idx >= 0) {
    goto err;
  }
  if (idx == -1) {
    idx = poison_idx;
  }
  if (idx >= 0) {
    pretmp = X509_dup(cert);
    if (pretmp == ((void *)0))
      goto err;
    X509_EXTENSION_free(X509_delete_ext(pretmp, idx));
    if (!ct_x509_cert_fixup(pretmp, presigner))
      goto err;
    prederlen = i2d_re_X509_tbs(pretmp, &preder);
    if (prederlen <= 0)
      goto err;
  }
  X509_free(pretmp);
  CRYPTO_free(sctx->certder, "crypto/ct/ct_sct_ctx.c", 197);
  sctx->certder = certder;
  sctx->certderlen = certderlen;
  CRYPTO_free(sctx->preder, "crypto/ct/ct_sct_ctx.c", 201);
  sctx->preder = preder;
  sctx->prederlen = prederlen;
  return 1;
  err:
  CRYPTO_free(certder, "crypto/ct/ct_sct_ctx.c", 207);
  CRYPTO_free(preder, "crypto/ct/ct_sct_ctx.c", 208);
  X509_free(pretmp);
  return 0;
}

c_fn static int ct_public_key_hash(SCT_CTX * sctx, const X509_PUBKEY * pkey, unsigned char * * hash, size_t * hash_len) {
  int ret = 0;
  unsigned char * md = ((void *)0);
  unsigned char * der = ((void *)0);
  int der_len;
  unsigned int md_len;
  EVP_MD * sha256 = EVP_MD_fetch(sctx->libctx, "SHA2-256", sctx->propq);
  if (sha256 == ((void *)0))
    goto err;
  if (*hash != ((void *)0) && *hash_len >= 32) {
    md = *hash;
  } else {
    md = CRYPTO_malloc(32, "crypto/ct/ct_sct_ctx.c", 229);
    if (md == ((void *)0))
      goto err;
  }
  der_len = i2d_X509_PUBKEY(pkey, &der);
  if (der_len <= 0)
    goto err;
  if (!EVP_Digest(der, der_len, md, &md_len, sha256, ((void *)0)))
    goto err;
  if (md != *hash) {
    CRYPTO_free(*hash, "crypto/ct/ct_sct_ctx.c", 243);
    *hash = md;
    *hash_len = 32;
  }
  md = ((void *)0);
  ret = 1;
  err:
  EVP_MD_free(sha256);
  CRYPTO_free(md, "crypto/ct/ct_sct_ctx.c", 252);
  CRYPTO_free(der, "crypto/ct/ct_sct_ctx.c", 253);
  return ret;
}

c_fn int SCT_CTX_set1_issuer(SCT_CTX * sctx, X509 * issuer) {
  return SCT_CTX_set1_issuer_pubkey(sctx, X509_get_X509_PUBKEY(issuer));
}

c_fn int SCT_CTX_set1_issuer_pubkey(SCT_CTX * sctx, const X509_PUBKEY * pubkey) {
  return ct_public_key_hash(sctx, pubkey, &sctx->ihash, &sctx->ihashlen);
}

c_fn int SCT_CTX_set1_pubkey(SCT_CTX * sctx, X509_PUBKEY * pubkey) {
  EVP_PKEY * pkey = X509_PUBKEY_get(pubkey);
  if (pkey == ((void *)0))
    return 0;
  if (!ct_public_key_hash(sctx, pubkey, &sctx->pkeyhash, &sctx->pkeyhashlen)) {
    EVP_PKEY_free(pkey);
    return 0;
  }
  EVP_PKEY_free(sctx->pkey);
  sctx->pkey = pkey;
  return 1;
}

c_fn void SCT_CTX_set_time(SCT_CTX * sctx, uint64_t time_in_ms) {
  sctx->epoch_time_in_ms = time_in_ms;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtSctCtx
