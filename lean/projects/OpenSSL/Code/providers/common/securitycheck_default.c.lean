import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.SecuritycheckDefault

open C99

c_tu_begin sourceTU "providers/common/securitycheck_default.c"


c_typedef unsigned long size_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_proto int ossl_digest_md_to_nid(const EVP_MD * md, const OSSL_ITEM * it, size_t it_len);

c_proto int ossl_digest_get_approved_nid(const EVP_MD * md);

c_fn int ossl_digest_rsa_sign_get_md_nid(const EVP_MD * md) {
  int mdnid;
  static const OSSL_ITEM name_to_nid[7] = { { 4, "MD5" }, { 114, "MD5-SHA1" }, { 3, "MD2" }, { 257, "MD4" }, { 95, "MDC2" }, { 117, "RIPEMD160" }, { 1143, "SM3" } };
  mdnid = ossl_digest_get_approved_nid(md);
  if (mdnid == 0)
    mdnid = ossl_digest_md_to_nid(md, name_to_nid, ((sizeof((name_to_nid))) / (sizeof(((name_to_nid)[0])))));
  return mdnid;
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.SecuritycheckDefault
