import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.DigestToNid

open C99

c_tu_begin sourceTU "providers/common/digest_to_nid.c"


c_typedef unsigned long size_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int ossl_digest_md_to_nid(const EVP_MD * md, const OSSL_ITEM * it, size_t it_len);

c_fn int ossl_digest_md_to_nid(const EVP_MD * md, const OSSL_ITEM * it, size_t it_len) {
  size_t i;
  if (md == ((void *)0))
    return 0;
  for (i = 0; i < it_len; i++)
    if (EVP_MD_is_a(md, it[i].ptr))
      return (int)it[i].id;
  return 0;
}

c_fn int ossl_digest_get_approved_nid(const EVP_MD * md) {
  static const OSSL_ITEM name_to_nid[11] = {
    { 64, "SHA1" }, { 675, "SHA2-224" }, { 672, "SHA2-256" }, { 673, "SHA2-384" }, { 674, "SHA2-512" }, { 1094, "SHA2-512/224" }, { 1095, "SHA2-512/256" }, { 1096, "SHA3-224" },
    { 1097, "SHA3-256" }, { 1098, "SHA3-384" }, { 1099, "SHA3-512" }
  };
  return ossl_digest_md_to_nid(md, name_to_nid, ((sizeof((name_to_nid))) / (sizeof(((name_to_nid)[0])))));
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.DigestToNid
