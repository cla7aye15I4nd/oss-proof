import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaSchemes

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_schemes.c"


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

c_fn static int meth2nid(const void * meth, int (*meth_is_a)(const void *, const char *), const OSSL_ITEM * items, size_t items_n) {
  size_t i;
  if (meth != ((void *)0))
    for (i = 0; i < items_n; i++)
      if (meth_is_a(meth, items[i].ptr))
        return (int)items[i].id;
  return 0;
}

c_fn static const char * nid2name(int meth, const OSSL_ITEM * items, size_t items_n) {
  size_t i;
  for (i = 0; i < items_n; i++)
    if (meth == (int)items[i].id)
      return items[i].ptr;
  return ((void *)0);
}

c_global static const OSSL_ITEM oaeppss_name_nid_map[7] = { { 64, "SHA1" }, { 675, "SHA2-224" }, { 672, "SHA2-256" }, { 673, "SHA2-384" }, { 674, "SHA2-512" }, { 1094, "SHA2-512/224" }, { 1095, "SHA2-512/256" } };

c_fn static int md_is_a(const void * md, const char * name) {
  return EVP_MD_is_a(md, name);
}

c_fn int ossl_rsa_oaeppss_md2nid(const EVP_MD * md) {
  return meth2nid(md, md_is_a, oaeppss_name_nid_map, ((sizeof((oaeppss_name_nid_map))) / (sizeof(((oaeppss_name_nid_map)[0])))));
}

c_fn const char * ossl_rsa_oaeppss_nid2name(int md) {
  return nid2name(md, oaeppss_name_nid_map, ((sizeof((oaeppss_name_nid_map))) / (sizeof(((oaeppss_name_nid_map)[0])))));
}

c_fn const char * ossl_rsa_mgf_nid2name(int mgf) {
  if (mgf == 911)
    return "MGF1";
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaSchemes
