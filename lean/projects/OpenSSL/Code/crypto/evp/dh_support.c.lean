import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.DhSupport

open C99

c_tu_begin sourceTU "crypto/evp/dh_support.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_struct dh_name2id_st {
  const char * name;
  int id;
  int type;
};

c_typedef struct dh_name2id_st DH_GENTYPE_NAME2ID;

c_global static const DH_GENTYPE_NAME2ID dhtype2id[4] = { { "group", 3, -1 }, { "generator", 0, 0 }, { "fips186_4", 2, 4096 }, { "fips186_2", 1, 4096 } };

c_fn const char * ossl_dh_gen_type_id2name(int id) {
  size_t i;
  for (i = 0; i < ((sizeof((dhtype2id))) / (sizeof(((dhtype2id)[0])))); ++i) {
    if (dhtype2id[i].id == id)
      return dhtype2id[i].name;
  }
  return ((void *)0);
}

c_fn int ossl_dh_gen_type_name2id(const char * name, int type) {
  size_t i;
  for (i = 0; i < ((sizeof((dhtype2id))) / (sizeof(((dhtype2id)[0])))); ++i) {
    if ((dhtype2id[i].type == -1 || type == dhtype2id[i].type) && strcmp(dhtype2id[i].name, name) == 0)
      return dhtype2id[i].id;
  }
  return -1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.DhSupport
