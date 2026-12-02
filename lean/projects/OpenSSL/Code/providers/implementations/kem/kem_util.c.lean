import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.KemUtil

open C99

c_tu_begin sourceTU "providers/implementations/kem/kem_util.c"


c_typedef unsigned long size_t;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_typedef struct {
  unsigned int id;
  const char * mode;
} KEM_MODE;

c_global static const KEM_MODE eckem_modename_id_map[2] = { { 1, "DHKEM" }, { 0, ((void *)0) } };

c_fn int ossl_eckem_modename2id(const char * name) {
  size_t i;
  if (name == ((void *)0))
    return 0;
  for (i = 0; eckem_modename_id_map[i].mode != ((void *)0); ++i) {
    if (OPENSSL_strcasecmp(name, eckem_modename_id_map[i].mode) == 0)
      return eckem_modename_id_map[i].id;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.KemUtil
