import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreInit

open C99

c_tu_begin sourceTU "crypto/store/store_init.c"

c_proto void ossl_store_destroy_loaders_int(void);

c_fn void ossl_store_cleanup_int(void) {
  ossl_store_destroy_loaders_int();
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreInit
