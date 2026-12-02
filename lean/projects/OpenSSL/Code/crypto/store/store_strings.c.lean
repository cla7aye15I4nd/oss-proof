import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreStrings

open C99

c_tu_begin sourceTU "crypto/store/store_strings.c"

c_global static const char *const type_strings[7] = { "Name", "Parameters", "Public key", "Pkey", "Certificate", "CRL", "Symmetric key" };

c_fn const char * OSSL_STORE_INFO_type_string(int type) {
  int types = ((sizeof((type_strings))) / (sizeof(((type_strings)[0]))));
  if (type < 1 || type > types)
    return ((void *)0);
  return type_strings[type - 1];
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreStrings
