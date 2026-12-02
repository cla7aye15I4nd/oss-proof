import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesXtsFips

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_xts_fips.c"

c_global const int ossl_aes_xts_allow_insecure_decrypt = 1;

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesXtsFips
