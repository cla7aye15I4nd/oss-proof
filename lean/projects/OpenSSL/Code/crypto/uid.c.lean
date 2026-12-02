import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Uid

open C99

c_tu_begin sourceTU "crypto/uid.c"

c_pp "extern unsigned long getauxval(unsigned long) __attribute__((nothrow));"
c_proto extern unsigned long getauxval(unsigned long __type);

c_fn int OPENSSL_issetugid(void) {
  return getauxval(23) != 0;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Uid
