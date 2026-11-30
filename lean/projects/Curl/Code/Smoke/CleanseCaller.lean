-- fixture: exercise a C caller of the encoded OpenSSL assembly routine
import C99.DSL
import OpenSSL.Code.crypto.Cleanse

/-!
# C99 ↔ x86-64 Assembly Smoke Caller (`Curl.Smoke.CleanseCaller`)

Defines a C99 wrapper `curl_secure_zero(unsigned char *buf, unsigned long len)`
using `C99.DSL` that calls external `OPENSSL_cleanse(buf, len)`.
-/

namespace Curl.Smoke

open C99

c_tu_begin curlSmokeTU "curl_smoke.c"

c_proto extern void OPENSSL_cleanse(void *ptr, unsigned long len);

c_fn void curl_secure_zero(unsigned char *buf, unsigned long len) {
  OPENSSL_cleanse((void *)buf, len);
}

c_tu_end curlSmokeTU

def curlSmokeProg : Prog :=
  Sem.progOfTUs [curlSmokeTU]

end Curl.Smoke
