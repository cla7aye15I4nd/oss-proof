import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ThreadsLib

open C99

c_tu_begin sourceTU "crypto/threads_lib.c"

c_fn void OPENSSL_fork_prepare(void) {
}

c_fn void OPENSSL_fork_parent(void) {
}

c_fn void OPENSSL_fork_child(void) {
}

c_tu_end sourceTU

end OpenSSL.Crypto.ThreadsLib
