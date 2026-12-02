import C99.DSL
import OpenSSL.Contract

/-! `crypto/aes/aes_misc.c` — `AES_options` from OpenSSL 4.2.0-dev.
Copyright 2002-2020 The OpenSSL Project Authors. All Rights Reserved.
Licensed under the Apache License 2.0 (`patches/OPENSSL-LICENSE`). -/

namespace OpenSSL.AesMisc

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred aes_options_result [m'] := OpenSSL.Spec.AesOptionsResult

c_tu_begin aesMiscTU "crypto/aes/aes_misc.c"
c_include "openssl/opensslv.h"
c_include "openssl/aes.h"
c_include_local "aes_local.h"

c_fn const char *AES_options(void)
  requires true;
  ensures aes_options_result(ret);
{
  return "aes(partial)";
}

c_tu_end aesMiscTU

end OpenSSL.AesMisc
