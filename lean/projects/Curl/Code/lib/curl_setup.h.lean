import C99.DSL

/-! The part of `curl_setup.h` used by `lib/curlx/nonblock.c`.
Copyright (C) Daniel Stenberg, <daniel@haxx.se>, et al.
Licensed under the curl license (`patches/CURL-LICENSE`). -/

namespace Curl.Nonblock

open C99

c_header_begin curlSetupABI "lib/curl_setup.h"

c_typedef int curl_socket_t;

c_header_end curlSetupABI

end Curl.Nonblock
