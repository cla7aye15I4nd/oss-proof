import Curl.Code.lib.«curl_setup.h»
import Curl.Contract

/-! `lib/curlx/nonblock.c` — `curlx_nonblock` from curl 8.23.1-DEV.
Copyright (C) Daniel Stenberg, <daniel@haxx.se>, et al.
Licensed under the curl license (`patches/CURL-LICENSE`). -/

namespace Curl.Nonblock

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin nonblockTU "lib/curlx/nonblock.c"
c_include_local "curl_setup.h"
c_include "fcntl.h"
c_include_local "curlx/nonblock.h"

c_define_const F_GETFL := 3
c_define_const F_SETFL := 4
c_define_const O_NONBLOCK := 0x800

c_fn int curlx_nonblock(curl_socket_t sockfd, int nonblock)
  requires true;
  ensures true;
{
  int flags;
  flags = fcntl(sockfd, F_GETFL, 0);
  if (flags < 0)
    return -1;
  if (!!(flags & O_NONBLOCK) == !!nonblock)
    return 0;
  if (nonblock)
    flags |= O_NONBLOCK;
  else
    flags &= ~O_NONBLOCK;
  return fcntl(sockfd, F_SETFL, flags);
}

c_tu_end nonblockTU

end Curl.Nonblock
