-- upstream-unit: curl lib/curlx/nonblock.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Code.lib.curlx.Nonblock

open C99

c_tu_begin sourceTU "nonblock.c"

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_typedef int curl_socket_t;

#[unproved]
c_fn int curlx_nonblock(curl_socket_t sockfd, int nonblock) {
  int flags;
  flags = fcntl(sockfd, 3, 0);
  if (flags < 0)
    return -1;
  if (!!(flags & 2048) == !!nonblock)
    return 0;
  if (nonblock)
    flags |= 2048;
  else
    flags &= ~2048;
  return fcntl(sockfd, 4, flags);
}

abbrev «curlx_nonblock» := sourceTU_fn_curlx_nonblock

c_tu_end sourceTU

end Curl.Code.lib.curlx.Nonblock
