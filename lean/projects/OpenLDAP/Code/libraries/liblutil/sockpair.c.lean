import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Sockpair

open C99

c_tu_begin sourceTU "libraries/liblutil/sockpair.c"

c_pp "extern int pipe(int *) __attribute__((nothrow));"
c_proto extern int pipe(int * __pipedes);

c_typedef int ber_socket_t;

c_proto extern int lutil_pair(ber_socket_t * sd);

c_fn int lutil_pair(ber_socket_t * sds) {
  return pipe(sds);
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Sockpair
