import C99.DSL
import Libidn2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.String

open C99

c_spec_lib C99.Spec
c_spec_pred read_buf [m] := Libidn2.Spec.ReadBuf
c_spec_pred memeq_result [m] := Libidn2.Spec.MemeqResult

c_tu_begin sourceTU "gl/string.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto extern _Bool memeq(const void * __s1, const void * __s2, size_t __n);
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n)
  requires read_buf(__s1, lean(__n.toNat)) && read_buf(__s2, lean(__n.toNat));
  modifies nothing;
  ensures memeq_result(__s1, __s2, __n, ret);
{
  return !memcmp(__s1, __s2, __n);
}

c_proto extern _Bool streq(const char * __s1, const char * __s2);
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_tu_end sourceTU

end Libidn2.Gl.String
