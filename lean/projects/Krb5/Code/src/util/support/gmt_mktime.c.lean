import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.GmtMktime

open C99

c_tu_begin sourceTU "src/util/support/gmt_mktime.c"

c_typedef long __time_t;

c_typedef __time_t time_t;

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern time_t timegm(struct tm *) __attribute__((nothrow));"
c_proto extern time_t timegm(struct tm * __tp);

c_proto time_t krb5int_gmt_mktime(struct tm * arg0);

c_fn time_t krb5int_gmt_mktime(struct tm * t) {
  return timegm(t);
}

c_tu_end sourceTU

end Krb5.UtilSupport.GmtMktime
