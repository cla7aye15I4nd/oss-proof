import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Parsedate

open C99

c_tu_begin sourceTU "lib/parsedate.c"


c_typedef short __int16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_typedef __int16_t int16_t;

c_typedef long curl_off_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long uintptr_t;

c_pp "time_t curl_getdate(const char *, const time_t *) __attribute__((visibility(\"default\")));"
c_proto time_t curl_getdate(const char * p, const time_t * unused);

c_pp "static void Wcurl_multi_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_charpp(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_charpp(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_pushcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_pushcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_notifycb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_notifycb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_socketcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_socketcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_timercb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_timercb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_write_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_write_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_resolver_start_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_resolver_start_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_read_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_read_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ioctl_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ioctl_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_sockopt_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_sockopt_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_opensocket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_opensocket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_progress_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_progress_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_xferinfo_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_xferinfo_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_debug_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_debug_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_conv_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_conv_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_seek_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_seek_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_end_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_end_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_close_socket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_close_socket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_fnmatch_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_fnmatch_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstsread_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstsread_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstswrite_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstswrite_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_key_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_key_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_interleave_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_interleave_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_prereq_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_prereq_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_trailer_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_trailer_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_error_buffer(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_error_buffer(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curlu(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curlu(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_FILE(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_FILE(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_postfields(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_postfields(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_httpost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_httpost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_mimepost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_mimepost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_CURLSH(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_CURLSH(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_double(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_double(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_certinfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_certinfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_socket(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_socket(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_global extern const char *const Curl_wkday[7];

c_global extern const char *const Curl_month[12];

c_proto int Curl_getdate_capped(const char * p, time_t * tp);

c_global const char *const Curl_wkday[7] = { "Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun" };

c_global const char *const Curl_month[12] = {
  "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug",
  "Sep", "Oct", "Nov", "Dec"
};

c_proto static int checkday(const char * check, size_t len);

c_struct c2lean_anon_1 {
  const char * suffix;
  size_t slen;
};

c_fn static int checkday(const char * check, size_t len) {
  int day;
  if (len < 3)
    return -1;
  switch (((uint32_t)(((check[0]) | 32) << 16) | (uint32_t)(((check[1]) | 32) << 8) | (uint32_t)((check[2]) | 32))) {
  case ((uint32_t)((('m') | 32) << 16) | (uint32_t)((('o') | 32) << 8) | (uint32_t)(('n') | 32)):
    day = 0;
  break;
  case ((uint32_t)((('t') | 32) << 16) | (uint32_t)((('u') | 32) << 8) | (uint32_t)(('e') | 32)):
    day = 1;
  break;
  case ((uint32_t)((('w') | 32) << 16) | (uint32_t)((('e') | 32) << 8) | (uint32_t)(('d') | 32)):
    day = 2;
  break;
  case ((uint32_t)((('t') | 32) << 16) | (uint32_t)((('h') | 32) << 8) | (uint32_t)(('u') | 32)):
    day = 3;
  break;
  case ((uint32_t)((('f') | 32) << 16) | (uint32_t)((('r') | 32) << 8) | (uint32_t)(('i') | 32)):
    day = 4;
  break;
  case ((uint32_t)((('s') | 32) << 16) | (uint32_t)((('a') | 32) << 8) | (uint32_t)(('t') | 32)):
    day = 5;
  break;
  case ((uint32_t)((('s') | 32) << 16) | (uint32_t)((('u') | 32) << 8) | (uint32_t)(('n') | 32)):
    day = 6;
  break;
  default:
    return -1;
  }
  if (len > 3) {
    static const struct c2lean_anon_1 daysuffix[7] = { { "day", 3 }, { "sday", 4 }, { "nesday", 6 }, { "rsday", 5 }, { "day", 3 }, { "urday", 5 }, { "day", 3 } };
    size_t slen = daysuffix[day].slen;
    const char * suffix = daysuffix[day].suffix;
    size_t i;
    if ((len - 3) != slen)
      return -1;
    for (i = 0; i < slen; i++) {
      if (((check[3 + i]) | 32) != suffix[i])
        return -1;
    }
  }
  return day;
}

c_proto static int checkmonth(const char * check, size_t len);

c_fn static int checkmonth(const char * check, size_t len) {
  if (len != 3)
    return -1;
  switch (((uint32_t)(((check[0]) | 32) << 16) | (uint32_t)(((check[1]) | 32) << 8) | (uint32_t)((check[2]) | 32))) {
  case ((uint32_t)((('j') | 32) << 16) | (uint32_t)((('a') | 32) << 8) | (uint32_t)(('n') | 32)):
    return 0;
  case ((uint32_t)((('f') | 32) << 16) | (uint32_t)((('e') | 32) << 8) | (uint32_t)(('b') | 32)):
    return 1;
  case ((uint32_t)((('m') | 32) << 16) | (uint32_t)((('a') | 32) << 8) | (uint32_t)(('r') | 32)):
    return 2;
  case ((uint32_t)((('a') | 32) << 16) | (uint32_t)((('p') | 32) << 8) | (uint32_t)(('r') | 32)):
    return 3;
  case ((uint32_t)((('m') | 32) << 16) | (uint32_t)((('a') | 32) << 8) | (uint32_t)(('y') | 32)):
    return 4;
  case ((uint32_t)((('j') | 32) << 16) | (uint32_t)((('u') | 32) << 8) | (uint32_t)(('n') | 32)):
    return 5;
  case ((uint32_t)((('j') | 32) << 16) | (uint32_t)((('u') | 32) << 8) | (uint32_t)(('l') | 32)):
    return 6;
  case ((uint32_t)((('a') | 32) << 16) | (uint32_t)((('u') | 32) << 8) | (uint32_t)(('g') | 32)):
    return 7;
  case ((uint32_t)((('s') | 32) << 16) | (uint32_t)((('e') | 32) << 8) | (uint32_t)(('p') | 32)):
    return 8;
  case ((uint32_t)((('o') | 32) << 16) | (uint32_t)((('c') | 32) << 8) | (uint32_t)(('t') | 32)):
    return 9;
  case ((uint32_t)((('n') | 32) << 16) | (uint32_t)((('o') | 32) << 8) | (uint32_t)(('v') | 32)):
    return 10;
  case ((uint32_t)((('d') | 32) << 16) | (uint32_t)((('e') | 32) << 8) | (uint32_t)(('c') | 32)):
    return 11;
  }
  return -1;
}

c_proto static int checktz(const char * check, size_t len);

c_fn static int checktz(const char * check, size_t len) {
  static const int16_t tzone[26] = {
    -1 * 60, -2 * 60, -3 * 60, -4 * 60, -5 * 60, -6 * 60, -7 * 60, -8 * 60,
    -9 * 60, -1, -10 * 60, -11 * 60, -12 * 60, 60, 2 * 60, 3 * 60,
    4 * 60, 5 * 60, 6 * 60, 7 * 60, 8 * 60, 9 * 60, 10 * 60, 11 * 60,
    12 * 60, 0
  };
  char first;
  if (len > 4)
    return -1;
  first = check[0];
  if (len == 1) {
    if ((first > 'Z') || (first == 'J'))
      return -1;
    return tzone[first - 'A'] * 60;
  } else
    if (len == 2) {
      if (check[1] == 'T') {
        if (first == 'N')
          return 11 * 60 * 60;
        else
          if (first == 'U')
            return 0;
      }
      return -1;
    } else
      if (len == 3) {
        uint32_t key;
        if (first > 'Y')
          return -1;
        key = (((first) << 24) | ((check[1]) << 16) | ((check[2]) << 8) | (0));
        switch (key) {
        case ((('A') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (240 + (-60)) * 60;
        case ((('A') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 240 * 60;
        case ((('B') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return (0 + (-60)) * 60;
        case ((('C') << 24) | (('A') << 16) | (('T') << 8) | ('\x00')):
          return 600 * 60;
        case ((('C') << 24) | (('C') << 16) | (('T') << 8) | ('\x00')):
          return -480 * 60;
        case ((('C') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (360 + (-60)) * 60;
        case ((('C') << 24) | (('E') << 16) | (('T') << 8) | ('\x00')):
          return -60 * 60;
        case ((('C') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 360 * 60;
        case ((('E') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (300 + (-60)) * 60;
        case ((('E') << 24) | (('E') << 16) | (('T') << 8) | ('\x00')):
          return -120 * 60;
        case ((('E') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 300 * 60;
        case ((('F') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return (-60 + (-60)) * 60;
        case ((('F') << 24) | (('W') << 16) | (('T') << 8) | ('\x00')):
          return -60 * 60;
        case ((('G') << 24) | (('M') << 16) | (('T') << 8) | ('\x00')):
          return 0;
        case ((('G') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return -600 * 60;
        case ((('H') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (600 + (-60)) * 60;
        case ((('H') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 600 * 60;
        case ((('J') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return -540 * 60;
        case ((('M') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (420 + (-60)) * 60;
        case ((('M') << 24) | (('E') << 16) | (('T') << 8) | ('\x00')):
          return -60 * 60;
        case ((('M') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 420 * 60;
        case ((('N') << 24) | (('Z') << 16) | (('T') << 8) | ('\x00')):
          return -720 * 60;
        case ((('P') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (480 + (-60)) * 60;
        case ((('P') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 480 * 60;
        case ((('U') << 24) | (('T') << 16) | (('C') << 8) | ('\x00')):
          return 0;
        case ((('W') << 24) | (('A') << 16) | (('T') << 8) | ('\x00')):
          return 60 * 60;
        case ((('W') << 24) | (('E') << 16) | (('T') << 8) | ('\x00')):
          return 0;
        case ((('Y') << 24) | (('D') << 16) | (('T') << 8) | ('\x00')):
          return (540 + (-60)) * 60;
        case ((('Y') << 24) | (('S') << 16) | (('T') << 8) | ('\x00')):
          return 540 * 60;
        }
      } else {
        uint32_t key;
        if (first > 'W')
          return -1;
        key = (((first) << 24) | ((check[1]) << 16) | ((check[2]) << 8) | (check[3]));
        switch (key) {
        case ((('A') << 24) | (('H') << 16) | (('S') << 8) | ('T')):
          return 600 * 60;
        case ((('C') << 24) | (('E') << 16) | (('S') << 8) | ('T')):
          return (-60 + (-60)) * 60;
        case ((('E') << 24) | (('A') << 16) | (('D') << 8) | ('T')):
          return (-600 + (-60)) * 60;
        case ((('E') << 24) | (('A') << 16) | (('S') << 8) | ('T')):
          return -600 * 60;
        case ((('I') << 24) | (('D') << 16) | (('L') << 8) | ('E')):
          return -720 * 60;
        case ((('I') << 24) | (('D') << 16) | (('L') << 8) | ('W')):
          return 720 * 60;
        case ((('M') << 24) | (('E') << 16) | (('S') << 8) | ('T')):
          return (-60 + (-60)) * 60;
        case ((('M') << 24) | (('E') << 16) | (('S') << 8) | ('Z')):
          return (-60 + (-60)) * 60;
        case ((('M') << 24) | (('E') << 16) | (('W') << 8) | ('T')):
          return -60 * 60;
        case ((('N') << 24) | (('Z') << 16) | (('D') << 8) | ('T')):
          return (-720 + (-60)) * 60;
        case ((('N') << 24) | (('Z') << 16) | (('S') << 8) | ('T')):
          return -720 * 60;
        case ((('W') << 24) | (('A') << 16) | (('D') << 8) | ('T')):
          return (-420 + (-60)) * 60;
        case ((('W') << 24) | (('A') << 16) | (('S') << 8) | ('T')):
          return -420 * 60;
        }
      }
  return -1;
}

c_struct when {
  int wday;
  int mon;
  int mday;
  int dsecs;
  int year;
  int tzoff;
};

c_fn static curl_off_t time2epoch(struct when * w) {
  static const int cumulative_days[12] = {
    0, 31, 59, 90, 120, 151, 181, 212,
    243, 273, 304, 334
  };
  int y = w->year - (w->mon <= 1);
  int leap_days = (y / 4) - (y / 100) + (y / 400) - 477;
  curl_off_t days = (curl_off_t)(w->year - 1970) * 365 + leap_days + cumulative_days[w->mon] + w->mday - 1;
  return (days * 86400) + w->dsecs;
}

c_fn static _Bool match_time(const char * date, struct when * w, char * * endp) {
  const unsigned char * p = (const unsigned char *)date;
  unsigned int hh;
  unsigned int mm;
  unsigned int ss = 0;
  if (!(((*p) >= '0') && ((*p) <= '9')))
    return 0;
  hh = *p++ - '0';
  if ((((*p) >= '0') && ((*p) <= '9')))
    hh = hh * 10 + (*p++ - '0');
  if ((hh >= 24) || (*p++ != ':') || !(((*p) >= '0') && ((*p) <= '9')))
    return 0;
  mm = *p++ - '0';
  if ((((*p) >= '0') && ((*p) <= '9')))
    mm = mm * 10 + (*p++ - '0');
  if (mm >= 60)
    return 0;
  if (*p == ':') {
    p++;
    if (!(((*p) >= '0') && ((*p) <= '9')))
      return 0;
    ss = *p++ - '0';
    if ((((*p) >= '0') && ((*p) <= '9')))
      ss = ss * 10 + (*p++ - '0');
    if (ss > 60)
      return 0;
  }
  w->dsecs = (hh * 3600) + (mm * 60) + ss;
  *endp = (char *)((void *)(uintptr_t)(const void *)(p));
  return 1;
}

c_fn static void initwhen(struct when * w) {
  w->wday = w->mon = w->mday = w->dsecs = w->year = w->tzoff = -1;
}

c_fn static int datestring(const char * * datep, struct when * w) {
  size_t len = 0;
  const char * p = *datep;
  while (((((p[len]) >= 'a') && ((p[len]) <= 'z')) || (((p[len]) >= 'A') && ((p[len]) <= 'Z'))) && (len < 10))
    len++;
  if (len != 10) {
    if (w->wday == -1) {
      w->wday = checkday(p, len);
      if (w->wday != -1)
        goto found;
    }
    if (w->mon == -1) {
      w->mon = checkmonth(p, len);
      if (w->mon != -1)
        goto found;
    }
    if (w->tzoff == -1) {
      w->tzoff = checktz(p, len);
      if (w->tzoff != -1)
        goto found;
    }
  }
  return (-1);
  found:
  *datep += len;
  return 0;
}

c_fn static int datenum(const char * indate, const char * * datep, struct when * w) {
  unsigned int val;
  char * end;
  const char * date = *datep;
  if ((w->dsecs == -1) && match_time(date, w, &end)) {
    date = end;
  } else {
    const char * p = date;
    unsigned int n = (unsigned int)(*p++ - '0');
    int num_digits;
    while ((((*p) >= '0') && ((*p) <= '9')) && (p - date) < 8)
      n = n * 10 + (unsigned int)(*p++ - '0');
    if ((((*p) >= '0') && ((*p) <= '9')))
      return (-1);
    num_digits = (int)(p - date);
    val = n;
    if ((num_digits == 4) && (indate < date) && (date[-1] == '+' || date[-1] == '-') && (w->tzoff == -1) && (val <= 1400)) {
      w->tzoff = ((val / 100 * 60) + (val % 100)) * 60;
      w->tzoff = date[-1] == '+' ? -w->tzoff : w->tzoff;
    } else
      if (num_digits == 8) {
        if ((w->year == -1) && (w->mon == -1) && (w->mday == -1)) {
          w->year = val / 10000;
          w->mon = ((val % 10000) / 100) - 1;
          if (w->mon > 11)
            return (-1);
          w->mday = val % 100;
        } else
          return (-1);
      } else
        if (w->mday == -1 && val > 0 && val < 32) {
          w->mday = val;
        } else
          if (w->year == -1) {
            w->year = val;
            if (w->year < 100) {
              if (w->year >= 70)
                w->year += 1900;
              else
                w->year += 2000;
            }
          } else
            return (-1);
    date = p;
  }
  *datep = date;
  return 0;
}

c_fn static _Bool datecheck(struct when * w) {
  if (w->dsecs == -1)
    w->dsecs = 0;
  if ((w->mday == -1) || (w->mon == -1) || (w->year == -1) || (w->year < 1583) || (w->mday > 31))
    return 1;
  return 0;
}

c_fn static void tzadjust(curl_off_t * tp, struct when * w) {
  if (w->tzoff != -1) {
    if ((w->tzoff > 0) && (*tp > (curl_off_t)(9223372036854775807L - w->tzoff)))
      *tp = 9223372036854775807L;
    else
      *tp += w->tzoff;
  }
}

c_fn static int mktimet(curl_off_t seconds, time_t * output) {
  *output = (time_t)seconds;
  return 0;
}

c_fn static int parsedate(const char * date, time_t * output) {
  curl_off_t seconds = 0;
  const char * indate = date;
  int part = 0;
  int rc = 0;
  struct when w;
  initwhen(&w);
  while (*date && (part < 6)) {
    while (*date && !((((*date) >= '0') && ((*date) <= '9')) || (((*date) >= 'a') && ((*date) <= 'z')) || (((*date) >= 'A') && ((*date) <= 'Z'))))
      date++;
    if (((((*date) >= 'a') && ((*date) <= 'z')) || (((*date) >= 'A') && ((*date) <= 'Z'))))
      rc = datestring(&date, &w);
    else
      if ((((*date) >= '0') && ((*date) <= '9')))
        rc = datenum(indate, &date, &w);
    if (rc)
      return rc;
    part++;
  }
  if (datecheck(&w))
    return (-1);
  seconds = time2epoch(&w);
  tzadjust(&seconds, &w);
  rc = mktimet(seconds, output);
  return rc;
}

c_fn time_t curl_getdate(const char * p, const time_t * unused) {
  time_t parsed = -1;
  int rc;
  (void)unused;
  if (!p)
    return -1;
  rc = parsedate(p, &parsed);
  if (rc == 0) {
    if (parsed == (time_t)-1)
      parsed++;
    return parsed;
  }
  return -1;
}

c_fn int Curl_getdate_capped(const char * p, time_t * tp) {
  int rc = parsedate(p, tp);
  return (rc == (-1));
}

c_tu_end sourceTU

end Curl.Lib.Parsedate
