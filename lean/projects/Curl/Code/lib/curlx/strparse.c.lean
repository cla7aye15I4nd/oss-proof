import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.LibCurlx.Strparse

open C99

c_tu_begin sourceTU "lib/curlx/strparse.c"


c_typedef unsigned long size_t;

c_typedef long curl_off_t;

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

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

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_proto void curlx_str_init(struct Curl_str * out);

c_proto void curlx_str_assign(struct Curl_str * out, const char * str, size_t len);

c_proto void curlx_str_trim(struct Curl_str * out, size_t len);

c_proto int curlx_str_word(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_until(const char * * linep, struct Curl_str * out, const size_t max, char delim);

c_proto int curlx_str_untilnl(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_quotedword(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_single(const char * * linep, char byte);

c_proto int curlx_str_singlespace(const char * * linep);

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_numblanks(const char * * str, curl_off_t * num);

c_proto int curlx_str_hex(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_octal(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_newline(const char * * linep);

c_proto int curlx_str_casecompare(struct Curl_str * str, const char * check);

c_proto int curlx_str_casecompare2(struct Curl_str * str, const char * check, size_t clen);

c_proto int curlx_str_cmp(struct Curl_str * str, const char * check);

c_proto int curlx_str_nudge(struct Curl_str * str, size_t num);

c_proto int curlx_str_cspn(const char * * linep, struct Curl_str * out, const char * reject);

c_proto void curlx_str_trimblanks(struct Curl_str * out);

c_proto void curlx_str_passblanks(const char * * linep);

c_global extern const unsigned char curlx_hexasciitable[];

c_fn void curlx_str_init(struct Curl_str * out) {
  out->str = ((void *)0);
  out->len = 0;
}

c_fn void curlx_str_assign(struct Curl_str * out, const char * str, size_t len) {
  out->str = str;
  out->len = len;
}

c_fn void curlx_str_trim(struct Curl_str * out, size_t len) {
  do {
  } while (0);
  do {
  } while (0);
  out->len -= len;
}

c_fn int curlx_str_until(const char * * linep, struct Curl_str * out, const size_t max, char delim) {
  const char * s;
  size_t len = 0;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  s = *linep;
  curlx_str_init(out);
  while (*s && (*s != delim)) {
    s++;
    if (++len > max) {
      return 1;
    }
  }
  if (!len)
    return 2;
  out->str = *linep;
  out->len = len;
  *linep = s;
  return 0;
}

c_fn int curlx_str_word(const char * * linep, struct Curl_str * out, const size_t max) {
  return curlx_str_until(linep, out, max, ' ');
}

c_fn int curlx_str_untilnl(const char * * linep, struct Curl_str * out, const size_t max) {
  const char * s = *linep;
  size_t len = 0;
  do {
  } while (0);
  curlx_str_init(out);
  while (*s && !(((*s) == '\x0a') || (*s) == '\x0d')) {
    s++;
    if (++len > max)
      return 1;
  }
  if (!len)
    return 2;
  out->str = *linep;
  out->len = len;
  *linep = s;
  return 0;
}

c_fn int curlx_str_quotedword(const char * * linep, struct Curl_str * out, const size_t max) {
  const char * s = *linep;
  size_t len = 0;
  do {
  } while (0);
  curlx_str_init(out);
  if (*s != '"')
    return 3;
  s++;
  while (*s && (*s != '"')) {
    if (*s == '\x5c' && s[1]) {
      s++;
      if (++len > max)
        return 1;
    }
    s++;
    if (++len > max)
      return 1;
  }
  if (*s != '"')
    return 4;
  out->str = (*linep) + 1;
  out->len = len;
  *linep = s + 1;
  return 0;
}

c_fn int curlx_str_single(const char * * linep, char byte) {
  do {
  } while (0);
  if (**linep != byte)
    return 5;
  (*linep)++;
  return 0;
}

c_fn int curlx_str_singlespace(const char * * linep) {
  return curlx_str_single(linep, ' ');
}

c_global const unsigned char curlx_hexasciitable[55] = {
  16, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 0, 0, 0, 0, 0, 0,
  0, 10, 11, 12, 13, 14, 15, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 10, 11, 12, 13, 14, 15
};

c_fn static int str_num_base(const char * * linep, curl_off_t * nump, curl_off_t max, int base) {
  curl_off_t num = 0;
  const char * p;
  int m = (base == 10) ? '9' : (base == 16) ? 'f' : '7';
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  *nump = 0;
  p = *linep;
  if (!(((*p) >= '0') && ((*p) <= (m)) && curlx_hexasciitable[(*p) - '0']))
    return 8;
  if (max < base) {
    do {
      int n = (unsigned char)(curlx_hexasciitable[(*p++) - '0'] & 15);
      num = (num * base) + n;
      if (num > max)
        return 7;
    } while ((((*p) >= '0') && ((*p) <= (m)) && curlx_hexasciitable[(*p) - '0']));
  } else {
    curl_off_t cutoff = (max - (base - 1)) / base;
    while ((((*p) >= '0') && ((*p) <= (m)) && curlx_hexasciitable[(*p) - '0'])) {
      if (num <= cutoff)
        num = (num * base) + (unsigned char)(curlx_hexasciitable[(*p++) - '0'] & 15);
      else {
        int n = (unsigned char)(curlx_hexasciitable[(*p++) - '0'] & 15);
        if (num > ((max - n) / base))
          return 7;
        num = (num * base) + n;
      }
    }
  }
  *nump = num;
  *linep = p;
  return 0;
}

c_fn int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max) {
  return str_num_base(linep, nump, max, 10);
}

c_fn int curlx_str_hex(const char * * linep, curl_off_t * nump, curl_off_t max) {
  return str_num_base(linep, nump, max, 16);
}

c_fn int curlx_str_octal(const char * * linep, curl_off_t * nump, curl_off_t max) {
  return str_num_base(linep, nump, max, 8);
}

c_fn int curlx_str_numblanks(const char * * str, curl_off_t * num) {
  curlx_str_passblanks(str);
  return curlx_str_number(str, num, 9223372036854775807L);
}

c_fn int curlx_str_newline(const char * * linep) {
  do {
  } while (0);
  if ((((**linep) == '\x0a') || (**linep) == '\x0d')) {
    (*linep)++;
    return 0;
  }
  return 6;
}

c_fn int curlx_str_casecompare2(struct Curl_str * str, const char * check, size_t clen) {
  return (str->len == clen) && curl_strnequal(str->str, check, clen);
}

c_fn int curlx_str_casecompare(struct Curl_str * str, const char * check) {
  return curlx_str_casecompare2(str, check, check ? strlen(check) : 0);
}

c_fn int curlx_str_cmp(struct Curl_str * str, const char * check) {
  if (check) {
    size_t clen = strlen(check);
    return ((str->len == clen) && !strncmp(str->str, check, clen));
  }
  return !!str->len;
}

c_fn int curlx_str_nudge(struct Curl_str * str, size_t num) {
  if (num <= str->len) {
    str->str += num;
    str->len -= num;
    return 0;
  }
  return 7;
}

c_fn int curlx_str_cspn(const char * * linep, struct Curl_str * out, const char * reject) {
  const char * s = *linep;
  size_t len;
  do {
  } while (0);
  len = strcspn(s, reject);
  if (len) {
    out->str = s;
    out->len = len;
    *linep = &s[len];
    return 0;
  }
  curlx_str_init(out);
  return 2;
}

c_fn void curlx_str_trimblanks(struct Curl_str * out) {
  while (out->len && (((*out->str) == ' ') || ((*out->str) == '\x09'))) {
    out->str++;
    out->len.-;
  }
  while (out->len && (((out->str[out->len - 1]) == ' ') || ((out->str[out->len - 1]) == '\x09')))
    out->len.-;
}

c_fn void curlx_str_passblanks(const char * * linep) {
  while ((((**linep) == ' ') || ((**linep) == '\x09')))
    (*linep)++;
}

c_tu_end sourceTU

end Curl.LibCurlx.Strparse
