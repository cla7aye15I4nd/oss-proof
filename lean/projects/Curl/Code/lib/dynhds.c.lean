import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Dynhds

open C99

c_tu_begin sourceTU "lib/dynhds.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long size_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_calloc_callback Curl_ccalloc;

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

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

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

c_proto CURLcode curlx_dyn_addn(struct dynbuf * s, const void * mem, size_t len);

c_fwd struct Curl_str;

c_struct dynhds_entry {
  char * name;
  char * value;
  uint32_t namelen;
  uint32_t valuelen;
};

c_struct dynhds {
  struct dynhds_entry * * hds;
  uint32_t hds_len;
  uint32_t hds_allc;
  uint32_t max_entries;
  uint32_t strs_len;
  uint32_t max_strs_size;
  uint8_t opts;
};

c_proto void Curl_dynhds_init(struct dynhds * dynhds, uint32_t max_entries, uint32_t max_strs_size);

c_proto void Curl_dynhds_cleanup(struct dynhds * dynhds);

c_proto void Curl_dynhds_reset(struct dynhds * dynhds);

c_proto uint32_t Curl_dynhds_count(struct dynhds * dynhds);

c_proto void Curl_dynhds_set_opts(struct dynhds * dynhds, uint8_t opts);

c_proto struct dynhds_entry * Curl_dynhds_getn(struct dynhds * dynhds, uint32_t n);

c_proto struct dynhds_entry * Curl_dynhds_get(struct dynhds * dynhds, const char * name, size_t namelen);

c_proto struct dynhds_entry * Curl_dynhds_cget(struct dynhds * dynhds, const char * name);

c_proto CURLcode Curl_dynhds_add(struct dynhds * dynhds, const char * name, size_t namelen, const char * value, size_t valuelen);

c_proto CURLcode Curl_dynhds_cadd(struct dynhds * dynhds, const char * name, const char * value);

c_proto CURLcode Curl_dynhds_h1_cadd_line(struct dynhds * dynhds, const char * line);

c_proto CURLcode Curl_dynhds_h1_add_line(struct dynhds * dynhds, const char * line, size_t line_len);

c_proto CURLcode Curl_dynhds_h1_dprint(struct dynhds * dynhds, struct dynbuf * dbuf);

c_typedef_fn CURLcode Curl_dynhds_hd_cb(void *, struct Curl_str *, struct Curl_str *, const char *);

c_proto CURLcode Curl_dynhds_add_slist(struct dynhds * dynhds, struct curl_slist * headers, Curl_dynhds_hd_cb * hd_cb, void * user_data);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto void Curl_strntolower(char * dest, const char * src, size_t n);

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_proto int curlx_str_until(const char * * linep, struct Curl_str * out, const size_t max, char delim);

c_proto int curlx_str_untilnl(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_single(const char * * linep, char byte);

c_proto void curlx_str_trimblanks(struct Curl_str * out);

c_fn static struct dynhds_entry * entry_new(const char * name, uint32_t namelen, const char * value, uint32_t valuelen, uint8_t opts) {
  struct dynhds_entry * e;
  char * p;
  if (((18446744073709551615UL) - namelen - valuelen) < ((sizeof((*e))) + 2))
    return ((void *)0);
  e = Curl_ccalloc(1, (sizeof((*e))) + namelen + valuelen + 2);
  if (!e)
    return ((void *)0);
  e->name = p = (char *)e + (sizeof((*e)));
  memcpy(p, name, namelen);
  e->namelen = namelen;
  e->value = p += namelen + 1;
  if (valuelen) {
    memcpy(p, value, valuelen);
    e->valuelen = valuelen;
  }
  if (opts & (1U << 0))
    Curl_strntolower(e->name, e->name, e->namelen);
  return e;
}

c_fn static void entry_free(struct dynhds_entry * e) {
  Curl_cfree(e);
}

c_fn void Curl_dynhds_init(struct dynhds * dynhds, uint32_t max_entries, uint32_t max_strs_size) {
  do {
  } while (0);
  dynhds->hds = ((void *)0);
  dynhds->hds_len = dynhds->hds_allc = dynhds->strs_len = 0;
  dynhds->max_entries = max_entries ? max_entries : (4294967295U);
  dynhds->max_strs_size = max_strs_size ? max_strs_size : (4294967295U);
  dynhds->opts = 0;
}

c_fn void Curl_dynhds_reset(struct dynhds * dynhds) {
  do {
  } while (0);
  if (dynhds->hds_len) {
    size_t i;
    do {
    } while (0);
    for (i = 0; i < dynhds->hds_len; ++i) {
      entry_free(dynhds->hds[i]);
      dynhds->hds[i] = ((void *)0);
    }
  }
  dynhds->hds_len = dynhds->strs_len = 0;
}

c_fn void Curl_dynhds_cleanup(struct dynhds * dynhds) {
  do {
  } while (0);
  Curl_dynhds_reset(dynhds);
  do {
    Curl_cfree(dynhds->hds);
    (dynhds->hds) = ((void *)0);
  } while (0);
  dynhds->hds_allc = 0;
}

c_fn uint32_t Curl_dynhds_count(struct dynhds * dynhds) {
  return dynhds->hds_len;
}

c_fn void Curl_dynhds_set_opts(struct dynhds * dynhds, uint8_t opts) {
  dynhds->opts = opts;
}

c_fn struct dynhds_entry * Curl_dynhds_getn(struct dynhds * dynhds, uint32_t n) {
  do {
  } while (0);
  return (n < dynhds->hds_len) ? dynhds->hds[n] : ((void *)0);
}

c_fn struct dynhds_entry * Curl_dynhds_get(struct dynhds * dynhds, const char * name, size_t namelen) {
  size_t i;
  for (i = 0; i < dynhds->hds_len; ++i) {
    if (dynhds->hds[i]->namelen == namelen && curl_strnequal(dynhds->hds[i]->name, name, namelen)) {
      return dynhds->hds[i];
    }
  }
  return ((void *)0);
}

c_fn struct dynhds_entry * Curl_dynhds_cget(struct dynhds * dynhds, const char * name) {
  return Curl_dynhds_get(dynhds, name, strlen(name));
}

c_fn CURLcode Curl_dynhds_add(struct dynhds * dynhds, const char * name, size_t namelen, const char * value, size_t valuelen) {
  struct dynhds_entry * entry = ((void *)0);
  CURLcode result = CURLE_OUT_OF_MEMORY;
  uint32_t nlen;
  uint32_t vlen;
  if (!dynhds || !name || !namelen || (!value && valuelen)) {
    do {
    } while (0);
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  if ((namelen > (4294967295U)) || (valuelen > (4294967295U)))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  nlen = (uint32_t)namelen;
  vlen = (uint32_t)valuelen;
  if ((dynhds->hds_len >= dynhds->max_entries) || (dynhds->max_strs_size - dynhds->strs_len < nlen) || (dynhds->max_strs_size - dynhds->strs_len - nlen < vlen))
    return CURLE_OUT_OF_MEMORY;
  entry = entry_new(name, nlen, value, vlen, dynhds->opts);
  if (!entry)
    goto out;
  if ((dynhds->hds_allc - dynhds->hds_len) < 1) {
    struct dynhds_entry * * nhds;
    uint32_t nhds_allc;
    if (dynhds->hds_allc) {
      uint32_t max_grow = ((dynhds->max_entries - dynhds->hds_allc) < (512) ? (dynhds->max_entries - dynhds->hds_allc) : (512));
      nhds_allc = dynhds->hds_allc + ((dynhds->hds_allc) < (max_grow) ? (dynhds->hds_allc) : (max_grow));
    } else
      nhds_allc = 16;
    nhds = Curl_ccalloc(nhds_allc, (sizeof(struct dynhds_entry *)));
    if (!nhds)
      goto out;
    if (dynhds->hds) {
      memcpy(nhds, dynhds->hds, dynhds->hds_len * (sizeof(struct dynhds_entry *)));
      do {
        Curl_cfree(dynhds->hds);
        (dynhds->hds) = ((void *)0);
      } while (0);
    }
    dynhds->hds = nhds;
    dynhds->hds_allc = nhds_allc;
  }
  dynhds->hds[dynhds->hds_len++] = entry;
  entry = ((void *)0);
  dynhds->strs_len += nlen + vlen;
  result = CURLE_OK;
  out:
  if (entry)
    entry_free(entry);
  return result;
}

c_fn CURLcode Curl_dynhds_cadd(struct dynhds * dynhds, const char * name, const char * value) {
  if (!name)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  return Curl_dynhds_add(dynhds, name, strlen(name), value, value ? strlen(value) : 0);
}

c_fn CURLcode Curl_dynhds_h1_add_line(struct dynhds * dynhds, const char * line, size_t line_len) {
  const char * p;
  const char * name;
  size_t namelen;
  const char * value;
  size_t valuelen;
  size_t i;
  if (!line || !line_len)
    return CURLE_OK;
  p = (const void *)(memchr(line, ':', line_len));
  if (!p || p == line)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  name = line;
  namelen = p - line;
  p++;
  for (i = namelen + 1; i < line_len; ++i, ++p) {
    if (!(((*p) == ' ') || ((*p) == '\x09')))
      break;
  }
  value = p;
  valuelen = line_len - i;
  p = (const void *)(memchr(value, '\x0d', valuelen));
  if (!p)
    p = (const void *)(memchr(value, '\x0a', valuelen));
  if (p)
    valuelen = (size_t)(p - value);
  return Curl_dynhds_add(dynhds, name, namelen, value, valuelen);
}

c_fn CURLcode Curl_dynhds_h1_cadd_line(struct dynhds * dynhds, const char * line) {
  return Curl_dynhds_h1_add_line(dynhds, line, line ? strlen(line) : 0);
}

c_fn CURLcode Curl_dynhds_h1_dprint(struct dynhds * dynhds, struct dynbuf * dbuf) {
  CURLcode result = CURLE_OK;
  size_t i;
  if (!dynhds->hds_len)
    return result;
  for (i = 0; i < dynhds->hds_len; ++i) {
    result = curlx_dyn_addn(dbuf, dynhds->hds[i]->name, dynhds->hds[i]->namelen);
    if (!result)
      result = curlx_dyn_addn(dbuf, ": ", ((sizeof((": "))) - 1));
    if (!result)
      result = curlx_dyn_addn(dbuf, dynhds->hds[i]->value, dynhds->hds[i]->valuelen);
    if (!result)
      result = curlx_dyn_addn(dbuf, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
    if (result)
      break;
  }
  return result;
}

c_fn CURLcode Curl_dynhds_add_slist(struct dynhds * dynhds, struct curl_slist * headers, Curl_dynhds_hd_cb * hd_cb, void * user_data) {
  CURLcode result;
  for (; headers; headers = headers->next) {
    struct Curl_str name;
    struct Curl_str value;
    const char * ptr = headers->data;
    size_t hlen = strlen(headers->data);
    value.str = ((void *)0);
    value.len = 0;
    if (!curlx_str_until(&ptr, &name, hlen, ';') && !curlx_str_single(&ptr, ';') && !curlx_str_single(&ptr, '\x00') && !(const void *)(memchr(((&name)->str), ':', ((&name)->len)))) {
      value.str = "";
      value.len = 0;
    } else {
      ptr = headers->data;
      if (!curlx_str_until(&ptr, &name, hlen, ':') && !curlx_str_single(&ptr, ':')) {
        curlx_str_untilnl(&ptr, &value, hlen);
        curlx_str_trimblanks(&value);
        if (!((&value)->len))
          continue;
      } else
        continue;
    }
    do {
    } while (0);
    curlx_str_trimblanks(&name);
    if (!((&name)->len))
      continue;
    if (hd_cb) {
      result = hd_cb(user_data, &name, &value, headers->data);
      if (result == CURLE_AGAIN)
        continue;
      else
        if (result)
          return result;
    }
    if (dynhds) {
      result = Curl_dynhds_add(dynhds, ((&name)->str), ((&name)->len), ((&value)->str), ((&value)->len));
      if (result)
        return result;
    }
  }
  return CURLE_OK;
}

c_tu_end sourceTU

end Curl.Lib.Dynhds
