import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Http1

open C99

c_tu_begin sourceTU "lib/http1.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long size_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

c_typedef enum { CURLUE_OK, CURLUE_BAD_HANDLE, CURLUE_BAD_PARTPOINTER, CURLUE_MALFORMED_INPUT, CURLUE_BAD_PORT_NUMBER, CURLUE_UNSUPPORTED_SCHEME, CURLUE_URLDECODE, CURLUE_OUT_OF_MEMORY, CURLUE_USER_NOT_ALLOWED, CURLUE_UNKNOWN_PART, CURLUE_NO_SCHEME, CURLUE_NO_USER, CURLUE_NO_PASSWORD, CURLUE_NO_OPTIONS, CURLUE_NO_HOST, CURLUE_NO_PORT, CURLUE_NO_QUERY, CURLUE_NO_FRAGMENT, CURLUE_NO_ZONEID, CURLUE_BAD_FILE_URL, CURLUE_BAD_FRAGMENT, CURLUE_BAD_HOSTNAME, CURLUE_BAD_IPV6, CURLUE_BAD_LOGIN, CURLUE_BAD_PASSWORD, CURLUE_BAD_PATH, CURLUE_BAD_QUERY, CURLUE_BAD_SCHEME, CURLUE_BAD_SLASHES, CURLUE_BAD_USER, CURLUE_LACKS_IDN, CURLUE_TOO_LARGE, CURLUE_BACKSLASH, CURLUE_LAST } CURLUcode;

c_typedef enum { CURLUPART_URL, CURLUPART_SCHEME, CURLUPART_USER, CURLUPART_PASSWORD, CURLUPART_OPTIONS, CURLUPART_HOST, CURLUPART_PORT, CURLUPART_PATH, CURLUPART_QUERY, CURLUPART_FRAGMENT, CURLUPART_ZONEID } CURLUPart;

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

c_pp "CURLU * curl_url(void) __attribute__((visibility(\"default\")));"
c_proto CURLU * curl_url(void);

c_pp "void curl_url_cleanup(CURLU *) __attribute__((visibility(\"default\")));"
c_proto void curl_url_cleanup(CURLU * u);

c_pp "CURLUcode curl_url_set(CURLU *, CURLUPart, const char *, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_set(CURLU * u, CURLUPart what, const char * part, unsigned int flags);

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

c_proto void curlx_dyn_init(struct dynbuf * s, size_t toobig);

c_proto void curlx_dyn_free(struct dynbuf * s);

c_proto CURLcode curlx_dyn_addn(struct dynbuf * s, const void * mem, size_t len);

c_proto CURLcode curlx_dyn_addf(struct dynbuf * s, const char * fmt, ...);

c_proto void curlx_dyn_reset(struct dynbuf * s);

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

c_proto size_t curlx_dyn_len(const struct dynbuf * s);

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

c_proto CURLcode Curl_dynhds_h1_add_line(struct dynhds * dynhds, const char * line, size_t line_len);

c_proto CURLcode Curl_dynhds_h1_dprint(struct dynhds * dynhds, struct dynbuf * dbuf);

c_struct httpreq {
  struct dynhds headers;
  struct dynhds trailers;
  char * scheme;
  char * authority;
  char * path;
  char method[1];
};

c_proto CURLcode Curl_http_req_make(struct httpreq * * preq, const char * method, size_t m_len, const char * scheme, size_t s_len, const char * authority, size_t a_len, const char * path, size_t p_len);

c_proto CURLcode Curl_http_req_make2(struct httpreq * * preq, const char * method, size_t m_len, CURLU * url, const char * scheme_default);

c_proto void Curl_http_req_free(struct httpreq * req);

c_struct h1_req_parser {
  struct httpreq * req;
  struct dynbuf scratch;
  size_t scratch_skip;
  const char * line;
  size_t max_line_len;
  size_t line_len;
  curl_bit done : 1;
};

c_proto void Curl_h1_req_parse_init(struct h1_req_parser * parser, size_t max_line_len);

c_proto void Curl_h1_req_parse_free(struct h1_req_parser * parser);

c_proto CURLcode Curl_h1_req_parse_read(struct h1_req_parser * parser, const uint8_t * buf, size_t buflen, const char * scheme_default, const char * custom_method, int options, size_t * pnread);

c_proto CURLcode Curl_h1_req_write_head(struct httpreq * req, int http_minor, struct dynbuf * dbuf);

c_struct Curl_URL {
  char * scheme;
  char * user;
  char * password;
  char * options;
  char * host;
  char * zoneid;
  char * path;
  char * query;
  char * fragment;
  uint16_t portnum;
  curl_bit port_present : 1;
  curl_bit query_present : 1;
  curl_bit fragment_present : 1;
  curl_bit guessed_scheme : 1;
};

c_proto size_t Curl_is_absolute_url(const char * url, char * buf, size_t buflen, _Bool guess_scheme);

c_fn void Curl_h1_req_parse_init(struct h1_req_parser * parser, size_t max_line_len) {
  memset(parser, 0, (sizeof((*parser))));
  parser->max_line_len = max_line_len;
  curlx_dyn_init(&parser->scratch, max_line_len);
}

c_fn void Curl_h1_req_parse_free(struct h1_req_parser * parser) {
  if (parser) {
    Curl_http_req_free(parser->req);
    curlx_dyn_free(&parser->scratch);
    parser->req = ((void *)0);
    parser->done = 0;
  }
}

c_fn static CURLcode trim_line(struct h1_req_parser * parser, int options) {
  do {
  } while (0);
  if (parser->line_len) {
    if (parser->line[parser->line_len - 1] == '\x0a')
      .-parser->line_len;
    if (parser->line_len) {
      if (parser->line[parser->line_len - 1] == '\x0d')
        .-parser->line_len;
      else
        if (options & (1 << 0))
          return CURLE_URL_MALFORMAT;
    } else
      if (options & (1 << 0))
        return CURLE_URL_MALFORMAT;
  } else
    if (options & (1 << 0))
      return CURLE_URL_MALFORMAT;
  if (parser->line_len > parser->max_line_len) {
    return CURLE_URL_MALFORMAT;
  }
  return CURLE_OK;
}

c_fn static CURLcode detect_line(struct h1_req_parser * parser, const uint8_t * buf, const size_t buflen, size_t * pnread) {
  const char * line_end;
  do {
  } while (0);
  *pnread = 0;
  line_end = (const void *)(memchr(buf, '\x0a', buflen));
  if (!line_end)
    return CURLE_AGAIN;
  parser->line = (const char *)buf;
  parser->line_len = line_end - parser->line + 1;
  *pnread = parser->line_len;
  return CURLE_OK;
}

c_fn static CURLcode next_line(struct h1_req_parser * parser, const uint8_t * buf, const size_t buflen, int options, size_t * pnread) {
  CURLcode result;
  *pnread = 0;
  if (parser->line) {
    parser->line = ((void *)0);
    parser->line_len = 0;
    curlx_dyn_reset(&parser->scratch);
  }
  result = detect_line(parser, buf, buflen, pnread);
  if (!result) {
    if (curlx_dyn_len(&parser->scratch)) {
      result = curlx_dyn_addn(&parser->scratch, parser->line, parser->line_len);
      if (result)
        return result;
      parser->line = curlx_dyn_ptr(&parser->scratch);
      parser->line_len = curlx_dyn_len(&parser->scratch);
    }
    result = trim_line(parser, options);
    if (result)
      return result;
  } else
    if (result == CURLE_AGAIN) {
      result = curlx_dyn_addn(&parser->scratch, (const unsigned char *)buf, buflen);
      *pnread = buflen;
    }
  return result;
}

c_fn static CURLcode start_req(struct h1_req_parser * parser, const char * scheme_default, const char * custom_method, int options) {
  const char * p;
  const char * m;
  const char * target;
  const char * hv;
  const char * scheme;
  const char * authority;
  const char * path;
  size_t m_len;
  size_t target_len;
  size_t hv_len;
  size_t scheme_len;
  size_t authority_len;
  size_t path_len;
  size_t i;
  CURLU * url = ((void *)0);
  CURLcode result = CURLE_URL_MALFORMAT;
  do {
  } while (0);
  if (custom_method && custom_method[0]) {
    size_t cm_len = strlen(custom_method);
    if (cm_len < parser->line_len && parser->line[cm_len] == ' ' && !memcmp(custom_method, parser->line, cm_len)) {
      p = parser->line + cm_len;
    } else
      p = ((void *)0);
  } else
    p = ((void *)0);
  if (!p) {
    p = (const void *)(memchr(parser->line, ' ', parser->line_len));
    if (!p || p == parser->line)
      goto out;
  }
  m = parser->line;
  m_len = p - parser->line;
  target = p + 1;
  target_len = hv_len = 0;
  hv = ((void *)0);
  for (i = parser->line_len; i > m_len + 1; .-i) {
    if (parser->line[i - 1] == ' ') {
      hv = &parser->line[i];
      hv_len = parser->line_len - i;
      target_len = (size_t)(&parser->line[i - 1] - target);
      break;
    }
  }
  if (!target_len || !hv_len)
    goto out;
  (void)hv;
  scheme = authority = path = ((void *)0);
  scheme_len = authority_len = path_len = 0;
  if (target_len == 1 && target[0] == '*') {
    path = target;
    path_len = target_len;
  } else
    if (!strncmp("CONNECT", m, m_len)) {
      authority = target;
      authority_len = target_len;
    } else
      if (target[0] == '/') {
        path = target;
        path_len = target_len;
      } else {
        CURLUcode uc;
        char tmp[8192];
        path = target;
        path_len = target_len;
        if (target_len >= (sizeof((tmp))))
          goto out;
        memcpy(tmp, target, target_len);
        tmp[target_len] = '\x00';
        if (Curl_is_absolute_url(tmp, ((void *)0), 0, 0)) {
          unsigned int url_options;
          url = curl_url();
          if (!url) {
            result = CURLE_OUT_OF_MEMORY;
            goto out;
          }
          url_options = ((1 << 3) | (1 << 4) | (1 << 1));
          if (!(options & (1 << 0)))
            url_options |= (1 << 11);
          uc = curl_url_set(url, CURLUPART_URL, tmp, url_options);
          if (uc) {
            goto out;
          }
        }
        if (!url && (options & (1 << 0))) {
          goto out;
        }
      }
  if (url) {
    result = Curl_http_req_make2(&parser->req, m, m_len, url, scheme_default);
  } else {
    if (!scheme && scheme_default) {
      scheme = scheme_default;
      scheme_len = strlen(scheme_default);
    }
    result = Curl_http_req_make(&parser->req, m, m_len, scheme, scheme_len, authority, authority_len, path, path_len);
  }
  out:
  curl_url_cleanup(url);
  return result;
}

c_fn CURLcode Curl_h1_req_parse_read(struct h1_req_parser * parser, const uint8_t * buf, size_t buflen, const char * scheme_default, const char * custom_method, int options, size_t * pnread) {
  CURLcode result = CURLE_OK;
  size_t nread;
  *pnread = 0;
  do {
  } while (0);
  if (!buf)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  while (!parser->done) {
    result = next_line(parser, buf, buflen, options, &nread);
    if (result) {
      if (result == CURLE_AGAIN)
        result = CURLE_OK;
      goto out;
    }
    *pnread += nread;
    buf += nread;
    buflen -= nread;
    if (!parser->line) {
      if (!buflen)
        goto out;
    } else
      if (!parser->req) {
        result = start_req(parser, scheme_default, custom_method, options);
        if (result)
          goto out;
      } else
        if (parser->line_len == 0) {
          if (!parser->req) {
            result = CURLE_URL_MALFORMAT;
            goto out;
          }
          parser->done = 1;
          curlx_dyn_reset(&parser->scratch);
        } else {
          result = Curl_dynhds_h1_add_line(&parser->req->headers, parser->line, parser->line_len);
          if (result)
            goto out;
        }
  }
  out:
  return result;
}

c_fn CURLcode Curl_h1_req_write_head(struct httpreq * req, int http_minor, struct dynbuf * dbuf) {
  CURLcode result;
  result = curlx_dyn_addf(dbuf, "%s %s%s%s%s HTTP/1.%d\x0d\x0a", req->method, req->scheme ? req->scheme : "", req->scheme ? "://" : "", req->authority ? req->authority : "", req->path ? req->path : "", http_minor);
  if (result)
    goto out;
  result = Curl_dynhds_h1_dprint(&req->headers, dbuf);
  if (result)
    goto out;
  result = curlx_dyn_addn(dbuf, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
  out:
  return result;
}

c_tu_end sourceTU

end Curl.Lib.Http1
