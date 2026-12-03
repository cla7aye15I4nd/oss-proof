import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Urlapi

open C99

c_tu_begin sourceTU "lib/urlapi.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_typedef __int64_t int64_t;

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef socklen_t curl_socklen_t;

c_typedef long curl_off_t;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern void * memrchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memrchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_typedef void (*curl_free_callback)(void *);

c_typedef char * (*curl_strdup_callback)(const char *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_strdup_callback Curl_cstrdup;

c_global extern curl_calloc_callback Curl_ccalloc;

c_typedef void CURL;

c_typedef int curl_socket_t;

c_typedef enum { CURLSSLBACKEND_NONE = 0, CURLSSLBACKEND_OPENSSL = 1, CURLSSLBACKEND_GNUTLS = 2, CURLSSLBACKEND_NSS = 3, CURLSSLBACKEND_OBSOLETE4 = 4, CURLSSLBACKEND_GSKIT = 5, CURLSSLBACKEND_POLARSSL = 6, CURLSSLBACKEND_WOLFSSL = 7, CURLSSLBACKEND_SCHANNEL = 8, CURLSSLBACKEND_SECURETRANSPORT = 9, CURLSSLBACKEND_AXTLS = 10, CURLSSLBACKEND_MBEDTLS = 11, CURLSSLBACKEND_MESALINK = 12, CURLSSLBACKEND_BEARSSL = 13, CURLSSLBACKEND_RUSTLS = 14 } curl_sslbackend;

c_fwd struct curl_slist;

c_struct curl_httppost {
  struct curl_httppost * next;
  char * name;
  long namelength;
  char * contents;
  long contentslength;
  char * buffer;
  long bufferlength;
  char * contenttype;
  struct curl_slist * contentheader;
  struct curl_httppost * more;
  long flags;
  char * showfilename;
  void * userp;
  curl_off_t contentlen;
};

c_typedef int (*curl_progress_callback)(void *, double, double, double, double);

c_typedef int (*curl_xferinfo_callback)(void *, curl_off_t, curl_off_t, curl_off_t, curl_off_t);

c_typedef size_t (*curl_write_callback)(char *, size_t, size_t, void *);

c_typedef int (*curl_resolver_start_callback)(void *, void *, void *);

c_typedef long (*curl_chunk_bgn_callback)(const void *, void *, int);

c_typedef long (*curl_chunk_end_callback)(void *);

c_typedef int (*curl_fnmatch_callback)(void *, const char *, const char *);

c_typedef int (*curl_seek_callback)(void *, curl_off_t, int);

c_typedef size_t (*curl_read_callback)(char *, size_t, size_t, void *);

c_typedef int (*curl_trailer_callback)(struct curl_slist * *, void *);

c_typedef enum { CURLSOCKTYPE_IPCXN, CURLSOCKTYPE_ACCEPT, CURLSOCKTYPE_LAST } curlsocktype;

c_typedef int (*curl_sockopt_callback)(void *, curl_socket_t, curlsocktype);

c_struct curl_sockaddr {
  int family;
  int socktype;
  int protocol;
  unsigned int addrlen;
  struct sockaddr addr;
};

c_typedef curl_socket_t (*curl_opensocket_callback)(void *, curlsocktype, struct curl_sockaddr *);

c_typedef int (*curl_closesocket_callback)(void *, curl_socket_t);

c_typedef enum { CURLIOE_OK, CURLIOE_UNKNOWNCMD, CURLIOE_FAILRESTART, CURLIOE_LAST } curlioerr;

c_typedef curlioerr (*curl_ioctl_callback)(CURL *, int, void *);

c_typedef enum { CURLINFO_TEXT = 0, CURLINFO_HEADER_IN, CURLINFO_HEADER_OUT, CURLINFO_DATA_IN, CURLINFO_DATA_OUT, CURLINFO_SSL_DATA_IN, CURLINFO_SSL_DATA_OUT, CURLINFO_END } curl_infotype;

c_typedef int (*curl_debug_callback)(CURL *, curl_infotype, char *, size_t, void *);

c_typedef int (*curl_prereq_callback)(void *, char *, char *, int, int);

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

c_typedef CURLcode (*curl_ssl_ctx_callback)(CURL *, void *, void *);

c_struct curl_hstsentry {
  char * name;
  size_t namelen;
  unsigned int includeSubDomains : 1;
  char expire[18];
};

c_struct curl_index {
  size_t index;
  size_t total;
};

c_typedef enum { CURLSTS_OK, CURLSTS_DONE, CURLSTS_FAIL } CURLSTScode;

c_typedef CURLSTScode (*curl_hstsread_callback)(CURL *, struct curl_hstsentry *, void *);

c_typedef CURLSTScode (*curl_hstswrite_callback)(CURL *, struct curl_hstsentry *, struct curl_index *, void *);

c_pp "int curl_strequal(const char *, const char *) __attribute__((visibility(\"default\")));"
c_proto int curl_strequal(const char * s1, const char * s2);

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "char * curl_easy_escape(CURL *, const char *, int) __attribute__((visibility(\"default\")));"
c_proto char * curl_easy_escape(CURL * curl, const char * string, int length);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

c_struct curl_certinfo {
  int num_of_certs;
  struct curl_slist * * certinfo;
};

c_struct curl_tlssessioninfo {
  curl_sslbackend backend;
  void * internals;
};

c_struct curl_blob {
  void * data;
  size_t len;
  unsigned int flags;
};

c_typedef void CURLM;

c_typedef enum { CURLM_CALL_MULTI_PERFORM = -1, CURLM_OK, CURLM_BAD_HANDLE, CURLM_BAD_EASY_HANDLE, CURLM_OUT_OF_MEMORY, CURLM_INTERNAL_ERROR, CURLM_BAD_SOCKET, CURLM_UNKNOWN_OPTION, CURLM_ADDED_ALREADY, CURLM_RECURSIVE_API_CALL, CURLM_WAKEUP_FAILURE, CURLM_BAD_FUNCTION_ARGUMENT, CURLM_ABORTED_BY_CALLBACK, CURLM_UNRECOVERABLE_POLL, CURLM_LAST } CURLMcode;

c_typedef enum { CURLMSG_NONE, CURLMSG_DONE, CURLMSG_LAST } CURLMSG;

c_struct CURLMsg {
  CURLMSG msg;
  CURL * easy_handle;
  union {
    void * whatever;
    CURLcode result;
  } data;
};

c_typedef int (*curl_socket_callback)(CURL *, curl_socket_t, int, void *, void *);

c_typedef int (*curl_multi_timer_callback)(CURLM *, long, void *);

c_fwd struct curl_pushheaders;

c_typedef int (*curl_push_callback)(CURL *, CURL *, size_t, struct curl_pushheaders *, void *);

c_typedef void (*curl_notify_callback)(CURLM *, unsigned int, CURL *, void *);

c_typedef enum { CURLUE_OK, CURLUE_BAD_HANDLE, CURLUE_BAD_PARTPOINTER, CURLUE_MALFORMED_INPUT, CURLUE_BAD_PORT_NUMBER, CURLUE_UNSUPPORTED_SCHEME, CURLUE_URLDECODE, CURLUE_OUT_OF_MEMORY, CURLUE_USER_NOT_ALLOWED, CURLUE_UNKNOWN_PART, CURLUE_NO_SCHEME, CURLUE_NO_USER, CURLUE_NO_PASSWORD, CURLUE_NO_OPTIONS, CURLUE_NO_HOST, CURLUE_NO_PORT, CURLUE_NO_QUERY, CURLUE_NO_FRAGMENT, CURLUE_NO_ZONEID, CURLUE_BAD_FILE_URL, CURLUE_BAD_FRAGMENT, CURLUE_BAD_HOSTNAME, CURLUE_BAD_IPV6, CURLUE_BAD_LOGIN, CURLUE_BAD_PASSWORD, CURLUE_BAD_PATH, CURLUE_BAD_QUERY, CURLUE_BAD_SCHEME, CURLUE_BAD_SLASHES, CURLUE_BAD_USER, CURLUE_LACKS_IDN, CURLUE_TOO_LARGE, CURLUE_BACKSLASH, CURLUE_LAST } CURLUcode;

c_typedef enum { CURLUPART_URL, CURLUPART_SCHEME, CURLUPART_USER, CURLUPART_PASSWORD, CURLUPART_OPTIONS, CURLUPART_HOST, CURLUPART_PORT, CURLUPART_PATH, CURLUPART_QUERY, CURLUPART_FRAGMENT, CURLUPART_ZONEID } CURLUPart;

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

c_pp "CURLU * curl_url(void) __attribute__((visibility(\"default\")));"
c_proto CURLU * curl_url(void);

c_pp "void curl_url_cleanup(CURLU *) __attribute__((visibility(\"default\")));"
c_proto void curl_url_cleanup(CURLU * u);

c_pp "CURLU * curl_url_dup(const CURLU *) __attribute__((visibility(\"default\")));"
c_proto CURLU * curl_url_dup(const CURLU * in);

c_pp "CURLUcode curl_url_get(const CURLU *, CURLUPart, char **, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_get(const CURLU * u, CURLUPart what, char * * part, unsigned int flags);

c_pp "CURLUcode curl_url_set(CURLU *, CURLUPart, const char *, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_set(CURLU * u, CURLUPart what, const char * part, unsigned int flags);

c_struct curl_header {
  char * name;
  char * value;
  size_t amount;
  size_t index;
  unsigned int origin;
  void * anchor;
};

c_pp "int curl_msnprintf(char *, size_t, const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_msnprintf(char * buffer, size_t maxlength, const char * format, ...);

c_pp "char * curl_maprintf(const char *, ...) __attribute__((visibility(\"default\")));"
c_proto char * curl_maprintf(const char * format, ...);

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

c_proto void curlx_strzero(void * buf);

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_struct Curl_eapi_stack {
  uint16_t count;
  uint16_t calls[7];
};

c_struct Curl_mapi_stack {
  uint8_t count;
  uint8_t calls[15];
};

c_typedef void (*Curl_llist_dtor)(void *, void *);

c_fwd struct Curl_llist_node;

c_struct Curl_llist {
  struct Curl_llist_node * _head;
  struct Curl_llist_node * _tail;
  Curl_llist_dtor _dtor;
  size_t _size;
};

c_struct Curl_llist_node {
  struct Curl_llist * _list;
  void * _ptr;
  struct Curl_llist_node * _prev;
  struct Curl_llist_node * _next;
};

c_struct CookieInfo {
  struct Curl_llist cookielist[63];
  curl_off_t next_expiration;
  unsigned int numcookies;
  unsigned int lastct;
  curl_bit running : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_typedef _Atomic(unsigned int) atomic_uint;

c_typedef atomic_uint curl_refcount;

c_fwd struct Curl_easy;

c_struct Curl_creds {
  const char * user;
  const char * passwd;
  const char * oauth_bearer;
  const char * sasl_authzid;
  const char * sasl_service;
  curl_refcount refcount;
  uint8_t source;
  size_t bufsize;
  char buf[1];
};

c_fwd struct bufq;

c_fwd struct Curl_cfilter;

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct ip_quadruple;

c_typedef_fn void Curl_cft_destroy_this(struct Curl_cfilter *, struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_shutdown(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_typedef_fn CURLcode Curl_cft_connect(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_fwd struct easy_pollset;

c_typedef_fn CURLcode Curl_cft_adjust_pollset(struct Curl_cfilter *, struct Curl_easy *, struct easy_pollset *);

c_typedef_fn _Bool Curl_cft_data_pending(struct Curl_cfilter *, const struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_send(struct Curl_cfilter *, struct Curl_easy *, const uint8_t *, size_t, _Bool, size_t *);

c_typedef_fn CURLcode Curl_cft_recv(struct Curl_cfilter *, struct Curl_easy *, char *, size_t, size_t *);

c_typedef_fn _Bool Curl_cft_conn_is_alive(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_typedef_fn CURLcode Curl_cft_conn_keep_alive(struct Curl_cfilter *, struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_cntrl(struct Curl_cfilter *, struct Curl_easy *, int, int, void *);

c_typedef_fn CURLcode Curl_cft_query(struct Curl_cfilter *, struct Curl_easy *, int, int *, void *);

c_struct Curl_cftype {
  const char * name;
  int flags;
  int log_level;
  Curl_cft_destroy_this * destroy;
  Curl_cft_connect * do_connect;
  Curl_cft_shutdown * do_shutdown;
  Curl_cft_adjust_pollset * adjust_pollset;
  Curl_cft_data_pending * has_data_pending;
  Curl_cft_send * do_send;
  Curl_cft_recv * do_recv;
  Curl_cft_cntrl * cntrl;
  Curl_cft_conn_is_alive * is_alive;
  Curl_cft_conn_keep_alive * keep_alive;
  Curl_cft_query * query;
};

c_fwd struct Curl_cfchain;

c_struct Curl_cfilter {
  const struct Curl_cftype * cft;
  struct Curl_cfilter * next;
  void * ctx;
  struct Curl_cfchain * chain;
  curl_bit connected : 1;
  curl_bit shutdown : 1;
};

c_struct Curl_cfchain {
  struct Curl_cfilter * cf;
  struct connectdata * conn;
  struct Curl_cfchain * parent;
  timediff_t shutdown_start_ms;
  timediff_t shutdown_timeout_ms;
  curl_socket_t sock;
  curl_bit primary : 1;
  curl_bit ipv6 : 1;
};

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

c_proto void curlx_dyn_init(struct dynbuf * s, size_t toobig);

c_proto void curlx_dyn_free(struct dynbuf * s);

c_proto CURLcode curlx_dyn_addn(struct dynbuf * s, const void * mem, size_t len);

c_proto CURLcode curlx_dyn_add(struct dynbuf * s, const char * str);

c_proto CURLcode curlx_dyn_addf(struct dynbuf * s, const char * fmt, ...);

c_proto void curlx_dyn_reset(struct dynbuf * s);

c_proto CURLcode curlx_dyn_setlen(struct dynbuf * s, size_t set);

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

c_proto size_t curlx_dyn_len(const struct dynbuf * s);

c_fwd struct connectdata;

c_typedef void (*Curl_hash_dtor)(void *);

c_typedef void (*Curl_hash_elem_dtor)(const void *, size_t, void *);

c_struct Curl_hash_element {
  struct Curl_hash_element * next;
  void * ptr;
  Curl_hash_elem_dtor dtor;
  size_t key_len;
  char key[1];
};

c_struct Curl_hash {
  struct Curl_hash_element * * table;
  Curl_hash_dtor dtor;
  size_t slots;
  size_t size;
  uint8_t type;
};

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_hex(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_octal(const char * * linep, curl_off_t * nump, curl_off_t max);

c_global extern const unsigned char curlx_hexasciitable[];

c_struct Curl_frzn_strs {
  struct Curl_str * strs;
  size_t n;
  struct Curl_str s;
};

c_fwd struct Curl_scheme;

c_struct Curl_peer {
  const struct Curl_scheme * scheme;
  char * hostname;
  char * zoneid;
  curl_refcount refcount;
  uint32_t scopeid;
  uint16_t port;
  curl_bit unix_socket : 1;
  curl_bit abstract_uds : 1;
  curl_bit ipv6 : 1;
  char user_hostname[1];
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_struct proxy_info {
  struct Curl_peer * peer;
  struct Curl_creds * creds;
  uint8_t proxytype;
};

c_fwd struct Curl_easy;

c_struct Curl_tree {
  struct Curl_tree * smaller;
  struct Curl_tree * larger;
  struct Curl_tree * same;
  timediff_t key;
  uint32_t id;
  curl_bit registered : 1;
};

c_struct Curl_timeouts {
  struct Curl_tree * tree;
  time_t time_base_sec;
};

c_struct buf_chunk {
  struct buf_chunk * next;
  size_t dlen;
  size_t r_offset;
  size_t w_offset;
  union {
    uint8_t data[1];
    void * dummy;
  } x;
};

c_struct bufc_pool {
  struct buf_chunk * spare;
  size_t chunk_size;
  size_t spare_count;
  size_t spare_max;
};

c_struct bufq {
  struct buf_chunk * head;
  struct buf_chunk * tail;
  struct buf_chunk * spare;
  struct bufc_pool * pool;
  size_t chunk_count;
  size_t max_chunks;
  size_t chunk_size;
  int opts;
};

c_fwd struct UserDefined;

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

c_struct SingleRequest {
  curl_off_t size;
  curl_off_t maxdownload;
  curl_off_t bytecount;
  curl_off_t writebytecount;
  curl_off_t offset;
  struct curltime start;
  unsigned int headerbytecount;
  unsigned int allheadercount;
  unsigned int deductheadercount;
  int headerline;
  int httpcode;
  uint8_t httpversion_sent;
  uint8_t httpversion;
  uint8_t upgr101;
  uint8_t io_flags;
  struct {
    struct Curl_cwriter * stack;
    curl_bit paused : 1;
  } writer;
  struct {
    struct Curl_creader * stack;
  } reader;
  struct bufq sendbuf;
  size_t sendbuf_hds_len;
  time_t timeofdoc;
  char * location;
  char * newurl;
  char * hd_auth;
  char * hd_proxy_auth;
  char * cookiehost;
  unsigned char setcookies;
  curl_bit header : 1;
  curl_bit done : 1;
  curl_bit content_range : 1;
  curl_bit download_done : 1;
  curl_bit eos_written : 1;
  curl_bit eos_read : 1;
  curl_bit eos_sent : 1;
  curl_bit rewind_read : 1;
  curl_bit upload_done : 1;
  curl_bit upload_aborted : 1;
  curl_bit ignorebody : 1;
  curl_bit http_bodyless : 1;
  curl_bit chunk : 1;
  curl_bit resp_trailer : 1;
  curl_bit ignore_cl : 1;
  curl_bit upload_chunky : 1;
  curl_bit no_body : 1;
  curl_bit authneg : 1;
  curl_bit sendbuf_init : 1;
  curl_bit reader_started : 1;
  curl_bit refused_stream : 1;
};

c_fwd struct Curl_easy;

c_struct Curl_rlimit {
  int64_t rate_per_sec;
  int64_t burst_per_sec;
  int64_t rate_per_step;
  int64_t burst_per_step;
  timediff_t step_us;
  int64_t tokens;
  timediff_t spare_us;
  struct curltime ts;
  curl_bit blocked : 1;
};

c_fwd struct Curl_easy;

c_struct store_netrc {
  struct dynbuf filebuf;
  char * filename;
  curl_bit loaded : 1;
};

c_struct u8_strset {
  char * * data;
  uint8_t * ids;
  uint8_t * psl;
  char * sdata[8];
  uint8_t sids[8];
  uint8_t spsl[8];
  uint16_t count;
  uint8_t slotbits;
  uint8_t slotmask;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_resolv_async;

c_fwd struct Curl_multi;

c_struct Curl_addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  curl_socklen_t ai_addrlen;
  char * ai_canonname;
  struct sockaddr * ai_addr;
  struct Curl_addrinfo * ai_next;
};

c_fwd struct connectdata;

c_fwd struct async_thrdd_item;

c_struct async_thrdd_ctx {
  struct async_thrdd_item * res_A;
  struct async_thrdd_item * res_AAAA;
  curl_bit processed_A : 1;
  curl_bit processed_AAAA : 1;
};

c_fwd struct doh_probes;

c_struct Curl_resolv_async {
  struct Curl_resolv_async * next;
  struct Curl_peer * peer;
  struct Curl_addrinfo * ai_A;
  struct Curl_addrinfo * ai_AAAA;
  struct async_thrdd_ctx thrdd;
  struct doh_probes * doh;
  struct curltime start;
  timediff_t interval_end;
  timediff_t timeout_ms;
  CURLcode result;
  uint32_t poll_interval;
  uint32_t id;
  uint8_t dns_queries;
  uint8_t dns_responses;
  uint8_t transport;
  uint8_t queries_ongoing;
  curl_bit is_ipaddr : 1;
  curl_bit is_ipv4addr : 1;
  curl_bit for_proxy : 1;
  curl_bit done : 1;
  curl_bit shutdown : 1;
  curl_bit negative_answer : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct Curl_multi;

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_struct ssl_filter_config {
  char * CApath;
  char * CAfile;
  char * issuercert;
  char * clientcert;
  char * cipher_list;
  char * cipher_list13;
  char * signature_algorithms;
  char * pinned_key;
  char * CRLfile;
  char * cert_type;
  char * key;
  char * key_type;
  char * key_passwd;
  struct curl_blob * cert_blob;
  struct curl_blob * ca_info_blob;
  struct curl_blob * issuercert_blob;
  struct curl_blob * key_blob;
  char * curves;
  uint32_t version_max;
  uint8_t ssl_options;
  uint8_t version;
  curl_bit verifypeer : 1;
  curl_bit verifyhost : 1;
  curl_bit verifystatus : 1;
  curl_bit native_ca_store : 1;
  curl_bit cache_session : 1;
  curl_bit deep_copy : 1;
  curl_bit earlydata : 1;
  curl_bit auto_client_cert : 1;
  curl_bit enable_beast : 1;
  curl_bit no_partialchain : 1;
  curl_bit no_revoke : 1;
  curl_bit revoke_best_effort : 1;
};

c_struct ssl_easy_config {
  long certverifyresult;
  uint32_t version_max;
  uint8_t version;
  uint8_t ssl_options;
  curl_bit verifypeer : 1;
  curl_bit verifyhost : 1;
  curl_bit verifystatus : 1;
  curl_bit cache_session : 1;
  curl_bit certinfo : 1;
  curl_bit custom_cafile : 1;
  curl_bit custom_capath : 1;
  curl_bit custom_cablob : 1;
};

c_typedef_fn CURLcode Curl_send(struct Curl_easy *, const uint8_t *, size_t, _Bool, size_t *);

c_typedef_fn CURLcode Curl_recv(struct Curl_easy *, char *, size_t, size_t *);

c_enum mimekind {
  MIMEKIND_NONE = 0,
  MIMEKIND_DATA,
  MIMEKIND_FILE,
  MIMEKIND_CALLBACK,
  MIMEKIND_MULTIPART,
  MIMEKIND_LAST
};

c_enum mimestate {
  MIMESTATE_BEGIN,
  MIMESTATE_CURLHEADERS,
  MIMESTATE_USERHEADERS,
  MIMESTATE_EOH,
  MIMESTATE_BODY,
  MIMESTATE_BOUNDARY1,
  MIMESTATE_BOUNDARY2,
  MIMESTATE_CONTENT,
  MIMESTATE_END,
  MIMESTATE_LAST
};

c_struct mime_encoder {
  const char * name;
  size_t (*encodefunc)(char *, size_t, _Bool, curl_mimepart *);
  curl_off_t (*sizefunc)(curl_mimepart *);
};

c_struct mime_encoder_state {
  size_t pos;
  size_t bufbeg;
  size_t bufend;
  char buf[256];
};

c_struct mime_state {
  enum mimestate state;
  void * ptr;
  curl_off_t offset;
};

c_struct curl_mime {
  curl_mimepart * parent;
  curl_mimepart * firstpart;
  curl_mimepart * lastpart;
  char boundary[47];
  struct mime_state state;
};

c_struct curl_mimepart {
  curl_mime * parent;
  curl_mimepart * nextpart;
  enum mimekind kind;
  unsigned int flags;
  char * data;
  curl_read_callback readfunc;
  curl_seek_callback seekfunc;
  curl_free_callback freefunc;
  void * arg;
  FILE * fp;
  struct curl_slist * curlheaders;
  struct curl_slist * userheaders;
  char * mimetype;
  char * filename;
  char * name;
  curl_off_t datasize;
  struct mime_state state;
  const struct mime_encoder * encoder;
  struct mime_encoder_state encstate;
  size_t lastreadstatus;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_typedef curl_off_t curl_prot_t;

c_typedef enum { FOLLOW_NONE, FOLLOW_FAKE, FOLLOW_RETRY, FOLLOW_REDIR } followtype;

c_typedef enum { DOMORE_GOBACK = -1, DOMORE_INCOMPLETE = 0, DOMORE_DONE = 1 } domore;

c_struct Curl_protocol {
  CURLcode (*setup_connection)(struct Curl_easy *, struct connectdata *);
  CURLcode (*setup_filters)(struct Curl_easy *, struct Curl_cfilter *);
  CURLcode (*do_it)(struct Curl_easy *, _Bool *);
  CURLcode (*done)(struct Curl_easy *, CURLcode, _Bool);
  CURLcode (*do_more)(struct Curl_easy *, domore *);
  CURLcode (*connect_it)(struct Curl_easy *, _Bool *);
  CURLcode (*connecting)(struct Curl_easy *, _Bool *);
  CURLcode (*doing)(struct Curl_easy *, _Bool *);
  CURLcode (*proto_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*doing_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*domore_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*perform_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*disconnect)(struct Curl_easy *, struct connectdata *, _Bool);
  CURLcode (*write_resp)(struct Curl_easy *, const char *, size_t, _Bool);
  CURLcode (*write_resp_hd)(struct Curl_easy *, const char *, size_t, _Bool);
  _Bool (*connection_is_dead)(struct Curl_easy *, struct connectdata *);
  void (*attach)(struct Curl_easy *, struct connectdata *);
  CURLcode (*follow)(struct Curl_easy *, const char *, followtype);
};

c_struct Curl_scheme {
  const char * name;
  const struct Curl_protocol * run;
  curl_prot_t protocol;
  curl_prot_t family;
  uint32_t flags;
  uint16_t defport;
};

c_proto const struct Curl_scheme * Curl_get_scheme(const char * scheme);

c_proto const struct Curl_scheme * Curl_getn_scheme(const char * scheme, size_t len);

c_typedef unsigned char http_majors;

c_struct http_negotiation {
  unsigned char rcvd_min;
  http_majors wanted;
  http_majors allowed;
  http_majors preferred;
  curl_bit h2_upgrade : 1;
  curl_bit h2_prior_knowledge : 1;
  curl_bit accept_09 : 1;
  curl_bit only_10 : 1;
};

c_typedef void (*wildcard_dtor)(void *);

c_fwd struct ftp_wc;

c_struct WildcardData {
  char * path;
  char * pattern;
  struct Curl_llist filelist;
  struct ftp_wc * ftpwc;
  wildcard_dtor dtor;
  unsigned char state;
};

c_fwd struct Curl_easy;

c_struct uint32_bset {
  uint64_t * slots;
  uint32_t nslots;
  uint32_t first_slot_used;
};

c_struct uint32_tbl {
  void * * rows;
  uint32_t nrows;
  uint32_t nentries;
  uint32_t last_key_added;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct Curl_share;

c_struct cpool {
  struct uint32_tbl conns;
  struct uint32_bset idles;
  struct Curl_hash dest2bundle;
  curl_off_t next_connection_id;
  curl_off_t next_easy_id;
  struct curltime last_cleanup;
  struct Curl_share * share;
  curl_bit locked : 1;
  curl_bit initialized : 1;
  curl_bit in_shutdown : 1;
};

c_struct ptrarray {
  void * * data;
  uint32_t n;
  uint32_t capacity;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_struct cshutdn {
  struct ptrarray conns;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_struct curl_multi_ev {
  struct Curl_hash sh_entries;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct mntfy_chunk;

c_struct curl_multi_ntfy {
  curl_notify_callback ntfy_cb;
  void * ntfy_cb_data;
  struct mntfy_chunk * head;
  struct mntfy_chunk * tail;
  uint32_t flags;
  CURLMcode failure;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct Curl_multi;

c_struct Curl_dnscache {
  struct Curl_hash entries;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_struct Curl_fixed_buf {
  size_t len;
  char data[1];
};

c_fwd struct Curl_ssl_scache;

c_fwd struct curl_thrdq;

c_struct Curl_multi {
  uint32_t magic;
  uint32_t xfers_alive;
  uint32_t xfers_really_alive;
  uint32_t max_concurrent_streams;
  curl_off_t xfers_total_ever;
  struct uint32_tbl xfers;
  struct uint32_bset process;
  struct uint32_bset dirty;
  struct uint32_bset pending;
  struct uint32_bset msgsent;
  struct Curl_mapi_stack callstack;
  struct Curl_timeouts timeouts;
  struct Curl_easy * admin;
  curl_socket_callback socket_cb;
  void * socket_userp;
  curl_push_callback push_cb;
  void * push_userp;
  struct Curl_dnscache dnscache;
  struct Curl_ssl_scache * ssl_scache;
  struct curl_thrdq * resolv_thrdq;
  struct Curl_fixed_buf * xfer_buf;
  struct Curl_fixed_buf * xfer_ulbuf;
  struct Curl_fixed_buf * xfer_sockbuf;
  struct curl_multi_ev ev;
  struct curl_multi_ntfy ntfy;
  struct Curl_hash proto_hash;
  struct cshutdn cshutdn;
  struct cpool cpool;
  timediff_t last_expire_offset_us;
  curl_multi_timer_callback timer_cb;
  void * timer_userp;
  curl_socket_t wakeup_pair[2];
  curl_socket_t wakeup_internal[2];
  uint32_t max_host_connections;
  uint32_t max_total_connections;
  uint32_t maxconnects;
  uint32_t last_pending_mid;
  uint32_t last_resolv_id;
  curl_bit ipv6_works : 1;
  curl_bit multiplexing : 1;
  curl_bit recheckstate : 1;
  curl_bit ssl_seeded : 1;
  curl_bit dead : 1;
  curl_bit last_timeout_set : 1;
  curl_bit xfer_buf_borrowed : 1;
  curl_bit xfer_ulbuf_borrowed : 1;
  curl_bit xfer_sockbuf_borrowed : 1;
  curl_bit quick_exit : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct ip_quadruple;

c_struct digestdata {
  struct Curl_creds * creds;
  struct Curl_peer * origin;
  char * nonce;
  char * cnonce;
  char * realm;
  char * opaque;
  char * qop;
  char * algorithm;
  unsigned int nc;
  uint8_t algo;
  curl_bit stale : 1;
  curl_bit userhash : 1;
};

c_struct ConnectBits {
  curl_bit connect_only : 1;
  curl_bit origin_is_proxy : 1;
  curl_bit socks5_authenticated : 1;
  curl_bit want_recv : 1;
  curl_bit want_send : 1;
  curl_bit close : 1;
  curl_bit reuse : 1;
  curl_bit altused : 1;
  curl_bit do_more : 1;
  curl_bit protoconnstart : 1;
  curl_bit retry : 1;
  curl_bit ftp_use_epsv : 1;
  curl_bit ftp_use_eprt : 1;
  curl_bit ftp_use_data_ssl : 1;
  curl_bit bound : 1;
  curl_bit upgrade_in_progress : 1;
  curl_bit multiplex : 1;
  curl_bit tcp_fastopen : 1;
  curl_bit tls_enable_alpn : 1;
  curl_bit sock_accepted : 1;
  curl_bit parallel_connect : 1;
  curl_bit aborted : 1;
  curl_bit no_reuse : 1;
  curl_bit shutdown_handler : 1;
  curl_bit shutdown_filters : 1;
  curl_bit dns_resolved : 1;
};

c_struct ip_quadruple {
  char remote_ip[46];
  char local_ip[46];
  uint16_t remote_port;
  uint16_t local_port;
  uint8_t transport;
};

c_struct connectdata {
  curl_off_t connection_id;
  struct Curl_multi * attached_multi;
  struct Curl_peer * origin;
  struct Curl_peer * via_peer;
  struct Curl_peer * origin2;
  struct Curl_peer * via_peer2;
  struct Curl_creds * creds;
  struct Curl_peer * creds_origin;
  const struct Curl_scheme * scheme;
  struct Curl_hash meta_hash;
  char * destination;
  struct curltime created;
  timediff_t lastused_ms;
  timediff_t lastchecked_ms;
  timediff_t lastupkeep_ms;
  timediff_t connect_start_ms;
  struct proxy_info socks_proxy;
  struct proxy_info http_proxy;
  struct Curl_cfchain chain;
  Curl_recv * do_recv;
  Curl_send * do_send;
  curl_closesocket_callback fclosesocket;
  void * closesocket_client;
  struct ssl_filter_config ssl_config;
  struct ssl_filter_config proxy_ssl_config;
  char * options;
  char * interface_opts;
  struct ConnectBits bits;
  uint32_t attached_xfers;
  uint32_t cpid;
  uint32_t scope_id;
  uint16_t localportrange;
  uint16_t localport;
  uint8_t transport_wanted;
  uint8_t ip_version;
  uint8_t httpversion_seen;
  uint8_t gssapi_delegation;
};

c_struct PureInfo {
  struct ip_quadruple primary;
  struct curl_certinfo certs;
  time_t filetime;
  curl_off_t request_size;
  curl_off_t numconnects;
  char * contenttype;
  char * wouldredirect;
  char * effective_url;
  curl_off_t retry_after;
  const char * conn_scheme;
  int httpcode;
  int httpproxycode;
  int httpversion;
  uint32_t conn_protocol;
  uint32_t proxyauthavail;
  uint32_t httpauthavail;
  uint32_t proxyauthpicked;
  uint32_t httpauthpicked;
  uint32_t header_size;
  uint8_t pxcode;
  curl_bit timecond : 1;
  curl_bit used_proxy : 1;
};

c_struct pgrs_dir {
  curl_off_t total_size;
  curl_off_t cur_size;
  curl_off_t speed;
  struct Curl_rlimit rlimit;
};

c_struct Progress {
  struct curltime now;
  struct curltime start;
  struct pgrs_dir ul;
  struct pgrs_dir dl;
  curl_off_t deliver;
  curl_off_t current_speed;
  curl_off_t earlydata_sent;
  struct {
    timediff_t startop_us;
    timediff_t startsingle_us;
    timediff_t startqueue_us;
    timediff_t startredirect_us;
    timediff_t lastshow_us;
  } delta;
  struct {
    timediff_t spent_us;
    timediff_t queued_us;
    timediff_t nslookup_us;
    timediff_t connect_us;
    timediff_t appconnect_us;
    timediff_t pretransfer_us;
    timediff_t starttransfer_us;
    timediff_t posttransfer_us;
  } total;
  curl_off_t speed_amount[6];
  timediff_t speed_time[6];
  uint32_t speeder_c;
  curl_bit hide : 1;
  curl_bit ul_size_known : 1;
  curl_bit dl_size_known : 1;
  curl_bit headers_out : 1;
  curl_bit callback : 1;
  curl_bit startransfer_added : 1;
};

c_struct auth {
  uint32_t want;
  uint32_t picked;
  uint32_t avail;
  curl_bit done : 1;
  curl_bit multipass : 1;
};

c_struct expire_timers {
  struct Curl_tree splaynode;
  timediff_t offset_us[13];
  uint8_t next[13];
  uint8_t first;
};

c_struct urlpieces {
  char * options;
  char * path;
  char * query;
};

c_fwd struct curl_trc_feat;

c_struct UrlState {
  struct Curl_peer * initial_origin;
  struct Curl_peer * origin;
  struct curltime keeps_speed;
  struct dynbuf headerb;
  int os_errno;
  int requests;
  void (*prev_signal)(int);
  char * envproxy;
  struct digestdata digest;
  struct digestdata proxydigest;
  struct auth authhost;
  struct auth authproxy;
  struct Curl_resolv_async * async;
  struct expire_timers timeouts;
  char * most_recent_ftp_entrypath;
  char * range;
  curl_off_t resume_from;
  curl_off_t infilesize;
  curl_read_callback fread_func;
  void * in;
  CURLU * uh;
  struct urlpieces up;
  struct bufref url;
  struct bufref referer;
  curl_mimepart * mimepost;
  curl_mimepart * formp;
  struct Curl_llist httphdrs;
  struct curl_header headerout[2];
  unsigned int nh_origin;
  int nh_request;
  size_t nh_count;
  struct curl_slist * cookielist;
  struct curl_trc_feat * feat;
  struct store_netrc netrc;
  struct Curl_creds * creds;
  char * rangeline;
  char * http_host;
  struct http_negotiation http_neg;
  struct Curl_peer * rtsp_session_origin;
  char * session_id;
  uint8_t rtp_channel_mask[32];
  uint32_t rtsp_next_client_CSeq;
  uint32_t rtsp_next_server_CSeq;
  uint32_t rtsp_CSeq_recv;
  curl_off_t last_conn_id;
  uint32_t last_cpid;
  uint16_t followlocation;
  uint8_t retrycount;
  uint8_t httpreq;
  curl_bit really_alive : 1;
  curl_bit this_is_a_follow : 1;
  curl_bit errorbuf : 1;
  curl_bit allow_port : 1;
  curl_bit authproblem : 1;
  curl_bit wildcardmatch : 1;
  curl_bit disableexpect : 1;
  curl_bit use_range : 1;
  curl_bit rangestringalloc : 1;
  curl_bit done : 1;
  curl_bit cookie_engine : 1;
  curl_bit prefer_ascii : 1;
  curl_bit list_only : 1;
  curl_bit wildcard_resolve : 1;
  curl_bit upload : 1;
  curl_bit internal : 1;
  curl_bit http_ignorecustom : 1;
  curl_bit http_hd_te : 1;
  curl_bit http_hd_upgrade : 1;
  curl_bit http_hd_h2_settings : 1;
  curl_bit maybe_folded : 1;
  curl_bit leading_unfold : 1;
  curl_bit still_connecting : 1;
  curl_bit resolve_loaded : 1;
};

c_struct UserDefined {
  FILE * err;
  void * debugdata;
  char * errorbuffer;
  void * out;
  void * in_set;
  void * writeheader;
  uint32_t httpauth;
  uint32_t proxyauth;
  void * postfields;
  curl_seek_callback seek_func;
  curl_off_t postfieldsize;
  curl_write_callback fwrite_func;
  curl_write_callback fwrite_header;
  curl_write_callback fwrite_rtp;
  curl_read_callback fread_func_set;
  curl_progress_callback fprogress;
  curl_xferinfo_callback fxferinfo;
  curl_debug_callback fdebug;
  curl_ioctl_callback ioctl_func;
  curl_sockopt_callback fsockopt;
  void * sockopt_client;
  curl_opensocket_callback fopensocket;
  void * opensocket_client;
  curl_closesocket_callback fclosesocket;
  void * closesocket_client;
  curl_prereq_callback fprereq;
  void * prereq_userp;
  void * seek_client;
  curl_hstsread_callback hsts_read;
  void * hsts_read_userp;
  curl_hstswrite_callback hsts_write;
  void * hsts_write_userp;
  void * progress_client;
  void * ioctl_client;
  timediff_t conn_max_idle_ms;
  timediff_t conn_max_age_ms;
  curl_off_t filesize;
  curl_off_t low_speed_limit;
  curl_off_t max_send_speed;
  curl_off_t max_recv_speed;
  curl_off_t set_resume_from;
  struct curl_slist * headers;
  struct curl_httppost * httppost;
  struct {
    struct Curl_frzn_strs * resolve;
    struct Curl_frzn_strs * connect_to;
    struct Curl_frzn_strs * hsts_files;
    struct Curl_frzn_strs * http200aliases;
    struct Curl_frzn_strs * quote;
    struct Curl_frzn_strs * postquote;
    struct Curl_frzn_strs * prequote;
    struct Curl_frzn_strs * mail_rcpt;
    struct Curl_frzn_strs * telnet_options;
    curl_mimepart * mimepostp;
    char * str_copypostfields;
    struct curl_blob * blobs[8];
  } a;
  time_t timevalue;
  struct ssl_easy_config ssl;
  curl_ssl_ctx_callback ssl_fsslctx;
  void * ssl_fsslctxp;
  struct ssl_easy_config proxy_ssl;
  struct curl_slist * proxyheaders;
  uint16_t proxyport;
  uint8_t proxytype;
  uint8_t socks5auth;
  timediff_t dns_cache_timeout_ms;
  uint32_t buffer_size;
  uint32_t upload_buffer_size;
  void * private_data;
  curl_off_t max_filesize;
  timediff_t accepttimeout;
  struct u8_strset strings;
  uint32_t new_file_perms;
  uint32_t scope_id;
  curl_prot_t allowed_protocols;
  curl_prot_t redir_protocols;
  void * rtp_out;
  curl_chunk_bgn_callback chunk_bgn;
  curl_chunk_end_callback chunk_end;
  curl_fnmatch_callback fnmatch;
  void * fnmatch_data;
  void * wildcardptr;
  timediff_t timeout;
  timediff_t connecttimeout;
  timediff_t happy_eyeballs_timeout;
  timediff_t server_response_timeout;
  timediff_t shutdowntimeout;
  curl_resolver_start_callback resolver_start;
  void * resolver_start_client;
  timediff_t upkeep_interval_ms;
  CURLU * uh;
  void * trailer_data;
  curl_trailer_callback trailer_callback;
  int ssl_ca_cache_timeout;
  int tcp_keepidle;
  int tcp_keepintvl;
  int tcp_keepcnt;
  uint32_t maxconnects;
  short maxredirs;
  uint16_t expect_100_timeout;
  uint16_t use_port;
  uint16_t low_speed_time;
  uint16_t localport;
  uint16_t localportrange;
  uint16_t tftp_blksize;
  uint8_t rtspreq;
  uint8_t use_netrc;
  uint8_t ftp_create_missing_dirs;
  uint8_t ftp_filemethod;
  uint8_t ftpsslauth;
  uint8_t ftp_ccc;
  uint8_t httpsig_algorithm;
  uint8_t use_ssl;
  uint8_t timecondition;
  uint8_t method;
  uint8_t httpwant;
  uint8_t ipver;
  uint8_t upload_flags;
  uint8_t http_follow_mode;
  curl_bit connect_only : 1;
  curl_bit connect_only_ws : 1;
  curl_bit mail_rcpt_allowfails : 1;
  curl_bit mime_formescape : 1;
  curl_bit is_fread_set : 1;
  curl_bit tftp_no_options : 1;
  curl_bit sep_headers : 1;
  curl_bit cookiesession : 1;
  curl_bit crlf : 1;
  curl_bit quick_exit : 1;
  curl_bit get_filetime : 1;
  curl_bit tunnel_thru_httpproxy : 1;
  curl_bit prefer_ascii : 1;
  curl_bit remote_append : 1;
  curl_bit list_only : 1;
  curl_bit ftp_use_port : 1;
  curl_bit ftp_use_epsv : 1;
  curl_bit ftp_use_eprt : 1;
  curl_bit ftp_use_pret : 1;
  curl_bit ftp_skip_ip : 1;
  curl_bit wildcard_enabled : 1;
  curl_bit http_fail_on_error : 1;
  curl_bit http_keep_sending_on_error : 1;
  curl_bit http_transfer_encoding : 1;
  curl_bit allow_auth_to_other_hosts : 1;
  curl_bit include_header : 1;
  curl_bit http_set_referer : 1;
  curl_bit http_auto_referer : 1;
  curl_bit opt_no_body : 1;
  curl_bit verbose : 1;
  curl_bit reuse_forbid : 1;
  curl_bit reuse_fresh : 1;
  curl_bit no_signal : 1;
  curl_bit tcp_nodelay : 1;
  curl_bit ignorecl : 1;
  curl_bit http_te_skip : 1;
  curl_bit http_ce_skip : 1;
  curl_bit proxy_transfer_mode : 1;
  curl_bit socks5_auth_only : 1;
  curl_bit sasl_ir : 1;
  curl_bit tcp_keepalive : 1;
  curl_bit tcp_fastopen : 1;
  curl_bit ssl_enable_alpn : 1;
  curl_bit path_as_is : 1;
  curl_bit pipewait : 1;
  curl_bit suppress_connect_headers : 1;
  curl_bit dns_shuffle_addresses : 1;
  curl_bit haproxyprotocol : 1;
  curl_bit abstract_unix_socket : 1;
  curl_bit disallow_username_in_url : 1;
  curl_bit doh : 1;
  curl_bit doh_verifypeer : 1;
  curl_bit doh_verifyhost : 1;
  curl_bit doh_verifystatus : 1;
  curl_bit http09_allowed : 1;
  curl_bit ws_raw_mode : 1;
  curl_bit ws_no_auto_pong : 1;
  curl_bit post301 : 1;
  curl_bit post302 : 1;
  curl_bit post303 : 1;
  curl_bit engine_default : 1;
  curl_bit never_retry : 1;
};

c_typedef_fn void multi_sub_xfer_done_cb(struct Curl_easy *, struct Curl_easy *, CURLcode);

c_fwd struct altsvcinfo;

c_fwd struct hsts;

c_struct Curl_easy {
  uint32_t magic;
  uint32_t mid;
  struct connectdata * conn;
  struct Curl_multi * multi;
  struct Curl_eapi_stack callstack;
  struct Curl_share * share;
  struct Curl_multi * multi_easy;
  struct CURLMsg msg;
  curl_off_t id;
  multi_sub_xfer_done_cb * sub_xfer_done;
  struct Curl_hash meta_hash;
  struct SingleRequest req;
  struct UserDefined set;
  struct CookieInfo * cookies;
  struct hsts * hsts;
  struct altsvcinfo * asi;
  struct Progress progress;
  struct UrlState state;
  struct WildcardData * wildcard;
  struct PureInfo info;
  struct curl_tlssessioninfo tsi;
  uint32_t master_mid;
  uint8_t mstate;
  uint8_t done;
};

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

c_proto CURLUcode Curl_url_set_authority(CURLU * u, const char * authority);

c_proto _Bool Curl_url_same_origin(CURLU * base, CURLU * href);

c_proto CURLUcode Curl_url_get_port(CURLU * u, uint16_t * pport);

c_proto CURLUcode Curl_hostname_check(const char * hostname, size_t hlen);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto CURLcode Curl_parse_login_details(const char * login, const size_t len, char * * userp, char * * passwdp, char * * optionsp);

c_enum urlreject { REJECT_NADA = 2, REJECT_CTRL, REJECT_ZERO };

c_proto CURLcode Curl_urldecode(const char * string, size_t length, char * * ostring, size_t * olen, enum urlreject ctrl);

c_proto void Curl_hexbyte(unsigned char * dest, unsigned char val);

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_proto CURLcode curlx_inet_ntop(int af, const void * src, char * buf, size_t size);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto _Bool Curl_is_ASCII_name(const char * hostname);

c_proto CURLcode Curl_idn_decode(const char * input, char * * output);

c_proto CURLcode Curl_idn_encode(const char * puny, char * * output);

c_fn static void free_urlhandle(struct Curl_URL * u) {
  Curl_cfree(u->scheme);
  Curl_cfree(u->user);
  curlx_strzero(u->password);
  Curl_cfree(u->password);
  Curl_cfree(u->options);
  Curl_cfree(u->host);
  Curl_cfree(u->zoneid);
  Curl_cfree(u->path);
  Curl_cfree(u->query);
  Curl_cfree(u->fragment);
}

c_fn static const char * find_host_sep(const char * url) {
  const char * sep = (const char *)(strstr(url, "//"));
  if (!sep)
    sep = url;
  else
    sep += 2;
  while (*sep && *sep != '/' && *sep != '?')
    sep++;
  return sep;
}

c_proto static CURLUcode urlencode_str(struct dynbuf * o, const char * url, size_t len, _Bool relative, unsigned int query);

c_fn static CURLUcode urlencode_str(struct dynbuf * o, const char * url, size_t len, _Bool relative, unsigned int query) {
  const unsigned char * iptr;
  const unsigned char * host_sep = (const unsigned char *)url;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  if (!relative) {
    size_t n;
    host_sep = (const unsigned char *)find_host_sep(url);
    n = (const char *)host_sep - url;
    result = curlx_dyn_addn(o, url, n);
    len -= n;
  }
  for (iptr = host_sep; len && !result; ) {
    if (*iptr == ' ') {
      if (query != 4)
        result = curlx_dyn_addn(o, "%20", 3);
      else
        result = curlx_dyn_addn(o, "+", 1);
      iptr++;
      len.-;
    } else
      if ((*iptr < ' ') || (*iptr >= 127)) {
        unsigned char out[3] = { '%' };
        Curl_hexbyte(&out[1], *iptr);
        result = curlx_dyn_addn(o, out, 3);
        iptr++;
        len.-;
      } else
        if (*iptr == '%' && (len >= 3) && ((((iptr[1]) >= '0') && ((iptr[1]) <= '9')) || (((iptr[1]) >= 'a') && ((iptr[1]) <= 'f')) || (((iptr[1]) >= 'A') && ((iptr[1]) <= 'F'))) && ((((iptr[2]) >= '0') && ((iptr[2]) <= '9')) || (((iptr[2]) >= 'a') && ((iptr[2]) <= 'f')) || (((iptr[2]) >= 'A') && ((iptr[2]) <= 'F'))) && ((((iptr[1]) >= 'a') && ((iptr[1]) <= 'z')) || (((iptr[2]) >= 'a') && ((iptr[2]) <= 'z')))) {
          unsigned char hex = (unsigned char)(((unsigned char)(curlx_hexasciitable[(iptr[1]) - '0'] & 15) << 4) | (unsigned char)(curlx_hexasciitable[(iptr[2]) - '0'] & 15));
          unsigned char out[3] = { '%' };
          Curl_hexbyte(&out[1], hex);
          result = curlx_dyn_addn(o, out, 3);
          iptr += 3;
          len -= 3;
        } else {
          const unsigned char * start = iptr;
          while (len) {
            if (*iptr == ' ' || *iptr < ' ' || *iptr >= 127)
              break;
            if (*iptr == '%' && (len >= 3) && ((((iptr[1]) >= '0') && ((iptr[1]) <= '9')) || (((iptr[1]) >= 'a') && ((iptr[1]) <= 'f')) || (((iptr[1]) >= 'A') && ((iptr[1]) <= 'F'))) && ((((iptr[2]) >= '0') && ((iptr[2]) <= '9')) || (((iptr[2]) >= 'a') && ((iptr[2]) <= 'f')) || (((iptr[2]) >= 'A') && ((iptr[2]) <= 'F'))) && ((((iptr[1]) >= 'a') && ((iptr[1]) <= 'z')) || (((iptr[2]) >= 'a') && ((iptr[2]) <= 'z'))))
              break;
            if (*iptr == '?') {
              if (query == 3) {
                iptr++;
                len.-;
                query = 4;
                break;
              }
            }
            iptr++;
            len.-;
          }
          result = curlx_dyn_addn(o, (const char *)start, (size_t)(iptr - start));
        }
  }
  if (result)
    return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
  return CURLUE_OK;
}

c_fn size_t Curl_is_absolute_url(const char * url, char * buf, size_t buflen, _Bool guess_scheme) {
  size_t i = 0;
  do {
  } while (0);
  (void)buflen;
  if (buf)
    buf[0] = 0;
  if ((url[0] | 32) == 'h' && (url[1] | 32) == 't' && (url[2] | 32) == 't' && (url[3] | 32) == 'p') {
    if ((url[4] == ':') && ((url[5] == '/') || !guess_scheme)) {
      if (buf)
        memcpy(buf, "http", 5);
      return 4;
    }
    if (((url[4] | 32) == 's') && (url[5] == ':') && ((url[6] == '/') || !guess_scheme)) {
      if (buf)
        memcpy(buf, "https", 6);
      return 5;
    }
  }
  if (((((url[0]) >= 'a') && ((url[0]) <= 'z')) || (((url[0]) >= 'A') && ((url[0]) <= 'Z')))) {
    if (buf)
      buf[0] = Curl_raw_tolower(url[0]);
    for (i = 1; i < 40; ++i) {
      char s = url[i];
      if (s && (((((s) >= '0') && ((s) <= '9')) || (((s) >= 'a') && ((s) <= 'z')) || (((s) >= 'A') && ((s) <= 'Z'))) || (s == '+') || (s == '-') || (s == '.'))) {
        if (buf)
          buf[i] = Curl_raw_tolower(s);
      } else {
        break;
      }
    }
  }
  if (i && (url[i] == ':') && ((url[i + 1] == '/') || !guess_scheme)) {
    size_t len = i;
    if (buf)
      buf[i] = 0;
    return len;
  }
  if (buf)
    buf[0] = 0;
  return 0;
}

c_fn static _Bool badoctets(const char * input, size_t n, int flags) {
  const uint8_t * p = (const unsigned char *)input;
  const uint8_t control = (flags & (1 << 11)) ? 31 : 32;
  const uint64_t sub = (flags & (1 << 11)) ? 2314885530818453536ULL : 2387225703656530209ULL;
  while (n >= 16) {
    uint64_t w1;
    uint64_t w2;
    uint64_t low;
    uint64_t x1;
    uint64_t x2;
    uint64_t del;
    memcpy(&w1, p, (sizeof((w1))));
    memcpy(&w2, p + 8, (sizeof((w2))));
    low = ((~w1) & (w1 - sub)) | ((~w2) & (w2 - sub));
    x1 = w1 ^ 9187201950435737471ULL;
    x2 = w2 ^ 9187201950435737471ULL;
    del = ((~x1) & (x1 - 72340172838076673ULL)) | ((~x2) & (x2 - 72340172838076673ULL));
    if ((low | del) & 9259542123273814144ULL)
      break;
    p += 16;
    n -= 16;
  }
  while (n >= 8) {
    uint64_t w;
    uint64_t low;
    uint64_t x;
    uint64_t del;
    memcpy(&w, p, (sizeof((w))));
    low = (~w) & (w - sub);
    x = w ^ 9187201950435737471ULL;
    del = (~x) & (x - 72340172838076673ULL);
    if ((low | del) & 9259542123273814144ULL)
      break;
    p += 8;
    n -= 8;
  }
  while (n.-) {
    if (*p <= control || *p == 127)
      return 1;
    p++;
  }
  return 0;
}

c_proto static CURLUcode parse_hostname_login(struct Curl_URL * u, const char * login, size_t len, unsigned int flags, size_t * hostname_offset);

c_fn static CURLUcode parse_hostname_login(struct Curl_URL * u, const char * login, size_t len, unsigned int flags, size_t * hostname_offset) {
  CURLUcode ures = CURLUE_OK;
  CURLcode result;
  char * userp = ((void *)0);
  char * passwdp = ((void *)0);
  char * optionsp = ((void *)0);
  const struct Curl_scheme * h = ((void *)0);
  const char * ptr;
  do {
  } while (0);
  *hostname_offset = 0;
  ptr = (const void *)(memchr(login, '@', len));
  if (!ptr) {
    if (u->user)
      do {
        Curl_cfree(u->user);
        (u->user) = ((void *)0);
      } while (0);
    if (u->password) {
      curlx_strzero(u->password);
      do {
        Curl_cfree(u->password);
        (u->password) = ((void *)0);
      } while (0);
    }
    if (u->options)
      do {
        Curl_cfree(u->options);
        (u->options) = ((void *)0);
      } while (0);
    return CURLUE_OK;
  }
  ptr++;
  if (u->scheme)
    h = Curl_get_scheme(u->scheme);
  result = Curl_parse_login_details(login, ptr - login - 1, &userp, &passwdp, (h && (h->flags & (1 << 10))) ? &optionsp : ((void *)0));
  if (result) {
    ures = CURLUE_OUT_OF_MEMORY;
    goto out;
  }
  if (userp) {
    if (flags & (1 << 5)) {
      ures = CURLUE_USER_NOT_ALLOWED;
      goto out;
    }
    Curl_cfree(u->user);
    u->user = userp;
  }
  if (passwdp) {
    curlx_strzero(u->password);
    Curl_cfree(u->password);
    u->password = passwdp;
  }
  if (optionsp) {
    Curl_cfree(u->options);
    u->options = optionsp;
  }
  if (userp && badoctets(userp, strlen(userp), flags))
    ures = CURLUE_BAD_USER;
  else
    if (passwdp && badoctets(passwdp, strlen(passwdp), flags))
      ures = CURLUE_BAD_PASSWORD;
    else
      if (optionsp && badoctets(optionsp, strlen(optionsp), flags))
        ures = CURLUE_MALFORMED_INPUT;
  userp = passwdp = optionsp = ((void *)0);
  if (!ures) {
    *hostname_offset = ptr - login;
    return CURLUE_OK;
  }
  out:
  Curl_cfree(userp);
  curlx_strzero(passwdp);
  Curl_cfree(passwdp);
  Curl_cfree(optionsp);
  do {
    Curl_cfree(u->user);
    (u->user) = ((void *)0);
  } while (0);
  curlx_strzero(u->password);
  do {
    Curl_cfree(u->password);
    (u->password) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(u->options);
    (u->options) = ((void *)0);
  } while (0);
  return ures;
}

c_proto static CURLUcode parse_port(struct Curl_URL * u, struct dynbuf * host, _Bool has_scheme);

c_fn static CURLUcode parse_port(struct Curl_URL * u, struct dynbuf * host, _Bool has_scheme) {
  const char * portptr;
  const char * hostname = curlx_dyn_ptr(host);
  size_t hlen = curlx_dyn_len(host);
  u->portnum = 0;
  u->port_present = 0;
  if (hostname[0] == '[') {
    portptr = (const void *)(memchr(hostname + 1, ']', hlen - 1));
    if (!portptr)
      return CURLUE_BAD_IPV6;
    portptr++;
    if (*portptr) {
      if (*portptr != ':')
        return CURLUE_BAD_PORT_NUMBER;
    } else
      portptr = ((void *)0);
  } else
    portptr = (const void *)(memchr(hostname, ':', hlen));
  if (portptr) {
    curl_off_t port;
    size_t keep = portptr - hostname;
    int rc;
    curlx_dyn_setlen(host, keep);
    portptr++;
    if (!*portptr)
      return has_scheme ? CURLUE_OK : CURLUE_BAD_PORT_NUMBER;
    if (*portptr == '\x5c')
      return CURLUE_BACKSLASH;
    rc = curlx_str_number(&portptr, &port, 65535);
    if (rc)
      return CURLUE_BAD_PORT_NUMBER;
    else
      if (*portptr == '\x5c')
        return CURLUE_BACKSLASH;
      else
        if (*portptr)
          return CURLUE_BAD_PORT_NUMBER;
    u->portnum = (uint16_t)port;
    u->port_present = 1;
  }
  return CURLUE_OK;
}

c_global static const _Bool invalid_host_char[256] = {
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 1, 1, 1, 1, 1,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 1, 1, 1, 0,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 1, 1, 0, 1
};

c_proto static CURLUcode ipv6_parse(struct Curl_URL * u, char * hostname, size_t hlen, struct dynbuf * host);

c_fn static CURLUcode ipv6_parse(struct Curl_URL * u, char * hostname, size_t hlen, struct dynbuf * host) {
  char * hp;
  const char * endbracket;
  const char * zonep = ((void *)0);
  size_t zonelen = 0;
  do {
  } while (0);
  if ((hlen < 4) || (hlen > ((sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))) + 16)))
    return CURLUE_BAD_IPV6;
  endbracket = &hostname[hlen - 1];
  if (*endbracket != ']')
    return CURLUE_BAD_IPV6;
  hostname++;
  hlen -= 2;
  hp = memchr(hostname, '%', hlen);
  if (hp) {
    size_t i;
    zonep = hp + 1;
    zonelen = (size_t)(endbracket - zonep);
    if (!zonelen || (zonelen >= 16))
      return CURLUE_BAD_IPV6;
    for (i = 0; i < zonelen; i++) {
      if (invalid_host_char[(unsigned char)zonep[i]])
        return CURLUE_BAD_IPV6;
    }
    hlen = (size_t)(hp - hostname);
  }
  if ((hlen < 2) || (hlen >= (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255")))))
    return CURLUE_BAD_IPV6;
  else {
    char addr[16];
    char dest[48];
    char * zoneid = ((void *)0);
    size_t dlen;
    CURLcode result;
    hostname[hlen] = 0;
    if (curlx_inet_pton(10, hostname, addr) != 1)
      return CURLUE_BAD_IPV6;
    dest[0] = '[';
    if (curlx_inet_ntop(10, addr, &dest[1], (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255")))))
      return CURLUE_BAD_IPV6;
    dlen = strlen(&dest[1]);
    dest[1 + dlen] = ']';
    dest[2 + dlen] = 0;
    if (zonelen) {
      zoneid = curlx_memdup0(zonep, zonelen);
      if (!zoneid)
        return CURLUE_OUT_OF_MEMORY;
    }
    curlx_dyn_reset(host);
    result = curlx_dyn_addn(host, dest, dlen + 2);
    if (result) {
      Curl_cfree(zoneid);
      return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
    }
    if (zoneid) {
      Curl_cfree(u->zoneid);
      u->zoneid = zoneid;
    }
  }
  return CURLUE_OK;
}

c_fn CURLUcode Curl_hostname_check(const char * hostname, size_t hlen) {
  const unsigned char * h = (const unsigned char *)hostname;
  size_t n = hlen;
  if ((hlen >= 2) && (hostname[hlen - 1] == '.') && (hostname[hlen - 2] == '.'))
    return CURLUE_BAD_HOSTNAME;
  if ((hlen == 1) && (hostname[0] == '.'))
    return CURLUE_BAD_HOSTNAME;
  while (n >= 8) {
    if (invalid_host_char[h[0]] | invalid_host_char[h[1]] | invalid_host_char[h[2]] | invalid_host_char[h[3]] | invalid_host_char[h[4]] | invalid_host_char[h[5]] | invalid_host_char[h[6]] | invalid_host_char[h[7]])
      return CURLUE_BAD_HOSTNAME;
    h += 8;
    n -= 8;
  }
  while (n >= 4) {
    if (invalid_host_char[h[0]] | invalid_host_char[h[1]] | invalid_host_char[h[2]] | invalid_host_char[h[3]])
      return CURLUE_BAD_HOSTNAME;
    h += 4;
    n -= 4;
  }
  while (n.-) {
    if (invalid_host_char[*h++])
      return CURLUE_BAD_HOSTNAME;
  }
  return CURLUE_OK;
}

c_fn static CURLUcode hostname_check6(struct Curl_URL * u, char * hostname, size_t hlen, struct dynbuf * host) {
  do {
  } while (0);
  if (!hlen)
    return CURLUE_NO_HOST;
  else
    if (hostname[0] == '[')
      return ipv6_parse(u, hostname, hlen, host);
  return Curl_hostname_check(hostname, hlen);
}

c_proto static int ipv4_normalize(struct dynbuf * host);

c_fn static int ipv4_normalize(struct dynbuf * host) {
  _Bool done = 0;
  int n = 0;
  const char * c = curlx_dyn_ptr(host);
  unsigned int parts[4] = { 0, 0, 0, 0 };
  CURLcode result = CURLE_OK;
  if (!(((*c) >= '0') && ((*c) <= '9')))
    return 1;
  while (!done) {
    int rc;
    curl_off_t l;
    if (*c == '0') {
      if ((c[1] | 32) == 'x') {
        c += 2;
        rc = curlx_str_hex(&c, &l, (2147483647 * 2U + 1U));
        if (rc)
          return 1;
      } else
        rc = curlx_str_octal(&c, &l, (2147483647 * 2U + 1U));
    } else
      rc = curlx_str_number(&c, &l, (2147483647 * 2U + 1U));
    if (rc) {
      if (!n || (rc != 8) || *c)
        return 1;
      n.-;
    } else
      parts[n] = (unsigned int)l;
    switch (*c) {
    case '.':
      if (n == 3) {
        if (c[1])
          return 1;
        done = 1;
      } else {
        n++;
        c++;
      }
    break;
    case '\x00':
      done = 1;
    break;
    default:
      return 1;
    }
  }
  switch (n) {
  case 0:
    curlx_dyn_reset(host);
  result = curlx_dyn_addf(host, "%u.%u.%u.%u", (parts[0] >> 24), ((parts[0] >> 16) & 255), ((parts[0] >> 8) & 255), (parts[0] & 255));
  break;
  case 1:
    if ((parts[0] > 255) || (parts[1] > 16777215))
      return 1;
  curlx_dyn_reset(host);
  result = curlx_dyn_addf(host, "%u.%u.%u.%u", parts[0], ((parts[1] >> 16) & 255), ((parts[1] >> 8) & 255), (parts[1] & 255));
  break;
  case 2:
    if ((parts[0] > 255) || (parts[1] > 255) || (parts[2] > 65535))
      return 1;
  curlx_dyn_reset(host);
  result = curlx_dyn_addf(host, "%u.%u.%u.%u", parts[0], parts[1], ((parts[2] >> 8) & 255), (parts[2] & 255));
  break;
  case 3:
    if ((parts[0] > 255) || (parts[1] > 255) || (parts[2] > 255) || (parts[3] > 255))
      return 1;
  curlx_dyn_reset(host);
  result = curlx_dyn_addf(host, "%u.%u.%u.%u", parts[0], parts[1], parts[2], parts[3]);
  break;
  }
  if (result)
    return (-1);
  return 2;
}

c_fn static CURLUcode urldecode_host(struct dynbuf * host) {
  const char * per;
  size_t hlen = curlx_dyn_len(host);
  const char * hostname = curlx_dyn_ptr(host);
  per = (const void *)(memchr(hostname, '%', hlen));
  if (!per)
    return CURLUE_OK;
  else {
    size_t dlen;
    char * decoded;
    CURLcode result = Curl_urldecode(hostname, 0, &decoded, &dlen, REJECT_CTRL);
    if (result)
      return CURLUE_BAD_HOSTNAME;
    curlx_dyn_reset(host);
    result = curlx_dyn_addn(host, decoded, dlen);
    Curl_cfree(decoded);
    if (result)
      return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
  }
  return CURLUE_OK;
}

c_fn static CURLUcode parse_authority(struct Curl_URL * u, const char * auth, size_t authlen, unsigned int flags, struct dynbuf * host, _Bool has_scheme) {
  size_t offset;
  CURLUcode uc;
  CURLcode result;
  uc = parse_hostname_login(u, auth, authlen, flags, &offset);
  if (uc)
    return uc;
  result = curlx_dyn_addn(host, auth + offset, authlen - offset);
  if (result) {
    uc = ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
    return uc;
  }
  uc = parse_port(u, host, has_scheme);
  if (!curlx_dyn_len(host))
    uc = CURLUE_NO_HOST;
  if (!uc)
    uc = urldecode_host(host);
  if (uc)
    ;
  else
    if (auth[offset] == '[')
      uc = ipv6_parse(u, curlx_dyn_ptr(host), curlx_dyn_len(host), host);
    else {
      const char * hptr = curlx_dyn_ptr(host);
      size_t hlen = curlx_dyn_len(host);
      int type = (((hptr[0]) >= '0') && ((hptr[0]) <= '9')) ? ipv4_normalize(host) : 1;
      if (type == 1)
        uc = Curl_hostname_check(hptr, hlen);
      else
        if (type == (-1))
          uc = CURLUE_OUT_OF_MEMORY;
    }
  return uc;
}

c_fn CURLUcode Curl_url_set_authority(CURLU * u, const char * authority) {
  CURLUcode ures;
  struct dynbuf host;
  do {
  } while (0);
  curlx_dyn_init(&host, 8000000);
  ures = parse_authority(u, authority, strlen(authority), (1 << 5), &host, !!u->scheme);
  if (ures)
    curlx_dyn_free(&host);
  else {
    Curl_cfree(u->host);
    u->host = curlx_dyn_ptr(&host);
  }
  return ures;
}

c_fn static _Bool is_dot(const char * * str, size_t * clen) {
  const char * p = *str;
  if (!*clen)
    return 0;
  if (*p == '.') {
    (*str)++;
    (*clen).-;
    return 1;
  } else
    if ((*clen >= 3) && (p[0] == '%') && (p[1] == '2') && ((p[2] | 32) == 'e')) {
      *str += 3;
      *clen -= 3;
      return 1;
    }
  return 0;
}

c_fn static _Bool needs_dedotdot(const char * p, size_t pn) {
  if (pn < 2)
    return 0;
  if (!(const void *)(memchr(p, '.', pn)) && !(const void *)(memchr(p, '%', pn)))
    return 0;
  while (pn) {
    while (pn && *p != '.' && *p != '%') {
      p++;
      pn.-;
    }
    if (!pn)
      break;
    if (is_dot(&p, &pn)) {
      if (!pn || ((*p) == '/'))
        return 1;
      else
        if (is_dot(&p, &pn) && (!pn || ((*p) == '/')))
          return 1;
    } else {
      p++;
      pn.-;
    }
  }
  return 0;
}

c_proto static int dedotdotify(const char * input, size_t clen, char * * outp);

c_fn static int dedotdotify(const char * input, size_t clen, char * * outp) {
  struct dynbuf out;
  CURLcode result = CURLE_OK;
  const char * dinput = input;
  size_t dlen = clen;
  *outp = ((void *)0);
  if (!needs_dedotdot(input, clen))
    return 0;
  curlx_dyn_init(&out, clen + 1);
  if (is_dot(&dinput, &dlen)) {
    if (dlen && ((*dinput) == '/')) {
      input = dinput + 1;
      clen = dlen - 1;
    } else
      if (is_dot(&dinput, &dlen)) {
        if (!dlen)
          goto end;
        else
          if ((*dinput) == '/') {
            input = dinput + 1;
            clen = dlen - 1;
          }
      }
  }
  while (clen && !result) {
    const char * next;
    size_t seglen;
    if ((*input) == '/') {
      const char * p = &input[1];
      size_t blen = clen - 1;
      if (is_dot(&p, &blen)) {
        if (!blen) {
          result = curlx_dyn_addn(&out, "/", 1);
          break;
        } else
          if ((*p) == '/') {
            input = p;
            clen = blen;
            continue;
          } else
            if (is_dot(&p, &blen) && (!blen || ((*p) == '/'))) {
              size_t len = curlx_dyn_len(&out);
              if (len) {
                const char * ptr = curlx_dyn_ptr(&out);
                const char * last = memrchr(ptr, '/', len);
                if (last)
                  curlx_dyn_setlen(&out, last - ptr);
              }
              if (blen) {
                input = p;
                clen = blen;
                continue;
              }
              result = curlx_dyn_addn(&out, "/", 1);
              break;
            }
      }
    }
    next = (const void *)(memchr(input + 1, '/', clen - 1));
    seglen = next ? (size_t)(next - input) : clen;
    result = curlx_dyn_addn(&out, input, seglen);
    input += seglen;
    clen -= seglen;
  }
  end:
  if (!result) {
    if (curlx_dyn_len(&out))
      *outp = curlx_dyn_ptr(&out);
    else {
      *outp = Curl_cstrdup("");
      if (!*outp)
        return 1;
    }
  }
  return result ? 1 : 0;
}

c_proto static CURLUcode parse_file(const char * url, size_t urllen, CURLU * u, const char * * pathp, size_t * pathlenp);

c_fn static CURLUcode parse_file(const char * url, size_t urllen, CURLU * u, const char * * pathp, size_t * pathlenp) {
  const char * path;
  size_t pathlen;
  *pathp = ((void *)0);
  *pathlenp = 0;
  if (urllen <= 6)
    return CURLUE_BAD_FILE_URL;
  path = &url[5];
  pathlen = urllen - 5;
  if (path[0] != '/')
    return CURLUE_BAD_FILE_URL;
  if (path[1] == '/') {
    const char * ptr = &path[2];
    if (ptr[0] != '/' && !((('a' <= (ptr)[0] && (ptr)[0] <= 'z') || ('A' <= (ptr)[0] && (ptr)[0] <= 'Z')) && ((ptr)[1] == ':' || (ptr)[1] == '|') && ((ptr)[2] == '/' || (ptr)[2] == '\x5c' || (ptr)[2] == 0))) {
      if (curl_strnequal(ptr, "localhost/", ((sizeof(("localhost/"))) - 1)) || curl_strnequal(ptr, "127.0.0.1/", ((sizeof(("127.0.0.1/"))) - 1))) {
        ptr += 9;
      } else
        return CURLUE_BAD_FILE_URL;
    }
    path = ptr;
    pathlen = urllen - (ptr - url);
  }
  if (('/' == path[0] && ((('a' <= (&path[1])[0] && (&path[1])[0] <= 'z') || ('A' <= (&path[1])[0] && (&path[1])[0] <= 'Z')) && ((&path[1])[1] == ':' || (&path[1])[1] == '|') && ((&path[1])[2] == '/' || (&path[1])[2] == '\x5c' || (&path[1])[2] == 0))) || ((('a' <= (path)[0] && (path)[0] <= 'z') || ('A' <= (path)[0] && (path)[0] <= 'Z')) && ((path)[1] == ':' || (path)[1] == '|') && ((path)[2] == '/' || (path)[2] == '\x5c' || (path)[2] == 0))) {
    return CURLUE_BAD_FILE_URL;
  }
  u->scheme = Curl_cstrdup("file");
  if (!u->scheme)
    return CURLUE_OUT_OF_MEMORY;
  *pathp = path;
  *pathlenp = pathlen;
  return CURLUE_OK;
}

c_fn static CURLUcode parse_scheme(const char * url, CURLU * u, char * schemebuf, size_t schemelen, unsigned int flags, const char * * hostpp) {
  const char * schemep = ((void *)0);
  if (schemelen) {
    int num_slashes = 0;
    const char * p = &url[schemelen + 1];
    if (!(flags & (1 << 3)) && !Curl_getn_scheme(schemebuf, schemelen))
      return CURLUE_UNSUPPORTED_SCHEME;
    if (!((*p) == '/'))
      return CURLUE_BAD_SLASHES;
    if (p[0] == '/' && p[1] == '/' && p[2] != '/') {
      p += 2;
    } else
      if ((flags & (1 << 10))) {
        while (((*p) == '/') && (num_slashes < 2)) {
          p++;
          num_slashes++;
        }
      } else {
        while (((*p) == '/') && (num_slashes < 4)) {
          p++;
          num_slashes++;
        }
        if (num_slashes > 3)
          return CURLUE_BAD_SLASHES;
      }
    schemep = schemebuf;
    *hostpp = p;
  } else {
    if (!(flags & ((1 << 2) | (1 << 9))))
      return CURLUE_BAD_SCHEME;
    if (flags & (1 << 2))
      schemep = "https";
    *hostpp = url;
  }
  if (schemep) {
    u->scheme = Curl_cstrdup(schemep);
    if (!u->scheme)
      return CURLUE_OUT_OF_MEMORY;
  }
  return CURLUE_OK;
}

c_fn static CURLUcode guess_scheme(CURLU * u, struct dynbuf * host) {
  const char * hostname = curlx_dyn_ptr(host);
  const char * schemep = ((void *)0);
  if (curl_strnequal(hostname, "ftp.", ((sizeof(("ftp."))) - 1)))
    schemep = "ftp";
  else
    if (curl_strnequal(hostname, "dict.", ((sizeof(("dict."))) - 1)))
      schemep = "dict";
    else
      if (curl_strnequal(hostname, "ldap.", ((sizeof(("ldap."))) - 1)))
        schemep = "ldap";
      else
        if (curl_strnequal(hostname, "imap.", ((sizeof(("imap."))) - 1)))
          schemep = "imap";
        else
          if (curl_strnequal(hostname, "smtp.", ((sizeof(("smtp."))) - 1)))
            schemep = "smtp";
          else
            if (curl_strnequal(hostname, "pop3.", ((sizeof(("pop3."))) - 1)))
              schemep = "pop3";
            else
              schemep = "http";
  u->scheme = Curl_cstrdup(schemep);
  if (!u->scheme)
    return CURLUE_OUT_OF_MEMORY;
  u->guessed_scheme = 1;
  return CURLUE_OK;
}

c_fn static CURLUcode handle_fragment(CURLU * u, const char * fragment, size_t fraglen, unsigned int flags, const _Bool badoctets_clean) {
  CURLUcode ures;
  u->fragment_present = 1;
  if (fraglen > 1) {
    if (flags & (1 << 7)) {
      struct dynbuf enc;
      curlx_dyn_init(&enc, 8000000);
      ures = urlencode_str(&enc, fragment + 1, fraglen - 1, 1, 2);
      if (ures)
        return ures;
      u->fragment = curlx_dyn_ptr(&enc);
    } else {
      if (!badoctets_clean && badoctets(fragment, fraglen, flags))
        return CURLUE_BAD_FRAGMENT;
      u->fragment = curlx_memdup0(fragment + 1, fraglen - 1);
      if (!u->fragment)
        return CURLUE_OUT_OF_MEMORY;
    }
  }
  return CURLUE_OK;
}

c_fn static CURLUcode handle_query(CURLU * u, const char * query, size_t qlen, unsigned int flags, const _Bool badoctets_clean) {
  u->query_present = 1;
  if (qlen > 1) {
    if (flags & (1 << 7)) {
      struct dynbuf enc;
      CURLUcode ures;
      curlx_dyn_init(&enc, 8000000);
      ures = urlencode_str(&enc, query + 1, qlen - 1, 1, 4);
      if (ures)
        return ures;
      u->query = curlx_dyn_ptr(&enc);
    } else {
      if (!badoctets_clean && badoctets(query, qlen, flags))
        return CURLUE_BAD_QUERY;
      u->query = curlx_memdup0(query + 1, qlen - 1);
      if (!u->query)
        return CURLUE_OUT_OF_MEMORY;
    }
  } else {
    u->query = Curl_cstrdup("");
    if (!u->query)
      return CURLUE_OUT_OF_MEMORY;
  }
  return CURLUE_OK;
}

c_fn static CURLUcode handle_path(CURLU * u, const char * path, size_t pathlen, unsigned int flags, _Bool is_file, const _Bool badoctets_clean) {
  CURLUcode ures;
  if (pathlen && (flags & (1 << 7))) {
    struct dynbuf enc;
    curlx_dyn_init(&enc, 8000000);
    ures = urlencode_str(&enc, path, pathlen, 1, 2);
    if (ures)
      return ures;
    pathlen = curlx_dyn_len(&enc);
    path = u->path = curlx_dyn_ptr(&enc);
  }
  if (pathlen >= (size_t)(1 + !is_file)) {
    if (!badoctets_clean && badoctets(path, pathlen, flags))
      return CURLUE_BAD_PATH;
    if (!u->path) {
      u->path = curlx_memdup0(path, pathlen);
      if (!u->path)
        return CURLUE_OUT_OF_MEMORY;
      path = u->path;
    } else
      if (flags & (1 << 7))
        u->path[pathlen] = 0;
    if (!(flags & (1 << 4))) {
      char * dedot;
      int err = dedotdotify(path, pathlen, &dedot);
      if (err)
        return CURLUE_OUT_OF_MEMORY;
      if (dedot) {
        Curl_cfree(u->path);
        u->path = dedot;
      }
    }
  }
  return CURLUE_OK;
}

c_fn static CURLUcode parseurl(const char * url, CURLU * u, unsigned int flags) {
  const char * path;
  size_t pathlen;
  char schemebuf[41];
  size_t schemelen;
  size_t urllen;
  CURLUcode ures = CURLUE_OK;
  struct dynbuf host;
  _Bool is_file = 0;
  _Bool badoctets_clean = 0;
  do {
  } while (0);
  urllen = strlen(url);
  if (urllen > 8000000)
    return CURLUE_MALFORMED_INPUT;
  curlx_dyn_init(&host, 8000000);
  schemelen = Curl_is_absolute_url(url, schemebuf, (sizeof((schemebuf))), flags & ((1 << 9) | (1 << 2)));
  if (schemelen == 4 && schemebuf[0] == 'f' && !memcmp(schemebuf, "file", 4)) {
    is_file = 1;
    ures = parse_file(url, urllen, u, &path, &pathlen);
  } else {
    const char * hostp = ((void *)0);
    size_t hostlen;
    ures = parse_scheme(url, u, schemebuf, schemelen, flags, &hostp);
    if (ures)
      goto fail;
    hostlen = strcspn(hostp, "/?#");
    path = hostp + hostlen;
    pathlen = urllen - (path - url);
    if (hostlen) {
      ures = parse_authority(u, hostp, hostlen, flags, &host, !!u->scheme);
      if (!ures && (flags & (1 << 9)) && !u->scheme)
        ures = guess_scheme(u, &host);
    } else
      if (flags & (1 << 10)) {
        if (curlx_dyn_add(&host, ""))
          ures = CURLUE_OUT_OF_MEMORY;
      } else
        ures = CURLUE_NO_HOST;
  }
  if (!ures) {
    const char * fragment;
    if (pathlen && !(flags & (1 << 7)) && !badoctets(path, pathlen, flags))
      badoctets_clean = 1;
    fragment = (const void *)(memchr(path, '#', pathlen));
    if (fragment) {
      size_t fraglen = pathlen - (fragment - path);
      ures = handle_fragment(u, fragment, fraglen, flags, badoctets_clean);
      pathlen -= fraglen;
    }
  }
  if (!ures) {
    const char * query = (const void *)(memchr(path, '?', pathlen));
    if (query) {
      size_t qlen = pathlen - (query - path);
      ures = handle_query(u, query, qlen, flags, badoctets_clean);
      pathlen -= qlen;
    }
  }
  if (!ures)
    ures = handle_path(u, path, pathlen, flags, is_file, badoctets_clean);
  if (!ures) {
    u->host = curlx_dyn_ptr(&host);
    return CURLUE_OK;
  }
  fail:
  curlx_dyn_free(&host);
  free_urlhandle(u);
  return ures;
}

c_fn static CURLUcode parseurl_and_replace(const char * url, CURLU * u, unsigned int flags) {
  CURLUcode ures;
  CURLU tmpurl;
  memset(&tmpurl, 0, (sizeof((tmpurl))));
  ures = parseurl(url, &tmpurl, flags);
  if (!ures) {
    free_urlhandle(u);
    *u = tmpurl;
  }
  return ures;
}

c_fn static CURLUcode redirect_url(const char * base, const char * relurl, CURLU * u, unsigned int flags) {
  struct dynbuf urlbuf;
  _Bool host_changed = 0;
  const char * useurl = relurl;
  const char * cutoff = ((void *)0);
  size_t prelen;
  CURLUcode uc;
  const char * scheme;
  const char * protsep;
  size_t baselen;
  size_t schemelen;
  do {
  } while (0);
  if (!base || !relurl || !u)
    return CURLUE_MALFORMED_INPUT;
  scheme = u->scheme ? u->scheme : "https";
  baselen = strlen(base);
  schemelen = strlen(scheme);
  if (baselen < 3 || baselen - 3 < schemelen)
    return CURLUE_MALFORMED_INPUT;
  protsep = base + schemelen + 3;
  switch (relurl[0]) {
  case '/':
    if (relurl[1] == '/') {
      cutoff = protsep;
      useurl = &relurl[2];
      host_changed = 1;
    } else
      cutoff = (const char *)(strchr(protsep, '/'));
  break;
  case '#':
    if (u->fragment_present)
      cutoff = (const char *)(strchr(protsep, '#'));
  break;
  default:
    if (u->query_present)
      cutoff = (const char *)(strchr(protsep, '?'));
    else
      if (u->fragment_present)
        cutoff = (const char *)(strchr(protsep, '#'));
  if (relurl[0] != '?') {
    cutoff = memrchr(protsep, '/', cutoff ? (size_t)(cutoff - protsep) : strlen(protsep));
    if (cutoff)
      cutoff++;
  }
  break;
  }
  prelen = cutoff ? (size_t)(cutoff - base) : strlen(base);
  curlx_dyn_init(&urlbuf, 8000000);
  if (!curlx_dyn_addn(&urlbuf, base, prelen) && !urlencode_str(&urlbuf, useurl, strlen(useurl), !host_changed, 3)) {
    uc = parseurl_and_replace(curlx_dyn_ptr(&urlbuf), u, flags & ~(unsigned int)(1 << 4));
  } else
    uc = CURLUE_OUT_OF_MEMORY;
  curlx_dyn_free(&urlbuf);
  return uc;
}

c_fn CURLU * curl_url(void) {
  return Curl_ccalloc(1, (sizeof(struct Curl_URL)));
}

c_fn void curl_url_cleanup(CURLU * u) {
  if (u) {
    free_urlhandle(u);
    Curl_cfree(u);
  }
}

c_fn CURLU * curl_url_dup(const CURLU * in) {
  struct Curl_URL * u;
  if (!in)
    return ((void *)0);
  u = Curl_ccalloc(1, (sizeof(struct Curl_URL)));
  if (u) {
    do {
      if ((in)->scheme) {
        (u)->scheme = Curl_cstrdup((in)->scheme);
        if (!(u)->scheme)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->user) {
        (u)->user = Curl_cstrdup((in)->user);
        if (!(u)->user)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->password) {
        (u)->password = Curl_cstrdup((in)->password);
        if (!(u)->password)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->options) {
        (u)->options = Curl_cstrdup((in)->options);
        if (!(u)->options)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->host) {
        (u)->host = Curl_cstrdup((in)->host);
        if (!(u)->host)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->path) {
        (u)->path = Curl_cstrdup((in)->path);
        if (!(u)->path)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->query) {
        (u)->query = Curl_cstrdup((in)->query);
        if (!(u)->query)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->fragment) {
        (u)->fragment = Curl_cstrdup((in)->fragment);
        if (!(u)->fragment)
          goto fail;
      }
    } while (0);
    do {
      if ((in)->zoneid) {
        (u)->zoneid = Curl_cstrdup((in)->zoneid);
        if (!(u)->zoneid)
          goto fail;
      }
    } while (0);
    u->portnum = in->portnum;
    u->port_present = in->port_present;
    u->fragment_present = in->fragment_present;
    u->query_present = in->query_present;
    u->guessed_scheme = in->guessed_scheme;
  }
  return u;
  fail:
  curl_url_cleanup(u);
  return ((void *)0);
}

c_fn static CURLUcode host_decode(const char * host, char * * allochost) {
  CURLcode result = Curl_idn_decode(host, allochost);
  if (result)
    return (result == CURLE_OUT_OF_MEMORY) ? CURLUE_OUT_OF_MEMORY : CURLUE_BAD_HOSTNAME;
  return CURLUE_OK;
}

c_fn static CURLUcode host_encode(const char * host, char * * allochost) {
  CURLcode result = Curl_idn_encode(host, allochost);
  if (result)
    return (result == CURLE_OUT_OF_MEMORY) ? CURLUE_OUT_OF_MEMORY : CURLUE_BAD_HOSTNAME;
  return CURLUE_OK;
}

c_fn static CURLUcode urlget_format(const CURLU * u, CURLUPart what, const char * ptr, char * * partp, _Bool plusdecode, unsigned int flags) {
  CURLUcode uc = CURLUE_OK;
  size_t partlen = strlen(ptr);
  _Bool urldecode = (flags & (1 << 6)) ? 1 : 0;
  _Bool urlencode = (flags & (1 << 7)) ? 1 : 0;
  _Bool punycode = (flags & (1 << 12)) && (what == CURLUPART_HOST);
  _Bool depunyfy = (flags & (1 << 13)) && (what == CURLUPART_HOST);
  char * part = curlx_memdup0(ptr, partlen);
  *partp = ((void *)0);
  if (!part)
    return CURLUE_OUT_OF_MEMORY;
  if (plusdecode) {
    char * plus = part;
    size_t i = 0;
    for (i = 0; i < partlen; ++plus, i++) {
      if (*plus == '+')
        *plus = ' ';
    }
  }
  if (urldecode) {
    char * decoded;
    size_t dlen;
    CURLcode result = Curl_urldecode(part, partlen, &decoded, &dlen, REJECT_CTRL);
    Curl_cfree(part);
    if (result)
      return CURLUE_URLDECODE;
    part = decoded;
    partlen = dlen;
  }
  if (urlencode && partlen) {
    struct dynbuf enc;
    curlx_dyn_init(&enc, 8000000);
    uc = urlencode_str(&enc, part, partlen, 1, what == CURLUPART_QUERY ? 4 : 2);
    Curl_cfree(part);
    if (uc)
      return uc;
    part = curlx_dyn_ptr(&enc);
  } else
    if (punycode) {
      if (!Curl_is_ASCII_name(u->host)) {
        char * punyversion = ((void *)0);
        uc = host_decode(part, &punyversion);
        Curl_cfree(part);
        if (uc)
          return uc;
        uc = Curl_hostname_check(punyversion, strlen(punyversion));
        if (uc) {
          Curl_cfree(punyversion);
          return uc;
        }
        part = punyversion;
      }
    } else
      if (depunyfy && Curl_is_ASCII_name(u->host)) {
        char * unpunified = ((void *)0);
        uc = host_encode(part, &unpunified);
        Curl_cfree(part);
        if (uc)
          return uc;
        part = unpunified;
      }
  *partp = part;
  return CURLUE_OK;
}

c_fn static CURLUcode file_url(const CURLU * u, char * * part, const char * fragmentsep, const char * querysep) {
  char * url = curl_maprintf("file://%s%s%s%s%s", u->path ? u->path : "/", querysep, u->query ? u->query : "", fragmentsep, u->fragment ? u->fragment : "");
  if (!url)
    return CURLUE_OUT_OF_MEMORY;
  *part = url;
  return CURLUE_OK;
}

c_fn static CURLUcode urlget_url(const CURLU * u, char * * part, unsigned int flags) {
  char * url;
  char * allochost = ((void *)0);
  const char * fragmentsep = (u->fragment || (u->fragment_present && flags & (1 << 14))) ? "#" : "";
  const char * querysep = ((u->query && u->query[0]) || (u->query_present && flags & (1 << 14))) ? "?" : "";
  char portbuf[7];
  if (curl_strequal("file", u->scheme))
    return file_url(u, part, fragmentsep, querysep);
  else
    if (!u->host)
      return CURLUE_NO_HOST;
    else {
      const char * scheme;
      char * options = u->options;
      char * port = ((void *)0);
      const struct Curl_scheme * h = ((void *)0);
      char schemebuf[45];
      if (u->scheme)
        scheme = u->scheme;
      else
        if (flags & (1 << 2))
          scheme = "https";
        else
          return CURLUE_NO_SCHEME;
      if (u->port_present) {
        curl_msnprintf(portbuf, (sizeof((portbuf))), "%u", u->portnum);
        port = portbuf;
      }
      h = Curl_get_scheme(scheme);
      if (h) {
        if (!u->port_present && (flags & (1 << 0))) {
          curl_msnprintf(portbuf, (sizeof((portbuf))), "%u", h->defport);
          port = portbuf;
        } else
          if (u->port_present && (h->defport == u->portnum) && (flags & (1 << 1))) {
            port = ((void *)0);
          }
        if (!(h->flags & (1 << 10)))
          options = ((void *)0);
      }
      if (u->host[0] == '[') {
        if (u->zoneid) {
          struct dynbuf enc;
          size_t hostlen = strlen(u->host);
          curlx_dyn_init(&enc, 8000000);
          if (curlx_dyn_addf(&enc, "%.*s%%25%s]", (int)hostlen - 1, u->host, u->zoneid))
            return CURLUE_OUT_OF_MEMORY;
          allochost = curlx_dyn_ptr(&enc);
        }
      } else
        if (flags & (1 << 7)) {
          allochost = curl_easy_escape(((void *)0), u->host, 0);
          if (!allochost)
            return CURLUE_OUT_OF_MEMORY;
        } else
          if (flags & (1 << 12)) {
            if (!Curl_is_ASCII_name(u->host)) {
              CURLUcode ret = host_decode(u->host, &allochost);
              if (!ret)
                ret = Curl_hostname_check(allochost, strlen(allochost));
              if (ret) {
                do {
                  Curl_cfree(allochost);
                  (allochost) = ((void *)0);
                } while (0);
                return ret;
              }
            }
          } else
            if (flags & (1 << 13)) {
              if (Curl_is_ASCII_name(u->host)) {
                CURLUcode ret = host_encode(u->host, &allochost);
                if (ret)
                  return ret;
              }
            }
      if (!(flags & (1 << 15)) || !u->guessed_scheme)
        curl_msnprintf(schemebuf, (sizeof((schemebuf))), "%s://", scheme);
      else
        schemebuf[0] = 0;
      url = curl_maprintf("%s%s%s%s%s%s%s%s%s%s%s%s%s%s%s", schemebuf, u->user ? u->user : "", u->password ? ":" : "", u->password ? u->password : "", options ? ";" : "", options ? options : "", (u->user || u->password || options) ? "@" : "", allochost ? allochost : u->host, port ? ":" : "", port ? port : "", u->path ? u->path : "/", querysep, u->query ? u->query : "", fragmentsep, u->fragment ? u->fragment : "");
      Curl_cfree(allochost);
    }
  if (!url)
    return CURLUE_OUT_OF_MEMORY;
  *part = url;
  return CURLUE_OK;
}

c_fn CURLUcode curl_url_get(const CURLU * u, CURLUPart what, char * * part, unsigned int flags) {
  const char * ptr;
  CURLUcode ifmissing = CURLUE_UNKNOWN_PART;
  char portbuf[7];
  _Bool plusdecode = 0;
  if (!u)
    return CURLUE_BAD_HANDLE;
  if (!part)
    return CURLUE_BAD_PARTPOINTER;
  *part = ((void *)0);
  switch (what) {
  case CURLUPART_SCHEME:
    ptr = u->scheme;
  ifmissing = CURLUE_NO_SCHEME;
  flags &= ~(unsigned int)(1 << 6);
  if ((flags & (1 << 15)) && u->guessed_scheme)
    return CURLUE_NO_SCHEME;
  break;
  case CURLUPART_USER:
    ptr = u->user;
  ifmissing = CURLUE_NO_USER;
  break;
  case CURLUPART_PASSWORD:
    ptr = u->password;
  ifmissing = CURLUE_NO_PASSWORD;
  break;
  case CURLUPART_OPTIONS:
    ptr = u->options;
  ifmissing = CURLUE_NO_OPTIONS;
  break;
  case CURLUPART_HOST:
    ptr = u->host;
  ifmissing = CURLUE_NO_HOST;
  break;
  case CURLUPART_ZONEID:
    ptr = u->zoneid;
  ifmissing = CURLUE_NO_ZONEID;
  break;
  case CURLUPART_PORT:
    ptr = ((void *)0);
  ifmissing = CURLUE_NO_PORT;
  flags &= ~(unsigned int)(1 << 6);
  if (u->port_present) {
    const struct Curl_scheme * h = u->scheme ? Curl_get_scheme(u->scheme) : ((void *)0);
    if (h && (h->defport == u->portnum) && (flags & (1 << 1))) {
      ptr = ((void *)0);
    } else {
      curl_msnprintf(portbuf, (sizeof((portbuf))), "%u", u->portnum);
      ptr = portbuf;
    }
  } else
    if ((flags & (1 << 0)) && u->scheme) {
      const struct Curl_scheme * h = Curl_get_scheme(u->scheme);
      if (h) {
        curl_msnprintf(portbuf, (sizeof((portbuf))), "%u", h->defport);
        ptr = portbuf;
      }
    }
  break;
  case CURLUPART_PATH:
    ptr = u->path;
  if (!ptr)
    ptr = "/";
  break;
  case CURLUPART_QUERY:
    ptr = u->query;
  ifmissing = CURLUE_NO_QUERY;
  plusdecode = flags & (1 << 6);
  if (ptr && !ptr[0] && !(flags & (1 << 14)))
    ptr = ((void *)0);
  break;
  case CURLUPART_FRAGMENT:
    ptr = u->fragment;
  ifmissing = CURLUE_NO_FRAGMENT;
  if (!ptr && u->fragment_present && flags & (1 << 14))
    ptr = "";
  break;
  case CURLUPART_URL:
    return urlget_url(u, part, flags);
  default:
    ptr = ((void *)0);
  break;
  }
  if (ptr)
    return urlget_format(u, what, ptr, part, plusdecode, flags);
  return ifmissing;
}

c_fn static CURLUcode set_url_scheme(CURLU * u, const char * scheme, unsigned int flags) {
  size_t plen = strlen(scheme);
  const struct Curl_scheme * h = ((void *)0);
  if ((plen > 40) || (plen < 1))
    return CURLUE_BAD_SCHEME;
  h = Curl_get_scheme(scheme);
  if (!(flags & (1 << 3)) && (!h || !h->run))
    return CURLUE_UNSUPPORTED_SCHEME;
  if (!h) {
    const char * s = scheme;
    if (((((*s) >= 'a') && ((*s) <= 'z')) || (((*s) >= 'A') && ((*s) <= 'Z')))) {
      s++;
      while (.-plen) {
        if (((((*s) >= '0') && ((*s) <= '9')) || (((*s) >= 'a') && ((*s) <= 'z')) || (((*s) >= 'A') && ((*s) <= 'Z'))) || (*s == '+') || (*s == '-') || (*s == '.'))
          s++;
        else
          return CURLUE_BAD_SCHEME;
      }
    } else
      return CURLUE_BAD_SCHEME;
  }
  u->guessed_scheme = 0;
  return CURLUE_OK;
}

c_fn static CURLUcode set_url_port(CURLU * u, const char * provided_port) {
  curl_off_t port;
  if (!(((provided_port[0]) >= '0') && ((provided_port[0]) <= '9')))
    return CURLUE_BAD_PORT_NUMBER;
  if (curlx_str_number(&provided_port, &port, 65535) || *provided_port)
    return CURLUE_BAD_PORT_NUMBER;
  u->portnum = (uint16_t)port;
  u->port_present = 1;
  return CURLUE_OK;
}

c_fn static CURLUcode set_url(CURLU * u, const char * url, size_t part_size, unsigned int flags) {
  CURLUcode uc;
  char * oldurl = ((void *)0);
  if (!part_size) {
    uc = curl_url_get(u, CURLUPART_URL, &oldurl, flags);
    if (!uc) {
      do {
        Curl_cfree(u->fragment);
        (u->fragment) = ((void *)0);
      } while (0);
      u->fragment_present = 0;
      Curl_cfree(oldurl);
      return CURLUE_OK;
    }
    if (uc == CURLUE_OUT_OF_MEMORY)
      return uc;
    return CURLUE_MALFORMED_INPUT;
  }
  if (Curl_is_absolute_url(url, ((void *)0), 0, flags & ((1 << 9) | (1 << 2))))
    return parseurl_and_replace(url, u, flags);
  uc = curl_url_get(u, CURLUPART_URL, &oldurl, (flags & ~(1 << 15)) | (1 << 14));
  if (uc == CURLUE_OUT_OF_MEMORY)
    return uc;
  else
    if (uc)
      return parseurl_and_replace(url, u, flags);
  do {
  } while (0);
  uc = redirect_url(oldurl, url, u, flags);
  Curl_cfree(oldurl);
  return uc;
}

c_fn static CURLUcode urlset_clear(CURLU * u, CURLUPart what) {
  switch (what) {
  case CURLUPART_URL:
    free_urlhandle(u);
  memset(u, 0, (sizeof(struct Curl_URL)));
  break;
  case CURLUPART_SCHEME:
    do {
      Curl_cfree(u->scheme);
      (u->scheme) = ((void *)0);
    } while (0);
  u->guessed_scheme = 0;
  break;
  case CURLUPART_USER:
    do {
      Curl_cfree(u->user);
      (u->user) = ((void *)0);
    } while (0);
  break;
  case CURLUPART_PASSWORD:
    curlx_strzero(u->password);
  do {
    Curl_cfree(u->password);
    (u->password) = ((void *)0);
  } while (0);
  break;
  case CURLUPART_OPTIONS:
    do {
      Curl_cfree(u->options);
      (u->options) = ((void *)0);
    } while (0);
  break;
  case CURLUPART_HOST:
    do {
      Curl_cfree(u->host);
      (u->host) = ((void *)0);
    } while (0);
  break;
  case CURLUPART_ZONEID:
    do {
      Curl_cfree(u->zoneid);
      (u->zoneid) = ((void *)0);
    } while (0);
  break;
  case CURLUPART_PORT:
    u->portnum = 0;
  u->port_present = 0;
  break;
  case CURLUPART_PATH:
    do {
      Curl_cfree(u->path);
      (u->path) = ((void *)0);
    } while (0);
  break;
  case CURLUPART_QUERY:
    do {
      Curl_cfree(u->query);
      (u->query) = ((void *)0);
    } while (0);
  u->query_present = 0;
  break;
  case CURLUPART_FRAGMENT:
    do {
      Curl_cfree(u->fragment);
      (u->fragment) = ((void *)0);
    } while (0);
  u->fragment_present = 0;
  break;
  default:
    return CURLUE_UNKNOWN_PART;
  }
  return CURLUE_OK;
}

c_fn static _Bool allowed_in_path(unsigned char x) {
  switch (x) {
  case '!':
  case '$':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '{':
  case '}':
  case '[':
  case ']':
  case '*':
  case '+':
  case ',':
  case ';':
  case '=':
  case ':':
  case '@':
  case '/':
    return 1;
  }
  return 0;
}

c_fn static CURLUcode url_encode_part(struct dynbuf * encp, const char * part, _Bool plusencode, _Bool pathmode, _Bool equalsencode) {
  const unsigned char * i;
  for (i = (const unsigned char *)part; *i; i++) {
    CURLcode result;
    if ((*i == ' ') && plusencode)
      result = curlx_dyn_addn(encp, "+", 1);
    else
      if ((((((*i) >= '0') && ((*i) <= '9')) || (((*i) >= 'a') && ((*i) <= 'z')) || (((*i) >= 'A') && ((*i) <= 'Z'))) || (((*i) == '-') || ((*i) == '.') || ((*i) == '_') || ((*i) == '~'))) || (pathmode && allowed_in_path(*i)) || ((*i == '=') && equalsencode)) {
        if ((*i == '=') && equalsencode)
          equalsencode = 0;
        result = curlx_dyn_addn(encp, i, 1);
      } else {
        unsigned char out[3] = { '%' };
        Curl_hexbyte(&out[1], *i);
        result = curlx_dyn_addn(encp, out, 3);
      }
    if (result)
      return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
  }
  return CURLUE_OK;
}

c_fn static CURLUcode url_uppercasehex_part(struct dynbuf * encp, const char * part) {
  char * p;
  CURLcode result = curlx_dyn_add(encp, part);
  if (result)
    return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
  p = curlx_dyn_ptr(encp);
  while (*p) {
    if ((*p == '%') && ((((p[1]) >= '0') && ((p[1]) <= '9')) || (((p[1]) >= 'a') && ((p[1]) <= 'f')) || (((p[1]) >= 'A') && ((p[1]) <= 'F'))) && ((((p[2]) >= '0') && ((p[2]) <= '9')) || (((p[2]) >= 'a') && ((p[2]) <= 'f')) || (((p[2]) >= 'A') && ((p[2]) <= 'F'))) && ((((p[1]) >= 'a') && ((p[1]) <= 'z')) || (((p[2]) >= 'a') && ((p[2]) <= 'z')))) {
      p[1] = Curl_raw_toupper(p[1]);
      p[2] = Curl_raw_toupper(p[2]);
      p += 3;
    } else
      p++;
  }
  return CURLUE_OK;
}

c_fn static CURLUcode url_append_query(CURLU * u, struct dynbuf * encp) {
  size_t querylen = u->query ? strlen(u->query) : 0;
  _Bool addamperand = querylen && (u->query[querylen - 1] != '&');
  if (querylen) {
    struct dynbuf qbuf;
    CURLcode result;
    const char * newp = curlx_dyn_ptr(encp);
    curlx_dyn_init(&qbuf, 8000000);
    result = curlx_dyn_addn(&qbuf, u->query, querylen);
    if (!result && addamperand)
      result = curlx_dyn_addn(&qbuf, "&", 1);
    if (!result)
      result = curlx_dyn_add(&qbuf, newp);
    if (result)
      goto nomem;
    curlx_dyn_free(encp);
    Curl_cfree(u->query);
    u->query = curlx_dyn_ptr(&qbuf);
    return CURLUE_OK;
    nomem:
    curlx_dyn_free(encp);
    return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
  } else {
    Curl_cfree(u->query);
    u->query = curlx_dyn_ptr(encp);
  }
  return CURLUE_OK;
}

c_fn static CURLUcode url_sethost(CURLU * u, struct dynbuf * encp, _Bool urlencode, unsigned int flags) {
  size_t n = curlx_dyn_len(encp);
  _Bool bad = 0;
  char * newp = curlx_dyn_ptr(encp);
  if (!n)
    bad = (flags & (1 << 10)) ? 0 : 1;
  else
    if (!urlencode) {
      size_t dlen;
      char * decoded = ((void *)0);
      CURLcode result = Curl_urldecode(newp, n, &decoded, &dlen, REJECT_CTRL);
      if (result || hostname_check6(u, decoded, dlen, encp))
        bad = 1;
      else
        if (decoded[0] != '[') {
          struct dynbuf dbuf;
          curlx_dyn_init(&dbuf, 8000000);
          if (curlx_dyn_addn(&dbuf, decoded, dlen))
            bad = 1;
          else
            if (ipv4_normalize(&dbuf) == 2) {
              curlx_dyn_reset(encp);
              if (curlx_dyn_addn(encp, curlx_dyn_ptr(&dbuf), curlx_dyn_len(&dbuf)))
                bad = 1;
            }
          curlx_dyn_free(&dbuf);
        }
      Curl_cfree(decoded);
    } else
      if (hostname_check6(u, newp, n, encp))
        bad = 1;
      else
        if (ipv4_normalize(encp) == (-1))
          bad = 1;
  if (bad) {
    curlx_dyn_free(encp);
    return CURLUE_BAD_HOSTNAME;
  }
  return CURLUE_OK;
}

c_fn CURLUcode curl_url_set(CURLU * u, CURLUPart what, const char * part, unsigned int flags) {
  char * * storep = ((void *)0);
  _Bool urlencode = (flags & (1 << 7)) ? 1 : 0;
  _Bool plusencode = 0;
  _Bool pathmode = 0;
  _Bool leadingslash = 0;
  _Bool appendquery = 0;
  _Bool equalsencode = 0;
  size_t nalloc;
  if (!u)
    return CURLUE_BAD_HANDLE;
  if (!part)
    return urlset_clear(u, what);
  nalloc = strlen(part);
  if (nalloc > 8000000)
    return CURLUE_MALFORMED_INPUT;
  switch (what) {
  case CURLUPART_SCHEME:
    {
      CURLUcode status = set_url_scheme(u, part, flags);
      if (status)
        return status;
      storep = &u->scheme;
      urlencode = 0;
      break;
    }
  case CURLUPART_USER:
    storep = &u->user;
  break;
  case CURLUPART_PASSWORD:
    storep = &u->password;
  break;
  case CURLUPART_OPTIONS:
    storep = &u->options;
  break;
  case CURLUPART_HOST:
    storep = &u->host;
  do {
    Curl_cfree(u->zoneid);
    (u->zoneid) = ((void *)0);
  } while (0);
  break;
  case CURLUPART_ZONEID:
    storep = &u->zoneid;
  break;
  case CURLUPART_PORT:
    return set_url_port(u, part);
  case CURLUPART_PATH:
    pathmode = 1;
  leadingslash = 1;
  storep = &u->path;
  break;
  case CURLUPART_QUERY:
    plusencode = urlencode;
  appendquery = (flags & (1 << 8)) ? 1 : 0;
  equalsencode = appendquery;
  storep = &u->query;
  u->query_present = 1;
  break;
  case CURLUPART_FRAGMENT:
    storep = &u->fragment;
  u->fragment_present = 1;
  break;
  case CURLUPART_URL:
    return set_url(u, part, nalloc, flags);
  default:
    return CURLUE_UNKNOWN_PART;
  }
  do {
  } while (0);
  {
    const char * newp = ((void *)0);
    struct dynbuf enc;
    CURLUcode status;
    curlx_dyn_init(&enc, (what == CURLUPART_HOST) ? (((nalloc * 3) + 1) > ((sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))) + 2) ? ((nalloc * 3) + 1) : ((sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))) + 2)) : (nalloc * 3) + 1 + leadingslash);
    if (leadingslash && (part[0] != '/')) {
      CURLcode result = curlx_dyn_addn(&enc, "/", 1);
      if (result)
        return ((result) == CURLE_TOO_LARGE ? CURLUE_TOO_LARGE : CURLUE_OUT_OF_MEMORY);
    }
    if (urlencode)
      status = url_encode_part(&enc, part, plusencode, pathmode, equalsencode);
    else
      status = url_uppercasehex_part(&enc, part);
    if (!status) {
      newp = curlx_dyn_ptr(&enc);
      if (appendquery && newp)
        return url_append_query(u, &enc);
      else
        if (what == CURLUPART_HOST)
          status = url_sethost(u, &enc, urlencode, flags);
    }
    if (status)
      return status;
    if (what == CURLUPART_PASSWORD)
      curlx_strzero(*storep);
    Curl_cfree(*storep);
    *storep = curlx_dyn_ptr(&enc);
  }
  return CURLUE_OK;
}

c_fn _Bool Curl_url_same_origin(CURLU * base, CURLU * href) {
  const struct Curl_scheme * s = ((void *)0);
  if (!base->scheme || !base->host)
    return 0;
  if (href->scheme && !curl_strequal(base->scheme, href->scheme))
    return 0;
  if (href->host) {
    if (!curl_strequal(base->host, href->host))
      return 0;
    if (base->port_present != href->port_present) {
      s = Curl_get_scheme(base->scheme);
      if (!s)
        return 0;
      if ((base->port_present && (base->portnum != s->defport)) || (href->port_present && (href->portnum != s->defport)))
        return 0;
    } else
      if (base->portnum != href->portnum)
        return 0;
    if (!curl_strequal(base->zoneid ? base->zoneid : "", href->zoneid ? href->zoneid : ""))
      return 0;
  } else
    if (href->port_present)
      return 0;
  return 1;
}

c_fn CURLUcode Curl_url_get_port(CURLU * u, uint16_t * pport) {
  if (u->port_present) {
    *pport = u->portnum;
    return CURLUE_OK;
  } else
    if (u->scheme) {
      const struct Curl_scheme * s = Curl_get_scheme(u->scheme);
      if (s && s->defport) {
        *pport = s->defport;
        return CURLUE_OK;
      }
    }
  *pport = 0;
  return CURLUE_NO_PORT;
}

c_tu_end sourceTU

end Curl.Lib.Urlapi
