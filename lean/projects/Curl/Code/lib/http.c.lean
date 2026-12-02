import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Http

open C99

c_tu_begin sourceTU "lib/http.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef __int32_t int32_t;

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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax);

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

c_pp "CURLcode curl_mime_headers(curl_mimepart *, struct curl_slist *, int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_headers(curl_mimepart * part, struct curl_slist * headers, int take_ownership);

c_pp "void curl_free(void *) __attribute__((visibility(\"default\")));"
c_proto void curl_free(void * p);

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

c_typedef enum { CURL_LOCK_DATA_NONE = 0, CURL_LOCK_DATA_SHARE, CURL_LOCK_DATA_COOKIE, CURL_LOCK_DATA_DNS, CURL_LOCK_DATA_SSL_SESSION, CURL_LOCK_DATA_CONNECT, CURL_LOCK_DATA_PSL, CURL_LOCK_DATA_HSTS, CURL_LOCK_DATA_LAST } curl_lock_data;

c_typedef enum { CURL_LOCK_ACCESS_NONE = 0, CURL_LOCK_ACCESS_SHARED = 1, CURL_LOCK_ACCESS_SINGLE = 2, CURL_LOCK_ACCESS_LAST } curl_lock_access;

c_typedef void (*curl_lock_function)(CURL *, curl_lock_data, curl_lock_access, void *);

c_typedef void (*curl_unlock_function)(CURL *, curl_lock_data, void *);

c_typedef enum { CURLSHE_OK, CURLSHE_BAD_OPTION, CURLSHE_IN_USE, CURLSHE_INVALID, CURLSHE_NOMEM, CURLSHE_NOT_BUILT_IN, CURLSHE_LAST } CURLSHcode;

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

c_pp "const char * curl_url_strerror(CURLUcode) __attribute__((visibility(\"default\")));"
c_proto const char * curl_url_strerror(CURLUcode error);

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

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto timediff_t curlx_ptimediff_ms(const struct curltime * newer, const struct curltime * older);

c_proto CURLcode curlx_gmtime(time_t intime, struct tm * store);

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

c_proto void Curl_llist_destroy(struct Curl_llist * list, void * user);

c_proto struct Curl_llist_node * Curl_llist_head(const struct Curl_llist * list);

c_proto void * Curl_node_elem(const struct Curl_llist_node * n);

c_proto struct Curl_llist_node * Curl_node_next(const struct Curl_llist_node * n);

c_struct Cookie {
  struct Curl_llist_node node;
  struct Curl_llist_node getnode;
  char * name;
  char * value;
  char * path;
  char * domain;
  curl_off_t expires;
  unsigned int creationtime;
  curl_bit tailmatch : 1;
  curl_bit secure : 1;
  curl_bit livecookie : 1;
  curl_bit httponly : 1;
  curl_bit prefix_secure : 1;
  curl_bit prefix_host : 1;
  char buf[1];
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

c_proto _Bool Curl_secure_context(struct Curl_easy * data, const char * host, const size_t hlen);

c_proto CURLcode Curl_cookie_add(struct Curl_easy * data, struct CookieInfo * ci, const char * lineptr, const char * domain, const char * path, const int flags);

c_proto CURLcode Curl_cookie_getlist(struct Curl_easy * data, _Bool * okay, const char * hostp, struct Curl_llist * list);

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

c_proto const char * Curl_conn_cf_get_alpn_negotiated(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto _Bool Curl_conn_is_ssl(struct connectdata * conn);

c_proto uint8_t Curl_conn_http_version(struct Curl_easy * data, struct connectdata * conn);

c_proto uint8_t Curl_conn_cf_http_version(struct Curl_easy * data, struct Curl_cfilter * cf);

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto void Curl_bufref_set(struct bufref * br, const void * ptr, size_t len, void (*dtor)(void *));

c_proto const char * Curl_bufref_ptr(const struct bufref * br);

c_proto void Curl_bufref_free(struct bufref * br);

c_proto CURLcode Curl_getformdata(CURL * data, curl_mimepart * finalform, struct curl_httppost * post, curl_read_callback fread_func);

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

c_proto char * curlx_dyn_take(struct dynbuf * s, size_t * plen);

c_fwd struct connectdata;

c_fwd struct Curl_cwtype;

c_fwd struct Curl_crtype;

c_proto CURLcode Curl_httpchunk_add_reader(struct Curl_easy * data);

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

c_proto int curlx_str_until(const char * * linep, struct Curl_str * out, const size_t max, char delim);

c_proto int curlx_str_untilnl(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_quotedword(const char * * linep, struct Curl_str * out, const size_t max);

c_proto int curlx_str_single(const char * * linep, char byte);

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_numblanks(const char * * str, curl_off_t * num);

c_proto int curlx_str_newline(const char * * linep);

c_proto int curlx_str_casecompare(struct Curl_str * str, const char * check);

c_proto int curlx_str_casecompare2(struct Curl_str * str, const char * check, size_t clen);

c_proto int curlx_str_cmp(struct Curl_str * str, const char * check);

c_proto int curlx_str_cspn(const char * * linep, struct Curl_str * out, const char * reject);

c_proto void curlx_str_trimblanks(struct Curl_str * out);

c_proto void curlx_str_passblanks(const char * * linep);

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

c_proto _Bool Curl_peer_equal(struct Curl_peer * p1, struct Curl_peer * p2);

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

c_proto CURLcode Curl_dynhds_add(struct dynhds * dynhds, const char * name, size_t namelen, const char * value, size_t valuelen);

c_typedef_fn CURLcode Curl_dynhds_hd_cb(void *, struct Curl_str *, struct Curl_str *, const char *);

c_proto CURLcode Curl_dynhds_add_slist(struct dynhds * dynhds, struct curl_slist * headers, Curl_dynhds_hd_cb * hd_cb, void * user_data);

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

c_enum expect100 { EXP100_SEND_DATA, EXP100_AWAITING_CONTINUE, EXP100_SENDING_REQUEST, EXP100_FAILED };

c_enum upgrade101 { UPGR101_NONE, UPGR101_WS, UPGR101_H2, UPGR101_RECEIVED };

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

c_proto CURLcode Curl_req_soft_reset(struct SingleRequest * req, struct Curl_easy * data);

c_proto CURLcode Curl_req_send(struct Curl_easy * data, struct dynbuf * req, unsigned char httpversion);

c_proto _Bool Curl_req_done_sending(struct Curl_easy * data);

c_proto _Bool Curl_req_want_send(struct Curl_easy * data);

c_proto _Bool Curl_req_sendbuf_empty(struct Curl_easy * data);

c_proto CURLcode Curl_req_abort_sending(struct Curl_easy * data);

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

c_proto const char * Curl_u8_strset_get(struct u8_strset * set, uint8_t id);

c_fwd struct Curl_easy;

c_fwd struct Curl_resolv_async;

c_fwd struct Curl_multi;

c_fwd struct easy_pollset;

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

c_fwd struct easy_pollset;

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

c_fwd struct easy_pollset;

c_fwd struct Curl_multi;

c_enum alpnid { ALPN_none = 0, ALPN_h1 = (1L << 3), ALPN_h2 = (1L << 4), ALPN_h3 = (1L << 5) };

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

c_enum mimestrategy { MIMESTRATEGY_MAIL, MIMESTRATEGY_FORM, MIMESTRATEGY_LAST };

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

c_proto void Curl_mime_cleanpart(struct curl_mimepart * part);

c_proto CURLcode Curl_mime_prepare_headers(struct Curl_easy * data, struct curl_mimepart * part, const char * contenttype, const char * disposition, enum mimestrategy strategy);

c_proto CURLcode Curl_creader_set_mime(struct Curl_easy * data, curl_mimepart * part);

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct easy_pollset;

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

c_global extern const struct Curl_scheme Curl_scheme_ftp;

c_global extern const struct Curl_scheme Curl_scheme_http;

c_typedef enum { HTTPREQ_GET, HTTPREQ_POST, HTTPREQ_POST_FORM, HTTPREQ_POST_MIME, HTTPREQ_PUT, HTTPREQ_HEAD } Curl_HttpReq;

c_typedef unsigned char http_majors;

c_global extern const struct Curl_protocol Curl_protocol_http;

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

c_proto void Curl_http_neg_init(struct Curl_easy * data, struct http_negotiation * neg);

c_proto CURLcode Curl_bump_headersize(struct Curl_easy * data, size_t delta, _Bool connect_only);

c_proto _Bool Curl_compareheader(const char * headerline, const char * header, const size_t hlen, const char * content, const size_t clen);

c_proto char * Curl_copy_header_value(const char * header);

c_proto char * Curl_checkProxyheaders(struct Curl_easy * data, const struct connectdata * conn, const char * thisheader, const size_t thislen);

c_proto CURLcode Curl_add_timecondition(struct Curl_easy * data, struct dynbuf * req);

c_proto CURLcode Curl_add_custom_headers(struct Curl_easy * data, int httpversion, struct dynbuf * req);

c_proto void Curl_http_to_fold(struct dynbuf * bf);

c_proto void Curl_http_method(struct Curl_easy * data, const char * * method, Curl_HttpReq * reqp);

c_proto CURLcode Curl_http_setup_conn(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_http_setup_filters(struct Curl_easy * data, struct Curl_cfilter * cf);

c_proto CURLcode Curl_http(struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_http_done(struct Curl_easy * data, CURLcode status, _Bool premature);

c_proto CURLcode Curl_http_doing_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_http_perform_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_http_write_resp(struct Curl_easy * data, const char * buf, size_t blen, _Bool is_eos);

c_proto CURLcode Curl_http_write_resp_hd(struct Curl_easy * data, const char * hd, size_t hdlen, _Bool is_eos);

c_proto CURLcode Curl_verify_header(struct Curl_easy * data, const char * hd, size_t hdlen);

c_proto CURLcode Curl_http_input_auth(struct Curl_easy * data, _Bool proxy, const char * auth);

c_proto CURLcode Curl_http_auth_act(struct Curl_easy * data);

c_proto CURLcode Curl_http_follow(struct Curl_easy * data, const char * newurl, followtype type);

c_proto CURLcode Curl_http_write_resp_hds(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed);

c_proto CURLcode Curl_http_output_auth(struct Curl_easy * data, struct connectdata * conn, Curl_HttpReq httpreq, const char * method, const char * path, const char * query, _Bool is_connect);

c_proto CURLcode Curl_http_decode_status(int32_t * pstatus, const char * s, size_t len);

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

c_proto CURLcode Curl_http_req_to_h2(struct dynhds * h2_headers, struct httpreq * req, struct Curl_easy * data);

c_struct http_resp {
  int status;
  char * description;
  struct dynhds headers;
  struct dynhds trailers;
  struct http_resp * prev;
};

c_proto CURLcode Curl_http_resp_make(struct http_resp * * presp, int status, const char * description);

c_proto void Curl_http_resp_free(struct http_resp * resp);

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

c_fwd struct Curl_share;

c_struct cshutdn {
  struct ptrarray conns;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct easy_pollset;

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

c_fwd struct easy_pollset;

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

c_typedef enum { EXPIRE_100_TIMEOUT, EXPIRE_ASYNC_NAME, EXPIRE_CONNECTTIMEOUT, EXPIRE_HAPPY_EYEBALLS, EXPIRE_MULTI_PENDING, EXPIRE_SPEEDCHECK, EXPIRE_TIMEOUT, EXPIRE_TOOFAST, EXPIRE_QUIC, EXPIRE_FTP_ACCEPT, EXPIRE_ALPN_EYEBALLS, EXPIRE_SHUTDOWN, EXPIRE_SERVER_RESPONSE, EXPIRE_LAST } expire_id;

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

c_enum dupstring {
  STRING_CERT,
  STRING_CERT_TYPE,
  STRING_KEY,
  STRING_KEY_PASSWD,
  STRING_KEY_TYPE,
  STRING_SSL_CAPATH,
  STRING_SSL_CAFILE,
  STRING_SSL_PINNEDPUBLICKEY,
  STRING_SSL_CIPHER_LIST,
  STRING_SSL_CIPHER13_LIST,
  STRING_SSL_CRLFILE,
  STRING_SSL_ISSUERCERT,
  STRING_SERVICE_NAME,
  STRING_CERT_PROXY,
  STRING_CERT_TYPE_PROXY,
  STRING_KEY_PROXY,
  STRING_KEY_PASSWD_PROXY,
  STRING_KEY_TYPE_PROXY,
  STRING_SSL_CAPATH_PROXY,
  STRING_SSL_CAFILE_PROXY,
  STRING_SSL_PINNEDPUBLICKEY_PROXY,
  STRING_SSL_CIPHER_LIST_PROXY,
  STRING_SSL_CIPHER13_LIST_PROXY,
  STRING_SSL_CRLFILE_PROXY,
  STRING_SSL_ISSUERCERT_PROXY,
  STRING_PROXY_SERVICE_NAME,
  STRING_COOKIE,
  STRING_COOKIEJAR,
  STRING_CUSTOMREQUEST,
  STRING_DEFAULT_PROTOCOL,
  STRING_INTERFACE_OPT,
  STRING_ENCODING,
  STRING_FTP_ACCOUNT,
  STRING_FTP_ALTERNATIVE_TO_USER,
  STRING_FTPPORT,
  STRING_NETRC_FILE,
  STRING_PROXY,
  STRING_PRE_PROXY,
  STRING_SET_RANGE,
  STRING_SET_REFERER,
  STRING_SET_URL,
  STRING_USERAGENT,
  STRING_SSL_ENGINE,
  STRING_USERNAME,
  STRING_PASSWORD,
  STRING_OPTIONS,
  STRING_PROXYUSERNAME,
  STRING_PROXYPASSWORD,
  STRING_NOPROXY,
  STRING_RTSP_SESSION_ID,
  STRING_RTSP_STREAM_URI,
  STRING_RTSP_TRANSPORT,
  STRING_MAIL_FROM,
  STRING_MAIL_AUTH,
  STRING_BEARER,
  STRING_UNIX_SOCKET_PATH,
  STRING_TARGET,
  STRING_DOH,
  STRING_ALTSVC,
  STRING_HSTS,
  STRING_SASL_AUTHZID,
  STRING_SSL_EC_CURVES,
  STRING_AWS_SIGV4,
  STRING_HAPROXY_CLIENT_IP,
  STRING_ECH_CONFIG,
  STRING_ECH_PUBLIC,
  STRING_SSL_SIGNATURE_ALGORITHMS,
  STRING_LAST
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

c_proto char * Curl_checkheaders(const struct Curl_easy * data, const char * thisheader, const size_t thislen);

c_proto _Bool Curl_meets_timecondition(struct Curl_easy * data, time_t timeofdoc);

c_proto void Curl_xfer_setup_sendrecv(struct Curl_easy * data, curl_off_t recv_size);

c_proto _Bool Curl_xfer_is_secure(struct Curl_easy * data);

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

c_proto CURLcode Curl_client_write(struct Curl_easy * data, int type, const char * buf, size_t len);

c_typedef enum { CURL_CW_RAW, CURL_CW_TRANSFER_DECODE, CURL_CW_PROTOCOL, CURL_CW_BEFORE_DECODE, CURL_CW_CONTENT_DECODE, CURL_CW_CLIENT } Curl_cwriter_phase;

c_struct Curl_cwtype {
  const char * name;
  const char * alias;
  uint8_t flags;
  CURLcode (*do_init)(struct Curl_easy *, struct Curl_cwriter *);
  CURLcode (*do_write)(struct Curl_easy *, struct Curl_cwriter *, int, const char *, size_t);
  CURLcode (*do_flush)(struct Curl_easy *, struct Curl_cwriter *, _Bool);
  void (*do_close)(struct Curl_easy *, struct Curl_cwriter *);
  size_t cwriter_size;
};

c_struct Curl_cwriter {
  const struct Curl_cwtype * cwt;
  struct Curl_cwriter * next;
  void * ctx;
  Curl_cwriter_phase phase;
};

c_typedef enum { CURL_CRCNTRL_REWIND, CURL_CRCNTRL_UNPAUSE, CURL_CRCNTRL_CLEAR_EOS } Curl_creader_cntrl;

c_struct Curl_crtype {
  const char * name;
  CURLcode (*do_init)(struct Curl_easy *, struct Curl_creader *);
  CURLcode (*do_read)(struct Curl_easy *, struct Curl_creader *, char *, size_t, size_t *, _Bool *);
  void (*do_close)(struct Curl_easy *, struct Curl_creader *);
  _Bool (*needs_rewind)(struct Curl_easy *, struct Curl_creader *);
  curl_off_t (*total_length)(struct Curl_easy *, struct Curl_creader *);
  CURLcode (*resume_from)(struct Curl_easy *, struct Curl_creader *, curl_off_t);
  CURLcode (*cntrl)(struct Curl_easy *, struct Curl_creader *, Curl_creader_cntrl);
  _Bool (*is_paused)(struct Curl_easy *, struct Curl_creader *);
  void (*done)(struct Curl_easy *, struct Curl_creader *, int);
  size_t creader_size;
};

c_typedef enum { CURL_CR_NET, CURL_CR_TRANSFER_ENCODE, CURL_CR_PROTOCOL, CURL_CR_CONTENT_ENCODE, CURL_CR_CLIENT } Curl_creader_phase;

c_struct Curl_creader {
  const struct Curl_crtype * crt;
  struct Curl_creader * next;
  void * ctx;
  Curl_creader_phase phase;
};

c_proto CURLcode Curl_creader_def_init(struct Curl_easy * data, struct Curl_creader * reader);

c_proto void Curl_creader_def_close(struct Curl_easy * data, struct Curl_creader * reader);

c_proto _Bool Curl_creader_def_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader);

c_proto curl_off_t Curl_creader_def_total_length(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_def_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset);

c_proto CURLcode Curl_creader_def_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode);

c_proto _Bool Curl_creader_def_is_paused(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos);

c_proto CURLcode Curl_creader_create(struct Curl_creader * * preader, struct Curl_easy * data, const struct Curl_crtype * crt, Curl_creader_phase phase);

c_proto void Curl_creader_free(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_add(struct Curl_easy * data, struct Curl_creader * reader);

c_proto _Bool Curl_creader_needs_rewind(struct Curl_easy * data);

c_proto _Bool Curl_creader_will_rewind(struct Curl_easy * data);

c_proto void Curl_creader_set_rewind(struct Curl_easy * data, _Bool enable);

c_proto curl_off_t Curl_creader_total_length(struct Curl_easy * data);

c_proto curl_off_t Curl_creader_client_length(struct Curl_easy * data);

c_proto struct Curl_creader * Curl_creader_get_by_type(struct Curl_easy * data, const struct Curl_crtype * crt);

c_proto CURLcode Curl_creader_set_null(struct Curl_easy * data);

c_proto CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len);

c_proto CURLcode Curl_creader_set_buf(struct Curl_easy * data, const char * buf, size_t blen);

c_proto void Curl_debug(struct Curl_easy * data, curl_infotype type, const char * ptr, size_t size);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsSetDownloadSize(struct Curl_easy * data, curl_off_t size);

c_proto void Curl_pgrsSetUploadSize(struct Curl_easy * data, curl_off_t size);

c_proto void Curl_pgrsResetTransferSizes(struct Curl_easy * data);

c_proto void Curl_pgrsTime(struct Curl_easy * data, timerid timer);

c_proto CURLcode curlx_base64_encode(const uint8_t * inputbuff, size_t insize, char * * outptr, size_t * outlen);

c_proto _Bool Curl_auth_allowed_to_host(struct Curl_easy * data);

c_proto _Bool Curl_auth_is_digest_supported(void);

c_proto void Curl_auth_digest_cleanup(struct digestdata * digest);

c_proto CURLcode Curl_conn_may_http3(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_input_digest(struct Curl_easy * data, _Bool proxy, const char * header);

c_proto CURLcode Curl_output_digest(struct Curl_easy * data, struct Curl_creds * creds, const char * hd_name, _Bool proxy, const unsigned char * request, const unsigned char * uripath);

c_proto CURLcode Curl_output_aws_sigv4(struct Curl_easy * data);

c_proto CURLcode Curl_uc_to_curlcode(CURLUcode uc);

c_proto CURLcode Curl_1st_fatal(CURLcode r1, CURLcode r2);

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

c_proto _Bool Curl_url_same_origin(CURLU * base, CURLU * href);

c_fwd struct Curl_ssl_scache;

c_struct Curl_share {
  unsigned int magic;
  unsigned int specifier;
  curl_refcount ref_count;
  pthread_mutex_t lock;
  int has_been_shared;
  curl_lock_function lockfunc;
  curl_unlock_function unlockfunc;
  void * clientdata;
  struct Curl_easy * admin;
  struct cpool cpool;
  struct Curl_dnscache dnscache;
  struct CookieInfo * cookies;
  struct hsts * hsts;
  struct Curl_ssl_scache * ssl_scache;
};

c_proto CURLSHcode Curl_share_lock(struct Curl_easy * data, curl_lock_data type, curl_lock_access accesstype);

c_proto CURLSHcode Curl_share_unlock(struct Curl_easy * data, curl_lock_data type);

c_proto CURLcode Curl_headers_init(struct Curl_easy * data);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_global extern const char *const Curl_wkday[7];

c_global extern const char *const Curl_month[12];

c_proto int Curl_getdate_capped(const char * p, time_t * tp);

c_proto void Curl_expire_set(struct Curl_easy * data, expire_id eid, timediff_t ms, const struct curltime * pnow);

c_proto void Curl_expire_clear(struct Curl_easy * data, expire_id eid);

c_proto void Curl_multi_connchanged(struct Curl_multi * multi);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto CURLcode Curl_build_unencoding_stack(struct Curl_easy * data, const char * enclist, int is_transfer);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_struct altsvcinfo {
  char * filename;
  struct Curl_llist list;
  long flags;
};

c_proto CURLcode Curl_altsvc_parse(struct Curl_easy * data, struct altsvcinfo * asi, const char * value, struct Curl_peer * origin, enum alpnid origin_alpnid);

c_fwd struct hsts;

c_struct hsts {
  struct Curl_llist list;
  char * filename;
  unsigned int flags;
};

c_proto CURLcode Curl_hsts_parse(struct hsts * h, const char * hostname, const char * header);

c_proto CURLcode Curl_rtsp_parseheader(struct Curl_easy * data, const char * header);

c_proto CURLcode Curl_ws_request(struct Curl_easy * data, struct dynbuf * req);

c_proto CURLcode Curl_ws_accept(struct Curl_easy * data, const char * mem, size_t nread);

c_fn void Curl_http_neg_init(struct Curl_easy * data, struct http_negotiation * neg) {
  memset(neg, 0, (sizeof((*neg))));
  neg->accept_09 = data->set.http09_allowed;
  switch (data->set.httpwant) {
  case 1L:
    neg->wanted = neg->allowed = ((1 << 0));
  neg->only_10 = 1;
  break;
  case 2L:
    neg->wanted = neg->allowed = ((1 << 0));
  break;
  case 3L:
    neg->wanted = neg->allowed = ((1 << 0) | (1 << 1));
  neg->h2_upgrade = 1;
  break;
  case 4L:
    neg->wanted = neg->allowed = ((1 << 0) | (1 << 1));
  break;
  case 5L:
    neg->wanted = neg->allowed = ((1 << 1));
  data->state.http_neg.h2_prior_knowledge = 1;
  break;
  case 30L:
    neg->wanted = ((1 << 0) | (1 << 1) | (1 << 2));
  neg->allowed = neg->wanted;
  break;
  case 31L:
    neg->wanted = neg->allowed = ((1 << 2));
  break;
  case 0L:
  default:
    neg->wanted = ((1 << 0) | (1 << 1));
  neg->allowed = ((1 << 0) | (1 << 1) | (1 << 2));
  break;
  }
}

c_fn char * Curl_checkProxyheaders(struct Curl_easy * data, const struct connectdata * conn, const char * thisheader, const size_t thislen) {
  struct curl_slist * head;
  for (head = (conn->http_proxy.peer && data->set.sep_headers) ? data->set.proxyheaders : data->set.headers; head; head = head->next) {
    if (curl_strnequal(head->data, thisheader, thislen) && ((((head->data[thislen]) == ':') || ((head->data[thislen]) == ';'))))
      return head->data;
  }
  return ((void *)0);
}

c_fn static _Bool header_has_value(const char * * headerp, struct Curl_str * outp) {
  _Bool value = !curlx_str_cspn(headerp, outp, ";:") && (!curlx_str_single(headerp, ':') || !curlx_str_single(headerp, ';'));
  if (value) {
    curlx_str_cspn(headerp, outp, "\x0d\x0a");
    curlx_str_trimblanks(outp);
  }
  return value;
}

c_fn static _Bool http_header_is_empty(const char * header) {
  struct Curl_str out;
  if (header_has_value(&header, &out)) {
    return ((&out)->len) == 0;
  }
  return 1;
}

c_fn static CURLcode copy_custom_value(const char * header, char * * valp) {
  struct Curl_str out = { 0, 0 };
  if (header_has_value(&header, &out)) {
    *valp = curlx_memdup0(((&out)->str), ((&out)->len));
    if (*valp)
      return CURLE_OK;
    return CURLE_OUT_OF_MEMORY;
  }
  *valp = ((void *)0);
  return CURLE_BAD_FUNCTION_ARGUMENT;
}

c_fn char * Curl_copy_header_value(const char * header) {
  struct Curl_str out;
  if (!curlx_str_until(&header, &out, (300 * 1024), ':') && !curlx_str_single(&header, ':')) {
    curlx_str_untilnl(&header, &out, (300 * 1024));
    curlx_str_trimblanks(&out);
    return curlx_memdup0(((&out)->str), ((&out)->len));
  }
  do {
  } while (0);
  return ((void *)0);
}

c_fn static CURLcode http_output_basic(struct Curl_easy * data, struct Curl_creds * creds, const char * hd_name, _Bool proxy) {
  size_t size = 0;
  char * authorization = ((void *)0);
  char * * p_hd;
  CURLcode result;
  char * out;
  if (proxy) {
    p_hd = &data->req.hd_proxy_auth;
  } else {
    p_hd = &data->req.hd_auth;
  }
  if (!creds) {
    do {
    } while (0);
    return CURLE_FAILED_INIT;
  }
  out = curl_maprintf("%s:%s", creds->user, creds->passwd);
  if (!out)
    return CURLE_OUT_OF_MEMORY;
  result = curlx_base64_encode((uint8_t *)out, strlen(out), &authorization, &size);
  if (result)
    goto fail;
  if (!authorization) {
    result = CURLE_REMOTE_ACCESS_DENIED;
    goto fail;
  }
  Curl_cfree(*p_hd);
  *p_hd = curl_maprintf("%s: Basic %s\x0d\x0a", hd_name, authorization);
  Curl_cfree(authorization);
  if (!*p_hd) {
    result = CURLE_OUT_OF_MEMORY;
    goto fail;
  }
  fail:
  Curl_cfree(out);
  return result;
}

c_fn static CURLcode http_output_bearer(struct Curl_easy * data) {
  Curl_cfree(data->req.hd_auth);
  if (!((data->state.creds) && (data->state.creds)->oauth_bearer[0])) {
    do {
    } while (0);
    return CURLE_FAILED_INIT;
  }
  data->req.hd_auth = curl_maprintf("Authorization: Bearer %s\x0d\x0a", ((data->state.creds) ? (data->state.creds)->oauth_bearer : ""));
  if (!data->req.hd_auth)
    return CURLE_OUT_OF_MEMORY;
  return CURLE_OK;
}

c_fn static _Bool pickoneauth(struct auth * pick, unsigned long mask, struct Curl_creds * creds) {
  _Bool have_user_pass = ((creds) && ((creds)->user[0] || (creds)->passwd[0]));
  _Bool picked;
  unsigned long avail = pick->avail & pick->want & mask;
  picked = 1;
  if (avail & (((unsigned long)1) << 2))
    pick->picked = (((unsigned long)1) << 2);
  else
    if ((avail & (((unsigned long)1) << 6)) && ((creds) && (creds)->oauth_bearer[0]))
      pick->picked = (((unsigned long)1) << 6);
    else
      if ((avail & (((unsigned long)1) << 1)) && have_user_pass)
        pick->picked = (((unsigned long)1) << 1);
      else
        if ((avail & (((unsigned long)1) << 0)) && have_user_pass)
          pick->picked = (((unsigned long)1) << 0);
        else
          if (avail & (((unsigned long)1) << 7))
            pick->picked = (((unsigned long)1) << 7);
          else {
            pick->picked = (1 << 30);
            picked = 0;
          }
  pick->avail = ((unsigned long)0);
  return picked;
}

c_fn static CURLcode http_perhapsrewind(struct Curl_easy * data, struct connectdata * conn) {
  curl_off_t bytessent = data->req.writebytecount;
  curl_off_t expectsend = Curl_creader_total_length(data);
  curl_off_t upload_remain = (expectsend >= 0) ? (expectsend - bytessent) : -1;
  _Bool little_upload_remains = (upload_remain >= 0 && upload_remain < 2000);
  _Bool needs_rewind = Curl_creader_needs_rewind(data);
  _Bool abort_upload = (!data->req.upload_done && !little_upload_remains);
  const char * ongoing_auth = ((void *)0);
  if (needs_rewind) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Need to rewind upload for next request");
    } while (0);
    Curl_creader_set_rewind(data, 1);
  }
  if (conn->bits.close)
    return CURLE_OK;
  if (abort_upload) {
  }
  if (abort_upload) {
    if (upload_remain >= 0)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "%s%sclose instead of sending %ld more bytes", ongoing_auth ? ongoing_auth : "", ongoing_auth ? " send, " : "", upload_remain);
      } while (0);
    else
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "%s%sclose instead of sending unknown amount of more bytes", ongoing_auth ? ongoing_auth : "", ongoing_auth ? " send, " : "");
      } while (0);
    Curl_conncontrol((conn), 2);
    data->req.size = 0;
    data->req.http_bodyless = 1;
  }
  return CURLE_OK;
}

c_fn static _Bool http_should_fail(struct Curl_easy * data, int httpcode) {
  do {
  } while (0);
  do {
  } while (0);
  if (!data->set.http_fail_on_error)
    return 0;
  if (httpcode < 400)
    return 0;
  if (data->state.resume_from && data->state.httpreq == HTTPREQ_GET && httpcode == 416)
    return 0;
  if ((httpcode != 401) && (httpcode != 407))
    return 1;
  do {
  } while (0);
  if ((httpcode == 401) && !data->state.creds)
    return 1;
  if ((httpcode == 407) && !data->conn->http_proxy.creds)
    return 1;
  return (_Bool)data->state.authproblem;
}

c_fn CURLcode Curl_http_auth_act(struct Curl_easy * data) {
  struct connectdata * conn = data->conn;
  _Bool pickhost = 0;
  _Bool pickproxy = 0;
  CURLcode result = CURLE_OK;
  unsigned long authmask = ~0UL;
  if (!((data->state.creds) && (data->state.creds)->oauth_bearer[0]))
    authmask &= (unsigned long)~(((unsigned long)1) << 6);
  if (100 <= data->req.httpcode && data->req.httpcode <= 199)
    return CURLE_OK;
  if (data->state.authproblem)
    return data->set.http_fail_on_error ? CURLE_HTTP_RETURNED_ERROR : CURLE_OK;
  if (data->state.creds && ((data->req.httpcode == 401) || (data->req.authneg && data->req.httpcode < 300))) {
    pickhost = pickoneauth(&data->state.authhost, authmask, data->state.creds);
    if (!pickhost)
      data->state.authproblem = 1;
    else
      data->info.httpauthpicked = data->state.authhost.picked;
  }
  if (conn->http_proxy.creds && ((data->req.httpcode == 407) || (data->req.authneg && data->req.httpcode < 300))) {
    pickproxy = pickoneauth(&data->state.authproxy, authmask & ~(((unsigned long)1) << 6), conn->http_proxy.creds);
    if (!pickproxy)
      data->state.authproblem = 1;
    else
      data->info.proxyauthpicked = data->state.authproxy.picked;
  }
  if (pickhost || pickproxy) {
    result = http_perhapsrewind(data, conn);
    if (result)
      return result;
    Curl_cfree(data->req.newurl);
    data->req.newurl = Curl_cstrdup(Curl_bufref_ptr(&data->state.url));
    if (!data->req.newurl)
      return CURLE_OUT_OF_MEMORY;
  } else
    if ((data->req.httpcode < 300) && !data->state.authhost.done && data->req.authneg && (data->state.httpreq != HTTPREQ_GET) && (data->state.httpreq != HTTPREQ_HEAD)) {
      data->req.newurl = Curl_cstrdup(Curl_bufref_ptr(&data->state.url));
      if (!data->req.newurl)
        return CURLE_OUT_OF_MEMORY;
      data->state.authhost.done = 1;
    }
  if (http_should_fail(data, data->req.httpcode)) {
    Curl_failf(data, "The requested URL returned error: %d", data->req.httpcode);
    result = CURLE_HTTP_RETURNED_ERROR;
  }
  return result;
}

c_fn static CURLcode output_auth_headers(struct Curl_easy * data, struct connectdata * conn, struct auth * authstatus, const char * method, const char * path, _Bool proxy, struct Curl_creds * creds, const char * hd_name, size_t hd_len, const char * * pauth_used) {
  CURLcode result = CURLE_OK;
  *pauth_used = ((void *)0);
  switch (authstatus->picked) {
  case (((unsigned long)1) << 7):
    if (!proxy) {
      *pauth_used = "AWS_SIGV4";
      result = Curl_output_aws_sigv4(data);
    }
  break;
  case (((unsigned long)1) << 1):
    *pauth_used = "Digest";
  result = Curl_output_digest(data, creds, hd_name, proxy, (const unsigned char *)method, (const unsigned char *)path);
  break;
  case (((unsigned long)1) << 0):
    if (creds && ((creds) && ((creds)->user[0] || (creds)->passwd[0])) && ((proxy && !Curl_checkProxyheaders(data, conn, hd_name, hd_len)) || (!proxy && !Curl_checkheaders(data, hd_name, hd_len)))) {
      *pauth_used = "Basic";
      result = http_output_basic(data, creds, hd_name, proxy);
      if (result)
        return result;
    }
  authstatus->done = 1;
  break;
  case (((unsigned long)1) << 6):
    if (!proxy && ((creds) && (creds)->oauth_bearer[0]) && !Curl_checkheaders(data, hd_name, hd_len)) {
      *pauth_used = "Bearer";
      result = http_output_bearer(data);
      if (result)
        return result;
    }
  authstatus->done = 1;
  break;
  default:
    (void)conn;
  break;
  }
  return result;
}

c_fn CURLcode Curl_http_output_auth(struct Curl_easy * data, struct connectdata * conn, Curl_HttpReq httpreq, const char * method, const char * path, const char * query, _Bool is_connect) {
  CURLcode result = CURLE_OK;
  struct auth * authhost;
  struct auth * authproxy;
  const char * path_and_query = path;
  char * tmp_str = ((void *)0);
  const char * auth_used;
  do {
  } while (0);
  authhost = &data->state.authhost;
  authproxy = &data->state.authproxy;
  if ((!conn->http_proxy.peer || !conn->http_proxy.creds) && !data->state.creds) {
    authhost->done = 1;
    authproxy->done = 1;
    result = CURLE_OK;
    goto out;
  }
  if (query) {
    tmp_str = curl_maprintf("%s?%s", path, query);
    if (!tmp_str) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
    path_and_query = tmp_str;
  }
  if (authhost->want && !authhost->picked)
    authhost->picked = authhost->want;
  if (authproxy->want && !authproxy->picked)
    authproxy->picked = authproxy->want;
  if (conn->bits.origin_is_proxy || is_connect) {
    result = output_auth_headers(data, conn, authproxy, method, path_and_query, 1, conn->http_proxy.creds, "Proxy-Authorization", ((sizeof(("Proxy-Authorization"))) - 1), &auth_used);
    if (result)
      goto out;
    data->info.proxyauthpicked = auth_used ? authproxy->picked : 0;
    authproxy->multipass = auth_used ? !authproxy->done : 0;
    if (auth_used)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Proxy auth using %s with user '%s'", auth_used, conn->http_proxy.creds ? conn->http_proxy.creds->user : "");
      } while (0);
  } else
    authproxy->done = 1;
  if (!is_connect && (data->state.creds || Curl_auth_allowed_to_host(data))) {
    result = output_auth_headers(data, conn, authhost, method, path_and_query, 0, data->state.creds, "Authorization", ((sizeof(("Authorization"))) - 1), &auth_used);
    if (result)
      goto out;
    data->info.httpauthpicked = auth_used ? authhost->picked : 0;
    authhost->multipass = auth_used ? !authhost->done : 0;
    if (auth_used)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Server auth using %s with user '%s'", auth_used, data->state.creds ? data->state.creds->user : "");
      } while (0);
  } else
    authhost->done = 1;
  if (((authhost->multipass && !authhost->done) || (authproxy->multipass && !authproxy->done)) && (httpreq != HTTPREQ_GET) && (httpreq != HTTPREQ_HEAD)) {
    data->req.authneg = 1;
  } else
    data->req.authneg = 0;
  out:
  Curl_cfree(tmp_str);
  return result;
}

c_fn static _Bool authcmp(const char * auth, const char * line) {
  size_t n = strlen(auth);
  return curl_strnequal(auth, line, n) && !((((line[n]) >= '0') && ((line[n]) <= '9')) || (((line[n]) >= 'a') && ((line[n]) <= 'z')) || (((line[n]) >= 'A') && ((line[n]) <= 'Z')));
}

c_fn static CURLcode auth_digest(struct Curl_easy * data, _Bool proxy, const char * auth, struct auth * authp, uint32_t * availp) {
  if (authp->avail & (((unsigned long)1) << 1)) {
    *availp |= (((unsigned long)1) << 1);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Ignoring duplicate digest auth header.");
    } while (0);
  } else
    if (Curl_auth_is_digest_supported()) {
      CURLcode result = Curl_input_digest(data, proxy, auth);
      if (result == CURLE_OUT_OF_MEMORY)
        return result;
      if (result == CURLE_NOT_BUILT_IN) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Ignoring unusable Digest algorithm.");
        } while (0);
        return CURLE_OK;
      }
      *availp |= (((unsigned long)1) << 1);
      authp->avail |= (((unsigned long)1) << 1);
      if (result) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Digest authentication problem, ignoring.");
        } while (0);
        data->state.authproblem = 1;
      }
    }
  return CURLE_OK;
}

c_fn static CURLcode auth_basic(struct Curl_easy * data, struct auth * authp, uint32_t * availp) {
  *availp |= (((unsigned long)1) << 0);
  authp->avail |= (((unsigned long)1) << 0);
  if (authp->picked == (((unsigned long)1) << 0)) {
    authp->avail = ((unsigned long)0);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Basic authentication problem, ignoring.");
    } while (0);
    data->state.authproblem = 1;
  }
  return CURLE_OK;
}

c_fn static CURLcode auth_bearer(struct Curl_easy * data, struct auth * authp, uint32_t * availp) {
  *availp |= (((unsigned long)1) << 6);
  authp->avail |= (((unsigned long)1) << 6);
  if (authp->picked == (((unsigned long)1) << 6)) {
    authp->avail = ((unsigned long)0);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Bearer authentication problem, ignoring.");
    } while (0);
    data->state.authproblem = 1;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_http_input_auth(struct Curl_easy * data, _Bool proxy, const char * auth) {
  uint32_t * availp;
  struct auth * authp;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  do {
  } while (0);
  if (proxy) {
    availp = &data->info.proxyauthavail;
    authp = &data->state.authproxy;
  } else {
    availp = &data->info.httpauthavail;
    authp = &data->state.authhost;
  }
  while (*auth) {
    if (!result && authcmp("Digest", auth))
      result = auth_digest(data, proxy, auth, authp, availp);
    if (!result && authcmp("Basic", auth))
      result = auth_basic(data, authp, availp);
    if (authcmp("Bearer", auth))
      result = auth_bearer(data, authp, availp);
    if (result)
      break;
    auth = (const char *)(strchr(auth, ','));
    if (auth)
      auth++;
    else
      break;
    curlx_str_passblanks(&auth);
  }
  return result;
}

c_fn static void http_switch_to_get(struct Curl_easy * data, int code) {
  const char * req = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST));
  if ((req || data->state.httpreq != HTTPREQ_GET) && (data->set.http_follow_mode == 2L)) {
    do {
    } while (0);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Switch to GET because of %d response", code);
    } while (0);
    data->state.http_ignorecustom = 1;
  } else
    if (req && (data->set.http_follow_mode != 3L))
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Stick to %s instead of GET", req);
      } while (0);
  data->state.httpreq = HTTPREQ_GET;
  Curl_creader_set_rewind(data, 0);
}

c_fn static CURLcode set_auto_referer(struct Curl_easy * data) {
  CURLU * u;
  char * referer = ((void *)0);
  CURLUcode uc;
  Curl_bufref_free(&data->state.referer);
  u = curl_url();
  if (!u)
    return CURLE_OUT_OF_MEMORY;
  uc = curl_url_set(u, CURLUPART_URL, Curl_bufref_ptr(&data->state.url), 0);
  if (!uc)
    uc = curl_url_set(u, CURLUPART_FRAGMENT, ((void *)0), 0);
  if (!uc)
    uc = curl_url_set(u, CURLUPART_USER, ((void *)0), 0);
  if (!uc)
    uc = curl_url_set(u, CURLUPART_PASSWORD, ((void *)0), 0);
  if (!uc)
    uc = curl_url_get(u, CURLUPART_URL, &referer, 0);
  curl_url_cleanup(u);
  if (uc || !referer)
    return CURLE_OUT_OF_MEMORY;
  Curl_bufref_set(&data->state.referer, referer, 0, curl_free);
  return CURLE_OK;
}

c_fn static CURLcode follow_parse_url(struct Curl_easy * data, const char * newurl, followtype type, char * * follow_urlp, CURLUcode * ucp) {
  CURLUcode uc;
  do {
  } while (0);
  uc = curl_url_set(data->state.uh, CURLUPART_URL, newurl, (unsigned int)((type == FOLLOW_FAKE) ? (1 << 3) : ((type == FOLLOW_REDIR) ? (1 << 7) : 0) | (1 << 11) | (data->set.path_as_is ? (1 << 4) : 0)));
  *ucp = uc;
  if (uc) {
    if ((uc == CURLUE_OUT_OF_MEMORY) || (type != FOLLOW_FAKE)) {
      Curl_failf(data, "The redirect target URL could not be parsed: %s", curl_url_strerror(uc));
      return Curl_uc_to_curlcode(uc);
    }
    *follow_urlp = Curl_cstrdup(newurl);
    if (!*follow_urlp)
      return CURLE_OUT_OF_MEMORY;
  } else {
    CURLU * u = curl_url();
    if (!u)
      return CURLE_OUT_OF_MEMORY;
    uc = curl_url_set(u, CURLUPART_URL, Curl_bufref_ptr(&data->state.url), (1 << 7) | (1 << 11));
    if (!uc)
      uc = curl_url_get(data->state.uh, CURLUPART_URL, follow_urlp, 0);
    if (uc) {
      curl_url_cleanup(u);
      return Curl_uc_to_curlcode(uc);
    }
    {
      _Bool same_origin = Curl_url_same_origin(u, data->state.uh);
      curl_url_cleanup(u);
      if (!same_origin)
        Curl_auth_digest_cleanup(&data->state.digest);
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode follow_fake(struct Curl_easy * data, char * follow_url, CURLUcode uc, _Bool reachedmax) {
  if (!uc) {
    CURLU * u = curl_url();
    char * nocred = ((void *)0);
    if (!u) {
      Curl_cfree(follow_url);
      return CURLE_OUT_OF_MEMORY;
    }
    if (!curl_url_set(u, CURLUPART_URL, follow_url, (1 << 3) | (data->set.path_as_is ? (1 << 4) : 0)) && !curl_url_set(u, CURLUPART_USER, ((void *)0), 0) && !curl_url_set(u, CURLUPART_PASSWORD, ((void *)0), 0))
      (void)curl_url_get(u, CURLUPART_URL, &nocred, (1 << 14));
    curl_url_cleanup(u);
    if (nocred) {
      Curl_cfree(follow_url);
      follow_url = nocred;
    }
  }
  data->info.wouldredirect = follow_url;
  if (reachedmax) {
    Curl_failf(data, "Maximum (%d) redirects followed", data->set.maxredirs);
    return CURLE_TOO_MANY_REDIRECTS;
  }
  return CURLE_OK;
}

c_fn static _Bool follow_switch_get(struct Curl_easy * data) {
  switch (data->info.httpcode) {
  case 301:
    if (((data)->state.httpreq == HTTPREQ_POST || (data)->state.httpreq == HTTPREQ_POST_FORM || (data)->state.httpreq == HTTPREQ_POST_MIME) && !data->set.post301) {
      http_switch_to_get(data, 301);
      return 1;
    }
  break;
  case 302:
    if (((data)->state.httpreq == HTTPREQ_POST || (data)->state.httpreq == HTTPREQ_POST_FORM || (data)->state.httpreq == HTTPREQ_POST_MIME) && !data->set.post302) {
      http_switch_to_get(data, 302);
      return 1;
    }
  break;
  case 303:
    if (!((data)->state.httpreq == HTTPREQ_POST || (data)->state.httpreq == HTTPREQ_POST_FORM || (data)->state.httpreq == HTTPREQ_POST_MIME) || !data->set.post303) {
      http_switch_to_get(data, 303);
      return 1;
    }
  break;
  default:
    break;
  }
  return 0;
}

c_fn CURLcode Curl_http_follow(struct Curl_easy * data, const char * newurl, followtype type) {
  _Bool disallowport = 0;
  _Bool reachedmax = 0;
  char * follow_url = ((void *)0);
  CURLUcode uc;
  CURLcode result;
  CURLcode rewind_result;
  _Bool switch_to_get;
  do {
  } while (0);
  if (type != FOLLOW_FAKE)
    data->state.requests++;
  if (type == FOLLOW_REDIR) {
    if ((data->set.maxredirs != -1) && (data->state.followlocation >= data->set.maxredirs)) {
      reachedmax = 1;
      type = FOLLOW_FAKE;
    } else {
      data->state.followlocation++;
      if (data->set.http_auto_referer) {
        result = set_auto_referer(data);
        if (result)
          return result;
      }
    }
  }
  if ((type != FOLLOW_RETRY) && (data->req.httpcode != 401) && (data->req.httpcode != 407) && Curl_is_absolute_url(newurl, ((void *)0), 0, 0)) {
    disallowport = 1;
  }
  result = follow_parse_url(data, newurl, type, &follow_url, &uc);
  if (result)
    return result;
  do {
  } while (0);
  if (type == FOLLOW_FAKE)
    return follow_fake(data, follow_url, uc, reachedmax);
  if (disallowport)
    data->state.allow_port = 0;
  Curl_bufref_set(&data->state.url, follow_url, 0, curl_free);
  rewind_result = Curl_req_soft_reset(&data->req, data);
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "Issue another request to this URL: '%s'", follow_url);
  } while (0);
  if ((data->set.http_follow_mode == 3L) && !data->state.http_ignorecustom && Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST))) {
    data->state.http_ignorecustom = 1;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Drop custom request method for next request");
    } while (0);
  }
  switch_to_get = follow_switch_get(data);
  if (rewind_result && !switch_to_get)
    return rewind_result;
  Curl_pgrsTime(data, TIMER_REDIRECT);
  Curl_pgrsResetTransferSizes(data);
  return CURLE_OK;
}

c_fn _Bool Curl_compareheader(const char * headerline, const char * header, const size_t hlen, const char * content, const size_t clen) {
  const char * p;
  struct Curl_str val;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  if (!curl_strnequal(headerline, header, hlen))
    return 0;
  p = &headerline[hlen];
  if (curlx_str_cspn(&p, &val, "\x0d\x0a"))
    return 0;
  curlx_str_trimblanks(&val);
  if (((&val)->len) >= clen) {
    size_t len;
    p = ((&val)->str);
    for (len = ((&val)->len); len >= clen; ) {
      struct Curl_str next;
      const char * o = p;
      if (curl_strnequal(p, content, clen) && ((p[clen] == ',') || (((p[clen]) == ' ') || ((p[clen]) == '\x09')) || (((p[clen]) == '\x0a') || (p[clen]) == '\x0d') || !p[clen]))
        return 1;
      if (curlx_str_until(&p, &next, len, ',') || curlx_str_single(&p, ','))
        break;
      do
        curlx_str_passblanks(&p);
      while (!curlx_str_single(&p, ','));
      if ((size_t)(p - o) > len)
        break;
      len -= (p - o);
    }
  }
  return 0;
}

c_struct cr_exp100_ctx {
  struct Curl_creader super;
  struct curltime start;
  enum expect100 state;
};

c_fn static void http_exp100_continue(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_exp100_ctx * ctx = reader->ctx;
  if (ctx->state > EXP100_SEND_DATA) {
    ctx->state = EXP100_SEND_DATA;
    Curl_expire_clear(data, EXPIRE_100_TIMEOUT);
  }
}

c_fn static CURLcode cr_exp100_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos) {
  struct cr_exp100_ctx * ctx = reader->ctx;
  timediff_t ms;
  switch (ctx->state) {
  case EXP100_SENDING_REQUEST:
    if (!Curl_req_sendbuf_empty(data)) {
      do {
      } while (0);
      *nread = 0;
      *eos = 0;
      return CURLE_OK;
    }
  do {
  } while (0);
  ctx->state = EXP100_AWAITING_CONTINUE;
  ctx->start = *Curl_pgrs_now(data);
  Curl_expire_set(data, EXPIRE_100_TIMEOUT, data->set.expect_100_timeout, &ctx->start);
  *nread = 0;
  *eos = 0;
  return CURLE_OK;
  case EXP100_FAILED:
    do {
    } while (0);
  *nread = 0;
  *eos = 0;
  return CURLE_READ_ERROR;
  case EXP100_AWAITING_CONTINUE:
    ms = curlx_ptimediff_ms(Curl_pgrs_now(data), &ctx->start);
  if (ms < data->set.expect_100_timeout) {
    do {
    } while (0);
    *nread = 0;
    *eos = 0;
    return CURLE_OK;
  }
  http_exp100_continue(data, reader);
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "Done waiting for 100-continue");
  } while (0);
  __c_fallthrough;
  default:
    do {
    } while (0);
  return Curl_creader_read(data, reader->next, buf, blen, nread, eos);
  }
}

c_fn static void cr_exp100_done(struct Curl_easy * data, struct Curl_creader * reader, int premature) {
  struct cr_exp100_ctx * ctx = reader->ctx;
  ctx->state = premature ? EXP100_FAILED : EXP100_SEND_DATA;
  Curl_expire_clear(data, EXPIRE_100_TIMEOUT);
}

c_global static const struct Curl_crtype cr_exp100 = {
  "cr-exp100", Curl_creader_def_init, cr_exp100_read, Curl_creader_def_close, Curl_creader_def_needs_rewind, Curl_creader_def_total_length, Curl_creader_def_resume_from, Curl_creader_def_cntrl,
  Curl_creader_def_is_paused, cr_exp100_done, (sizeof(struct cr_exp100_ctx))
};

c_fn static CURLcode http_exp100_add_reader(struct Curl_easy * data) {
  struct Curl_creader * reader = ((void *)0);
  CURLcode result;
  result = Curl_creader_create(&reader, data, &cr_exp100, CURL_CR_PROTOCOL);
  if (!result)
    result = Curl_creader_add(data, reader);
  if (!result) {
    struct cr_exp100_ctx * ctx = reader->ctx;
    ctx->state = EXP100_SENDING_REQUEST;
  }
  if (result && reader)
    Curl_creader_free(data, reader);
  return result;
}

c_fn static void http_exp100_got100(struct Curl_easy * data) {
  struct Curl_creader * r = Curl_creader_get_by_type(data, &cr_exp100);
  if (r)
    http_exp100_continue(data, r);
}

c_fn static _Bool http_exp100_is_waiting(struct Curl_easy * data) {
  struct Curl_creader * r = Curl_creader_get_by_type(data, &cr_exp100);
  if (r) {
    struct cr_exp100_ctx * ctx = r->ctx;
    return ctx->state == EXP100_AWAITING_CONTINUE;
  }
  return 0;
}

c_fn static void http_exp100_send_anyway(struct Curl_easy * data) {
  struct Curl_creader * r = Curl_creader_get_by_type(data, &cr_exp100);
  if (r)
    http_exp100_continue(data, r);
}

c_fn static _Bool http_exp100_is_selected(struct Curl_easy * data) {
  struct Curl_creader * r = Curl_creader_get_by_type(data, &cr_exp100);
  return !!r;
}

c_fn CURLcode Curl_http_doing_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  return Curl_pollset_change(data, ps, data->conn->chain.sock, 2, 0);
}

c_fn CURLcode Curl_http_perform_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (((data)->req.io_flags & (1 << 0))) {
    result = Curl_pollset_change(data, ps, conn->chain.sock, 1, 0);
  }
  if (!result && Curl_req_want_send(data) && !http_exp100_is_waiting(data)) {
    result = Curl_pollset_change(data, ps, conn->chain.sock, 2, 0);
  }
  return result;
}

c_fn static CURLcode http_write_header(struct Curl_easy * data, const char * hd, size_t hdlen) {
  CURLcode result;
  int writetype;
  Curl_debug(data, CURLINFO_HEADER_IN, hd, hdlen);
  writetype = (1 << 2) | ((data->req.httpcode / 100 == 1) ? (1 << 5) : 0);
  result = Curl_client_write(data, writetype, hd, hdlen);
  if (result)
    return result;
  result = Curl_bump_headersize(data, hdlen, 0);
  if (result)
    return result;
  data->req.deductheadercount = (100 <= data->req.httpcode && 199 >= data->req.httpcode) ? data->req.headerbytecount : 0;
  return result;
}

c_fn CURLcode Curl_http_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  struct connectdata * conn = data->conn;
  data->state.authhost.multipass = 0;
  data->state.authproxy.multipass = 0;
  if (curlx_dyn_len(&data->state.headerb)) {
    (void)http_write_header(data, curlx_dyn_ptr(&data->state.headerb), curlx_dyn_len(&data->state.headerb));
  }
  curlx_dyn_reset(&data->state.headerb);
  if (status)
    return status;
  if (!premature && !conn->bits.retry && !data->set.connect_only && (data->req.bytecount + data->req.headerbytecount - data->req.deductheadercount) <= 0) {
    Curl_failf(data, "Empty reply from server");
    Curl_conncontrol((conn), 2);
    return CURLE_GOT_NOTHING;
  }
  return CURLE_OK;
}

c_fn static _Bool http_may_use_1_1(const struct Curl_easy * data) {
  const struct connectdata * conn = data->conn;
  if (data->state.http_neg.rcvd_min == 10)
    return 0;
  if (conn && conn->httpversion_seen == 10)
    return 0;
  if (data->state.http_neg.only_10 && (!conn || conn->httpversion_seen <= 10))
    return 0;
  return !data->state.http_neg.only_10;
}

c_fn static unsigned char http_request_version(struct Curl_easy * data) {
  unsigned char v = Curl_conn_http_version(data, data->conn);
  if (!v) {
    v = http_may_use_1_1(data) ? 11 : 10;
  }
  return v;
}

c_fn static const char * get_http_string(int httpversion) {
  switch (httpversion) {
  case 30:
    return "3";
  case 20:
    return "2";
  case 11:
    return "1.1";
  default:
    return "1.0";
  }
}

c_struct http_custom_ctx {
  struct Curl_easy * data;
  struct dynbuf * req;
  int httpversion;
};

c_fn static CURLcode http_custom_treat(void * user_data, struct Curl_str * name, struct Curl_str * value, const char * orig_data) {
  struct http_custom_ctx * x = user_data;
  CURLcode result;
  if (x->data->state.http_host && curlx_str_casecompare2(name, "Host", ((sizeof(("Host"))) - 1)))
    goto out;
  else
    if (x->data->state.httpreq == HTTPREQ_POST_FORM && curlx_str_casecompare2(name, "Content-Type", ((sizeof(("Content-Type"))) - 1)))
      goto out;
    else
      if (x->data->state.httpreq == HTTPREQ_POST_MIME && curlx_str_casecompare2(name, "Content-Type", ((sizeof(("Content-Type"))) - 1)))
        goto out;
      else
        if (x->data->req.authneg && curlx_str_casecompare2(name, "Content-Length", ((sizeof(("Content-Length"))) - 1)))
          goto out;
        else
          if (curlx_str_casecompare2(name, "Connection", ((sizeof(("Connection"))) - 1)))
            goto out;
          else
            if ((x->httpversion >= 20) && curlx_str_casecompare2(name, "Transfer-Encoding", ((sizeof(("Transfer-Encoding"))) - 1)))
              goto out;
            else
              if ((curlx_str_casecompare2(name, "Authorization", ((sizeof(("Authorization"))) - 1)) || curlx_str_casecompare2(name, "Cookie", ((sizeof(("Cookie"))) - 1))) && !Curl_auth_allowed_to_host(x->data))
                goto out;
  if (!((value)->len)) {
    result = curlx_dyn_addn(x->req, ((name)->str), ((name)->len));
    if (!result)
      result = curlx_dyn_addn(x->req, ":\x0d\x0a", ((sizeof((":\x0d\x0a"))) - 1));
  } else
    result = curlx_dyn_addf(x->req, "%s\x0d\x0a", orig_data);
  if (result)
    return result;
  out:
  return CURLE_AGAIN;
}

c_fn CURLcode Curl_add_custom_headers(struct Curl_easy * data, int httpversion, struct dynbuf * req) {
  struct curl_slist * h[2];
  struct http_custom_ctx custom_ctx;
  int numlists = 0;
  int i;
  h[numlists++] = data->set.headers;
  if (data->conn->bits.origin_is_proxy && data->set.sep_headers)
    h[numlists++] = data->set.proxyheaders;
  custom_ctx.data = data;
  custom_ctx.req = req;
  custom_ctx.httpversion = httpversion;
  for (i = 0; i < numlists; i++) {
    CURLcode result = Curl_dynhds_add_slist(((void *)0), h[i], http_custom_treat, &custom_ctx);
    if (result)
      return result;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_add_timecondition(struct Curl_easy * data, struct dynbuf * req) {
  const struct tm * tm;
  struct tm keeptime;
  CURLcode result;
  char datestr[80];
  const char * condp;
  size_t len;
  if (data->set.timecondition == 0L)
    return CURLE_OK;
  result = curlx_gmtime(data->set.timevalue, &keeptime);
  if (result) {
    Curl_failf(data, "Invalid TIMEVALUE");
    return result;
  }
  tm = &keeptime;
  switch (data->set.timecondition) {
  default:
    do {
    } while (0);
  return CURLE_BAD_FUNCTION_ARGUMENT;
  case 1L:
    condp = "If-Modified-Since";
  len = 17;
  break;
  case 2L:
    condp = "If-Unmodified-Since";
  len = 19;
  break;
  case 3L:
    condp = "Last-Modified";
  len = 13;
  break;
  }
  if (Curl_checkheaders(data, condp, len)) {
    return CURLE_OK;
  }
  curl_msnprintf(datestr, (sizeof((datestr))), "%s: %s, %02d %s %4d %02d:%02d:%02d GMT\x0d\x0a", condp, Curl_wkday[tm->tm_wday ? tm->tm_wday - 1 : 6], tm->tm_mday, Curl_month[tm->tm_mon], tm->tm_year + 1900, tm->tm_hour, tm->tm_min, tm->tm_sec);
  result = curlx_dyn_add(req, datestr);
  return result;
}

c_fn void Curl_http_method(struct Curl_easy * data, const char * * method, Curl_HttpReq * reqp) {
  Curl_HttpReq httpreq = (Curl_HttpReq)data->state.httpreq;
  const char * request;
  if (data->conn->scheme->protocol & ((1L << 30) | ((curl_prot_t)1 << 31)))
    httpreq = HTTPREQ_GET;
  else
    if ((data->conn->scheme->protocol & (((1L << 0) | (1L << 1) | (1L << 30) | ((curl_prot_t)1 << 31)) | (1L << 2))) && data->state.upload)
      httpreq = HTTPREQ_PUT;
  if (!data->state.http_ignorecustom && Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST))) {
    request = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST));
  } else {
    if (data->req.no_body)
      request = "HEAD";
    else {
      do {
      } while (0);
      switch (httpreq) {
      case HTTPREQ_POST:
      case HTTPREQ_POST_FORM:
      case HTTPREQ_POST_MIME:
        request = "POST";
      break;
      case HTTPREQ_PUT:
        request = "PUT";
      break;
      default:
      case HTTPREQ_GET:
        request = "GET";
      break;
      case HTTPREQ_HEAD:
        request = "HEAD";
      break;
      }
    }
  }
  *method = request;
  *reqp = httpreq;
}

c_fn static CURLcode http_set_aptr_host(struct Curl_easy * data) {
  struct connectdata * conn = data->conn;
  const char * ptr = ((void *)0);
  do {
    Curl_cfree(data->state.http_host);
    (data->state.http_host) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->req.cookiehost);
    (data->req.cookiehost) = ((void *)0);
  } while (0);
  if (Curl_peer_equal(data->state.initial_origin, data->state.origin))
    ptr = Curl_checkheaders(data, "Host", ((sizeof(("Host"))) - 1));
  if (ptr) {
    char * cookiehost;
    CURLcode result = copy_custom_value(ptr, &cookiehost);
    if (result)
      return result;
    if (!*cookiehost)
      Curl_cfree(cookiehost);
    else {
      if (*cookiehost == '[') {
        char * closingbracket;
        memmove(cookiehost, cookiehost + 1, strlen(cookiehost) - 1);
        closingbracket = strchr(cookiehost, ']');
        if (closingbracket)
          *closingbracket = 0;
      } else {
        int startsearch = 0;
        char * colon = strchr(cookiehost + startsearch, ':');
        if (colon)
          *colon = 0;
      }
      data->req.cookiehost = cookiehost;
    }
    if (!curl_strequal("Host:", ptr)) {
      data->state.http_host = curl_maprintf("Host:%s", &ptr[5]);
      if (!data->state.http_host)
        return CURLE_OUT_OF_MEMORY;
    }
  } else {
    _Bool ipv6 = (_Bool)data->state.origin->ipv6;
    struct dynbuf tmp;
    size_t hlen;
    CURLcode result;
    curlx_dyn_init(&tmp, (1024 * 1024));
    result = curlx_dyn_addn(&tmp, "Host: ", ((sizeof(("Host: "))) - 1));
    if (!result && ipv6)
      result = curlx_dyn_addn(&tmp, "[", ((sizeof(("["))) - 1));
    if (!result)
      result = curlx_dyn_add(&tmp, data->state.origin->hostname);
    if (!result && ipv6)
      result = curlx_dyn_addn(&tmp, "]", ((sizeof(("]"))) - 1));
    if (!result && ((data->state.origin->port != data->state.origin->scheme->defport) || (data->state.origin->scheme->family != conn->scheme->family))) {
      result = curlx_dyn_addf(&tmp, ":%u", data->state.origin->port);
    }
    data->state.http_host = result ? ((void *)0) : curlx_dyn_take(&tmp, &hlen);
    curlx_dyn_free(&tmp);
    return result;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_target(struct Curl_easy * data, struct dynbuf * r) {
  CURLcode result = CURLE_OK;
  const char * path = data->state.up.path;
  const char * query = data->state.up.query;
  struct connectdata * conn = data->conn;
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_TARGET))) {
    path = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_TARGET));
    query = ((void *)0);
  }
  if (conn->bits.origin_is_proxy) {
    CURLUcode uc;
    char * url;
    CURLU * h = curl_url_dup(data->state.uh);
    if (!h)
      return CURLE_OUT_OF_MEMORY;
    if (!data->state.origin->ipv6 && (data->state.origin->user_hostname != data->state.origin->hostname)) {
      uc = curl_url_set(h, CURLUPART_HOST, data->state.origin->hostname, 0);
      if (uc) {
        curl_url_cleanup(h);
        return CURLE_OUT_OF_MEMORY;
      }
    }
    uc = curl_url_set(h, CURLUPART_FRAGMENT, ((void *)0), 0);
    if (uc) {
      curl_url_cleanup(h);
      return CURLE_OUT_OF_MEMORY;
    }
    if (data->state.origin->scheme == &Curl_scheme_http) {
      uc = curl_url_set(h, CURLUPART_USER, ((void *)0), 0);
      if (uc) {
        curl_url_cleanup(h);
        return CURLE_OUT_OF_MEMORY;
      }
      uc = curl_url_set(h, CURLUPART_PASSWORD, ((void *)0), 0);
      if (uc) {
        curl_url_cleanup(h);
        return CURLE_OUT_OF_MEMORY;
      }
    } else
      if (data->state.creds && (data->state.creds->source != 1)) {
        uc = curl_url_set(h, CURLUPART_USER, data->state.creds->user, (1 << 7));
        if (!uc)
          uc = curl_url_set(h, CURLUPART_PASSWORD, data->state.creds->passwd, (1 << 7));
        if (uc) {
          curl_url_cleanup(h);
          return Curl_uc_to_curlcode(uc);
        }
      }
    uc = curl_url_get(h, CURLUPART_URL, &url, (1 << 1));
    if (uc) {
      curl_url_cleanup(h);
      return CURLE_OUT_OF_MEMORY;
    }
    curl_url_cleanup(h);
    result = curlx_dyn_add(r, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_TARGET)) ? Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_TARGET)) : url);
    Curl_cfree(url);
    if (result)
      return result;
    if ((data->state.origin->scheme == &Curl_scheme_ftp) && data->set.proxy_transfer_mode) {
      size_t len = strlen(path);
      _Bool type_present = 0;
      if ((len >= 7) && !memcmp(&path[len - 7], ";type=", 6)) {
        switch (Curl_raw_toupper(path[len - 1])) {
        case 'A':
        case 'D':
        case 'I':
          type_present = 1;
        break;
        }
      }
      if (!type_present) {
        result = curlx_dyn_addf(r, ";type=%c", data->state.prefer_ascii ? 'a' : 'i');
        if (result)
          return result;
      }
    }
  } else {
    result = curlx_dyn_add(r, path);
    if (result)
      return result;
    if (query)
      result = curlx_dyn_addf(r, "?%s", query);
  }
  return result;
}

c_fn static CURLcode set_post_reader(struct Curl_easy * data, Curl_HttpReq httpreq) {
  CURLcode result;
  switch (httpreq) {
  case HTTPREQ_POST_MIME:
    data->state.mimepost = data->set.a.mimepostp;
  break;
  case HTTPREQ_POST_FORM:
    if (!data->state.formp) {
      data->state.formp = Curl_ccalloc(1, (sizeof(curl_mimepart)));
      if (!data->state.formp)
        return CURLE_OUT_OF_MEMORY;
      Curl_mime_cleanpart(data->state.formp);
      result = Curl_getformdata(data, data->state.formp, data->set.httppost, data->state.fread_func);
      if (result) {
        do {
          Curl_cfree(data->state.formp);
          (data->state.formp) = ((void *)0);
        } while (0);
        return result;
      }
      data->state.mimepost = data->state.formp;
    }
  break;
  default:
    data->state.mimepost = ((void *)0);
  break;
  }
  switch (httpreq) {
  case HTTPREQ_POST_FORM:
  case HTTPREQ_POST_MIME:
    if (data->state.mimepost) {
      const char * cthdr = Curl_checkheaders(data, "Content-Type", ((sizeof(("Content-Type"))) - 1));
      data->state.mimepost->flags |= (1 << 1);
      if (cthdr)
        for (cthdr += 13; *cthdr == ' '; cthdr++)
          ;
      else
        if (data->state.mimepost->kind == MIMEKIND_MULTIPART)
          cthdr = "multipart/form-data";
      curl_mime_headers(data->state.mimepost, data->set.headers, 0);
      result = Curl_mime_prepare_headers(data, data->state.mimepost, cthdr, ((void *)0), MIMESTRATEGY_FORM);
      curl_mime_headers(data->state.mimepost, ((void *)0), 0);
      if (result)
        return result;
      result = Curl_creader_set_mime(data, data->state.mimepost);
      if (result)
        return result;
    } else {
      result = Curl_creader_set_null(data);
    }
  data->state.infilesize = Curl_creader_total_length(data);
  return result;
  default:
    return Curl_creader_set_null(data);
  }
}

c_fn static CURLcode set_reader(struct Curl_easy * data, Curl_HttpReq httpreq) {
  CURLcode result = CURLE_OK;
  curl_off_t postsize = data->state.infilesize;
  do {
  } while (0);
  if (data->req.authneg) {
    return Curl_creader_set_null(data);
  }
  switch (httpreq) {
  case HTTPREQ_PUT:
    return postsize ? Curl_creader_set_fread(data, postsize) : Curl_creader_set_null(data);
  case HTTPREQ_POST_FORM:
  case HTTPREQ_POST_MIME:
    return set_post_reader(data, httpreq);
  case HTTPREQ_POST:
    if (!postsize) {
      result = Curl_creader_set_null(data);
    } else
      if (data->set.postfields) {
        size_t plen = curlx_sotouz_range(postsize, 0, (18446744073709551615UL));
        if (plen == (18446744073709551615UL))
          return CURLE_OUT_OF_MEMORY;
        else
          if (plen)
            result = Curl_creader_set_buf(data, data->set.postfields, plen);
          else
            result = Curl_creader_set_null(data);
      } else {
        _Bool chunked = 0;
        char * ptr = Curl_checkheaders(data, "Transfer-Encoding", ((sizeof(("Transfer-Encoding"))) - 1));
        if (ptr) {
          chunked = Curl_compareheader(ptr, "Transfer-Encoding:", ((sizeof(("Transfer-Encoding:"))) - 1), "chunked", ((sizeof(("chunked"))) - 1));
        }
        result = Curl_creader_set_fread(data, chunked ? -1 : postsize);
      }
  return result;
  default:
    data->state.infilesize = 0;
  return Curl_creader_set_null(data);
  }
}

c_fn static CURLcode http_resume(struct Curl_easy * data, Curl_HttpReq httpreq) {
  if ((HTTPREQ_POST == httpreq || HTTPREQ_POST_FORM == httpreq || HTTPREQ_POST_MIME == httpreq || HTTPREQ_PUT == httpreq) && data->state.resume_from) {
    Curl_failf(data, "HTTP upload cannot be resumed");
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_req_set_TE(struct Curl_easy * data, struct dynbuf * req, int httpversion) {
  CURLcode result = CURLE_OK;
  const char * ptr;
  ptr = Curl_checkheaders(data, "Transfer-Encoding", ((sizeof(("Transfer-Encoding"))) - 1));
  if (ptr) {
    data->req.upload_chunky = Curl_compareheader(ptr, "Transfer-Encoding:", ((sizeof(("Transfer-Encoding:"))) - 1), "chunked", ((sizeof(("chunked"))) - 1));
    if (data->req.upload_chunky && (httpversion >= 20)) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "suppressing chunked transfer encoding on connection using HTTP version 2 or higher");
      } while (0);
      data->req.upload_chunky = 0;
    }
  } else {
    curl_off_t req_clen = Curl_creader_total_length(data);
    if (req_clen < 0) {
      if (httpversion > 10) {
        data->req.upload_chunky = (httpversion < 20);
      } else {
        Curl_failf(data, "Chunky upload is not supported by HTTP 1.0");
        return CURLE_UPLOAD_FAILED;
      }
    } else {
      data->req.upload_chunky = 0;
    }
    if (data->req.upload_chunky)
      result = curlx_dyn_add(req, "Transfer-Encoding: chunked\x0d\x0a");
  }
  return result;
}

c_fn static CURLcode addexpect(struct Curl_easy * data, struct dynbuf * r, int httpversion, _Bool * announced_exp100) {
  CURLcode result;
  char * ptr;
  *announced_exp100 = 0;
  if (data->req.upgr101 != UPGR101_NONE)
    return CURLE_OK;
  ptr = Curl_checkheaders(data, "Expect", ((sizeof(("Expect"))) - 1));
  if (ptr) {
    *announced_exp100 = Curl_compareheader(ptr, "Expect:", ((sizeof(("Expect:"))) - 1), "100-continue", ((sizeof(("100-continue"))) - 1));
  } else
    if (!data->state.disableexpect && (httpversion == 11)) {
      curl_off_t client_len = Curl_creader_client_length(data);
      if (client_len > (1024 * 1024) || client_len < 0) {
        result = curlx_dyn_addn(r, "Expect: 100-continue\x0d\x0a", ((sizeof(("Expect: 100-continue\x0d\x0a"))) - 1));
        if (result)
          return result;
        *announced_exp100 = 1;
      }
    }
  return CURLE_OK;
}

c_fn static CURLcode http_add_content_hds(struct Curl_easy * data, struct dynbuf * r, int httpversion, Curl_HttpReq httpreq) {
  CURLcode result = CURLE_OK;
  curl_off_t req_clen;
  _Bool announced_exp100 = 0;
  do {
  } while (0);
  if (data->req.upload_chunky) {
    result = Curl_httpchunk_add_reader(data);
    if (result)
      return result;
  }
  req_clen = Curl_creader_total_length(data);
  switch (httpreq) {
  case HTTPREQ_PUT:
  case HTTPREQ_POST:
  case HTTPREQ_POST_FORM:
  case HTTPREQ_POST_MIME:
    if (req_clen >= 0 && !data->req.upload_chunky && (data->req.authneg || !Curl_checkheaders(data, "Content-Length", ((sizeof(("Content-Length"))) - 1)))) {
      result = curlx_dyn_addf(r, "Content-Length: %ld\x0d\x0a", req_clen);
    }
  if (result)
    goto out;
  if (data->state.mimepost && ((httpreq == HTTPREQ_POST_FORM) || (httpreq == HTTPREQ_POST_MIME))) {
    struct curl_slist * hdr;
    for (hdr = data->state.mimepost->curlheaders; hdr; hdr = hdr->next) {
      result = curlx_dyn_addf(r, "%s\x0d\x0a", hdr->data);
      if (result)
        goto out;
    }
  }
  if (httpreq == HTTPREQ_POST && !Curl_checkheaders(data, "Content-Type", ((sizeof(("Content-Type"))) - 1))) {
    result = curlx_dyn_addn(r, "Content-Type: application/x-www-form-urlencoded\x0d\x0a", ((sizeof(("Content-Type: application/x-www-form-urlencoded\x0d\x0a"))) - 1));
    if (result)
      goto out;
  }
  result = addexpect(data, r, httpversion, &announced_exp100);
  if (result)
    goto out;
  break;
  default:
    break;
  }
  Curl_pgrsSetUploadSize(data, req_clen);
  if (announced_exp100)
    result = http_exp100_add_reader(data);
  out:
  return result;
}

c_fn static CURLcode http_cookies(struct Curl_easy * data, struct dynbuf * r) {
  CURLcode result = CURLE_OK;
  const char * addcookies = ((void *)0);
  _Bool linecap = 0;
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_COOKIE)) && !Curl_checkheaders(data, "Cookie", ((sizeof(("Cookie"))) - 1)) && Curl_auth_allowed_to_host(data))
    addcookies = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_COOKIE));
  if (data->cookies || addcookies) {
    struct Curl_llist list;
    int count = 0;
    if (data->cookies && data->state.cookie_engine) {
      _Bool okay;
      const char * host = data->req.cookiehost ? data->req.cookiehost : data->state.origin->hostname;
      Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
      result = Curl_cookie_getlist(data, &okay, host, &list);
      if (!result && okay) {
        struct Curl_llist_node * n;
        size_t clen = 8;
        for (n = Curl_llist_head(&list); n; n = Curl_node_next(n)) {
          struct Cookie * co = Curl_node_elem(n);
          if (co->value) {
            size_t add;
            if (!count) {
              result = curlx_dyn_addn(r, "Cookie: ", ((sizeof(("Cookie: "))) - 1));
              if (result)
                break;
            }
            add = strlen(co->name) + strlen(co->value) + 1;
            if (clen + add >= 8190) {
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "Restricted outgoing cookies due to header size, '%s' not sent", co->name);
              } while (0);
              linecap = 1;
              break;
            }
            result = curlx_dyn_addf(r, "%s%s=%s", count ? "; " : "", co->name, co->value);
            if (result)
              break;
            clen += add + (count ? 2 : 0);
            count++;
          }
        }
        Curl_llist_destroy(&list, ((void *)0));
      }
      Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
    }
    if (addcookies && !result && !linecap) {
      if (!count)
        result = curlx_dyn_addn(r, "Cookie: ", ((sizeof(("Cookie: "))) - 1));
      if (!result) {
        result = curlx_dyn_addf(r, "%s%s", count ? "; " : "", addcookies);
        count++;
      }
    }
    if (count && !result)
      result = curlx_dyn_addn(r, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
    if (result)
      return result;
  }
  return result;
}

c_fn static CURLcode http_range(struct Curl_easy * data, Curl_HttpReq httpreq) {
  if (data->state.use_range) {
    if (((httpreq == HTTPREQ_GET) || (httpreq == HTTPREQ_HEAD)) && !Curl_checkheaders(data, "Range", ((sizeof(("Range"))) - 1))) {
      Curl_cfree(data->state.rangeline);
      data->state.rangeline = curl_maprintf("Range: bytes=%s\x0d\x0a", data->state.range);
      if (!data->state.rangeline)
        return CURLE_OUT_OF_MEMORY;
    } else
      if ((httpreq == HTTPREQ_POST || httpreq == HTTPREQ_PUT) && !Curl_checkheaders(data, "Content-Range", ((sizeof(("Content-Range"))) - 1))) {
        curl_off_t req_clen = Curl_creader_total_length(data);
        Curl_cfree(data->state.rangeline);
        if (data->set.set_resume_from < 0) {
          data->state.rangeline = curl_maprintf("Content-Range: bytes 0-%ld/%ld\x0d\x0a", req_clen - 1, req_clen);
        } else
          if (data->state.resume_from) {
            curl_off_t total_len = data->req.authneg ? data->state.infilesize : (data->state.resume_from + req_clen);
            data->state.rangeline = curl_maprintf("Content-Range: bytes %s%ld/%ld\x0d\x0a", data->state.range, total_len - 1, total_len);
          } else {
            data->state.rangeline = curl_maprintf("Content-Range: bytes %s/%ld\x0d\x0a", data->state.range, req_clen);
          }
        if (!data->state.rangeline)
          return CURLE_OUT_OF_MEMORY;
      }
  }
  return CURLE_OK;
}

c_fn static CURLcode http_firstwrite(struct Curl_easy * data) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  if (data->req.newurl) {
    if (conn->bits.close) {
      ((data)->req.io_flags &= (uint8_t)~(1 << 0));
      k->done = 1;
      return CURLE_OK;
    }
    k->ignorebody = 1;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Ignoring the response-body");
    } while (0);
  }
  if (data->state.resume_from && !k->content_range && (data->state.httpreq == HTTPREQ_GET) && !k->ignorebody) {
    if (k->size == data->state.resume_from) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "The entire document is already downloaded");
      } while (0);
      Curl_conncontrol((conn), 2);
      ((data)->req.io_flags &= (uint8_t)~(1 << 0));
      k->done = 1;
      return CURLE_OK;
    }
    Curl_failf(data, "HTTP server does not seem to support byte ranges. Cannot resume.");
    return CURLE_RANGE_ERROR;
  }
  if (data->set.timecondition && !data->state.range && !Curl_meets_timecondition(data, k->timeofdoc)) {
    k->done = 1;
    data->info.httpcode = 304;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Simulate an HTTP 304 response");
    } while (0);
    Curl_conncontrol((conn), 2);
    return CURLE_OK;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_add_connection_hd(struct Curl_easy * data, struct dynbuf * req) {
  struct curl_slist * head;
  const char * sep = "Connection: ";
  CURLcode result = CURLE_OK;
  size_t rlen = curlx_dyn_len(req);
  _Bool skip;
  for (head = data->set.headers; head; head = head->next) {
    if (curl_strnequal(head->data, "Connection", 10) && ((((head->data[10]) == ':') || ((head->data[10]) == ';'))) && !http_header_is_empty(head->data)) {
      char * value;
      result = copy_custom_value(head->data, &value);
      if (result)
        return result;
      result = curlx_dyn_addf(req, "%s%s", sep, value);
      sep = ", ";
      Curl_cfree(value);
      break;
    }
  }
  if (!result && data->state.http_hd_te) {
    result = curlx_dyn_addf(req, "%s%s", sep, "TE");
    sep = ", ";
  }
  if (!result && data->state.http_hd_upgrade) {
    result = curlx_dyn_addf(req, "%s%s", sep, "Upgrade");
    sep = ", ";
  }
  if (!result && data->state.http_hd_h2_settings) {
    result = curlx_dyn_addf(req, "%s%s", sep, "HTTP2-Settings");
  }
  if (!result && (rlen < curlx_dyn_len(req)))
    result = curlx_dyn_addn(req, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
  if (result)
    return result;
  skip = 1;
  for (head = data->set.headers; head; head = head->next) {
    if (curl_strnequal(head->data, "Connection", 10) && ((((head->data[10]) == ':') || ((head->data[10]) == ';'))) && !http_header_is_empty(head->data)) {
      if (skip) {
        skip = 0;
        continue;
      }
      result = curlx_dyn_addf(req, "%s\x0d\x0a", head->data);
      if (result)
        return result;
    }
  }
  return CURLE_OK;
}

c_typedef enum { H1_HD_REQUEST, H1_HD_HOST, H1_HD_PROXY_AUTH, H1_HD_AUTH, H1_HD_RANGE, H1_HD_USER_AGENT, H1_HD_ACCEPT, H1_HD_TE, H1_HD_ACCEPT_ENCODING, H1_HD_REFERER, H1_HD_PROXY_CONNECTION, H1_HD_TRANSFER_ENCODING, H1_HD_ALT_USED, H1_HD_UPGRADE, H1_HD_COOKIES, H1_HD_CONDITIONALS, H1_HD_CUSTOM, H1_HD_CONTENT, H1_HD_CONNECTION, H1_HD_LAST } http_hd_t;

c_fn static CURLcode http_add_hd(struct Curl_easy * data, struct dynbuf * req, http_hd_t id, unsigned char httpversion, const char * method, _Bool is_connect, Curl_HttpReq httpreq) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  switch (id) {
  case H1_HD_REQUEST:
    result = curlx_dyn_addf(req, "%s ", method);
  if (!result)
    result = http_target(data, req);
  if (!result)
    result = curlx_dyn_addf(req, " HTTP/%s\x0d\x0a", get_http_string(httpversion));
  break;
  case H1_HD_HOST:
    if (data->state.http_host) {
      result = curlx_dyn_add(req, data->state.http_host);
      if (!result)
        result = curlx_dyn_addn(req, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
    }
  break;
  case H1_HD_PROXY_AUTH:
    if (data->req.hd_proxy_auth && (conn->bits.origin_is_proxy || is_connect))
      result = curlx_dyn_add(req, data->req.hd_proxy_auth);
  break;
  case H1_HD_AUTH:
    if (data->req.hd_auth && !is_connect)
      result = curlx_dyn_add(req, data->req.hd_auth);
  break;
  case H1_HD_RANGE:
    if (data->state.use_range && data->state.rangeline)
      result = curlx_dyn_add(req, data->state.rangeline);
  break;
  case H1_HD_USER_AGENT:
    {
      const char * ua = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_USERAGENT));
      if (ua && *ua && !Curl_checkheaders(data, "User-Agent", ((sizeof(("User-Agent"))) - 1)))
        result = curlx_dyn_addf(req, "User-Agent: %s\x0d\x0a", ua);
      break;
    }
  case H1_HD_ACCEPT:
    if (!Curl_checkheaders(data, "Accept", ((sizeof(("Accept"))) - 1)))
      result = curlx_dyn_add(req, "Accept: */*\x0d\x0a");
  break;
  case H1_HD_TE:
    if (!Curl_checkheaders(data, "TE", ((sizeof(("TE"))) - 1)) && data->set.http_transfer_encoding) {
      data->state.http_hd_te = 1;
      result = curlx_dyn_add(req, "TE: gzip\x0d\x0a");
    }
  break;
  case H1_HD_ACCEPT_ENCODING:
    {
      const char * enc = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_ENCODING));
      if (enc && !Curl_checkheaders(data, "Accept-Encoding", ((sizeof(("Accept-Encoding"))) - 1)))
        result = curlx_dyn_addf(req, "Accept-Encoding: %s\x0d\x0a", enc);
      break;
    }
  case H1_HD_REFERER:
    if (Curl_bufref_ptr(&data->state.referer) && !Curl_checkheaders(data, "Referer", ((sizeof(("Referer"))) - 1)))
      result = curlx_dyn_addf(req, "Referer: %s\x0d\x0a", Curl_bufref_ptr(&data->state.referer));
  break;
  case H1_HD_PROXY_CONNECTION:
    if (conn->bits.origin_is_proxy && !Curl_checkheaders(data, "Proxy-Connection", ((sizeof(("Proxy-Connection"))) - 1)) && !Curl_checkProxyheaders(data, conn, "Proxy-Connection", ((sizeof(("Proxy-Connection"))) - 1)))
      result = curlx_dyn_add(req, "Proxy-Connection: Keep-Alive\x0d\x0a");
  break;
  case H1_HD_TRANSFER_ENCODING:
    result = http_req_set_TE(data, req, httpversion);
  break;
  case H1_HD_ALT_USED:
    if (conn->bits.altused && conn->via_peer && !Curl_checkheaders(data, "Alt-Used", ((sizeof(("Alt-Used"))) - 1)))
      result = curlx_dyn_addf(req, "Alt-Used: %s:%u\x0d\x0a", conn->via_peer->hostname, conn->via_peer->port);
  break;
  case H1_HD_UPGRADE:
    if (!Curl_conn_is_ssl(conn) && (httpversion < 20) && (data->state.http_neg.wanted & (1 << 1)) && data->state.http_neg.h2_upgrade) {
      result = CURLE_UNSUPPORTED_PROTOCOL;
    }
  if (!result && conn->scheme->protocol & ((1L << 30) | ((curl_prot_t)1 << 31)))
    result = Curl_ws_request(data, req);
  break;
  case H1_HD_COOKIES:
    result = http_cookies(data, req);
  break;
  case H1_HD_CONDITIONALS:
    result = Curl_add_timecondition(data, req);
  break;
  case H1_HD_CUSTOM:
    result = Curl_add_custom_headers(data, httpversion, req);
  break;
  case H1_HD_CONTENT:
    result = http_add_content_hds(data, req, httpversion, httpreq);
  break;
  case H1_HD_CONNECTION:
    {
      result = http_add_connection_hd(data, req);
      break;
    }
  case H1_HD_LAST:
    result = curlx_dyn_addn(req, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
  break;
  }
  return result;
}

c_fn CURLcode Curl_http(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  Curl_HttpReq httpreq;
  const char * method;
  struct dynbuf req;
  unsigned char httpversion;
  size_t hd_id;
  *done = 1;
  curlx_dyn_init(&req, (1024 * 1024));
  curlx_dyn_reset(&data->state.headerb);
  data->state.maybe_folded = 0;
  data->state.leading_unfold = 0;
  result = Curl_headers_init(data);
  if (result)
    goto out;
  data->state.http_hd_te = 0;
  data->state.http_hd_upgrade = 0;
  data->state.http_hd_h2_settings = 0;
  Curl_http_method(data, &method, &httpreq);
  result = http_set_aptr_host(data);
  if (!result)
    result = Curl_http_output_auth(data, data->conn, httpreq, method, data->state.up.path, data->state.up.query, 0);
  if (!result)
    result = set_reader(data, httpreq);
  if (!result)
    result = http_resume(data, httpreq);
  if (!result)
    result = http_range(data, httpreq);
  if (result)
    goto out;
  httpversion = http_request_version(data);
  for (hd_id = 0; hd_id <= H1_HD_LAST; ++hd_id) {
    result = http_add_hd(data, &req, (http_hd_t)hd_id, httpversion, method, 0, httpreq);
    if (result)
      goto out;
  }
  Curl_xfer_setup_sendrecv(data, -1);
  result = Curl_req_send(data, &req, httpversion);
  if ((httpversion >= 20) && data->req.upload_chunky)
    data->req.upload_chunky = 0;
  out:
  if (result == CURLE_TOO_LARGE)
    Curl_failf(data, "HTTP request too large");
  curlx_dyn_free(&req);
  return result;
}

c_typedef enum { STATUS_UNKNOWN, STATUS_DONE, STATUS_BAD } statusline;

c_fn static _Bool checkprefixmax(const char * prefix, size_t plen, const char * buffer, size_t blen) {
  size_t ch = ((plen) < (blen) ? (plen) : (blen));
  return curl_strnequal(prefix, buffer, ch);
}

c_fn static statusline checkhttpprefix(struct Curl_easy * data, const char * s, size_t len) {
  statusline rc = STATUS_BAD;
  statusline onmatch = len >= 5 ? STATUS_DONE : STATUS_UNKNOWN;
  size_t i;
  for (i = 0; i < ((data->set.a.http200aliases) ? (data->set.a.http200aliases)->n : 0); ++i) {
    struct Curl_str * alias = ((data->set.a.http200aliases) && ((i) < (data->set.a.http200aliases)->n) ? &(data->set.a.http200aliases)->strs[(i)] : ((void *)0));
    if (alias && checkprefixmax(alias->str, alias->len, s, len)) {
      rc = onmatch;
      break;
    }
  }
  if ((rc != STATUS_DONE) && checkprefixmax("HTTP/", ((sizeof(("HTTP/"))) - 1), s, len))
    rc = onmatch;
  return rc;
}

c_fn static statusline checkrtspprefix(struct Curl_easy * data, const char * s, size_t len) {
  statusline status = STATUS_BAD;
  statusline onmatch = len >= 5 ? STATUS_DONE : STATUS_UNKNOWN;
  (void)data;
  if (checkprefixmax("RTSP/", ((sizeof(("RTSP/"))) - 1), s, len))
    status = onmatch;
  return status;
}

c_fn static statusline checkprotoprefix(struct Curl_easy * data, struct connectdata * conn, const char * s, size_t len) {
  if (conn->scheme->protocol & (1L << 18))
    return checkrtspprefix(data, s, len);
  return checkhttpprefix(data, s, len);
}

c_fn static CURLcode http_header_a(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct SingleRequest * k = &data->req;
  const char * v = (data->asi && (k->httpcode / 100 >= 2) && (Curl_xfer_is_secure(data) || 0)) ? ((((hdlen) >= ((sizeof(("Alt-Svc:"))) - 1)) && (hd) && curl_strnequal("Alt-Svc:", hd, (sizeof(("Alt-Svc:"))) - 1)) ? ((hd) + ((sizeof(("Alt-Svc:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    enum alpnid id = (k->httpversion == 30) ? ALPN_h3 : (k->httpversion == 20) ? ALPN_h2 : ALPN_h1;
    return Curl_altsvc_parse(data, data->asi, v, data->state.origin, id);
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_c(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  const char * v;
  v = (!k->http_bodyless && !data->set.ignorecl && !k->ignore_cl) ? ((((hdlen) >= ((sizeof(("Content-Length:"))) - 1)) && (hd) && curl_strnequal("Content-Length:", hd, (sizeof(("Content-Length:"))) - 1)) ? ((hd) + ((sizeof(("Content-Length:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    do {
      curl_off_t contentlength;
      int offt = curlx_str_numblanks(&v, &contentlength);
      if (offt == 7) {
        if (data->set.max_filesize) {
          Curl_failf(data, "Maximum file size exceeded");
          return CURLE_FILESIZE_EXCEEDED;
        }
        Curl_conncontrol((conn), 2);
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Overflow Content-Length: value");
        } while (0);
        return CURLE_OK;
      } else {
        if ((offt == 0) && ((k->size == -1) || (k->size == contentlength))) {
          k->size = contentlength;
          curlx_str_passblanks(&v);
          if (!curlx_str_single(&v, ','))
            continue;
          if (!curlx_str_newline(&v)) {
            k->maxdownload = k->size;
            return CURLE_OK;
          }
        }
        Curl_failf(data, "Invalid Content-Length: value");
        return CURLE_WEIRD_SERVER_REPLY;
      }
    } while (1);
  }
  v = (!k->http_bodyless && Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_ENCODING))) ? ((((hdlen) >= ((sizeof(("Content-Encoding:"))) - 1)) && (hd) && curl_strnequal("Content-Encoding:", hd, (sizeof(("Content-Encoding:"))) - 1)) ? ((hd) + ((sizeof(("Content-Encoding:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    return Curl_build_unencoding_stack(data, v, 0);
  }
  v = ((((hdlen) >= ((sizeof(("Content-Type:"))) - 1)) && (hd) && curl_strnequal("Content-Type:", hd, (sizeof(("Content-Type:"))) - 1)) ? ((hd) + ((sizeof(("Content-Type:"))) - 1)) : ((void *)0));
  if (v && (k->httpcode / 100 >= 2)) {
    char * contenttype = Curl_copy_header_value(hd);
    if (!contenttype)
      return CURLE_OUT_OF_MEMORY;
    if (!*contenttype)
      Curl_cfree(contenttype);
    else {
      Curl_cfree(data->info.contenttype);
      data->info.contenttype = contenttype;
    }
    return CURLE_OK;
  }
  if ((k->httpversion < 20) && ((((hdlen) >= ((sizeof(("Connection:"))) - 1)) && curl_strnequal("Connection:", hd, (sizeof(("Connection:"))) - 1)) && ((hdlen) > (((sizeof(("Connection:"))) - 1) + ((sizeof(("close"))) - 1))) && Curl_compareheader(hd, "Connection:", ((sizeof(("Connection:"))) - 1), "close", ((sizeof(("close"))) - 1)))) {
    Curl_conncontrol((conn), 1);
    return CURLE_OK;
  }
  if ((k->httpversion == 10) && ((((hdlen) >= ((sizeof(("Connection:"))) - 1)) && curl_strnequal("Connection:", hd, (sizeof(("Connection:"))) - 1)) && ((hdlen) > (((sizeof(("Connection:"))) - 1) + ((sizeof(("keep-alive"))) - 1))) && Curl_compareheader(hd, "Connection:", ((sizeof(("Connection:"))) - 1), "keep-alive", ((sizeof(("keep-alive"))) - 1)))) {
    Curl_conncontrol((conn), 0);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "HTTP/1.0 connection set to keep alive");
    } while (0);
    return CURLE_OK;
  }
  v = !k->http_bodyless ? ((((hdlen) >= ((sizeof(("Content-Range:"))) - 1)) && (hd) && curl_strnequal("Content-Range:", hd, (sizeof(("Content-Range:"))) - 1)) ? ((hd) + ((sizeof(("Content-Range:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    const char * ptr = v;
    while (*ptr && !(((*ptr) >= '0') && ((*ptr) <= '9')) && *ptr != '*')
      ptr++;
    if ((((*ptr) >= '0') && ((*ptr) <= '9'))) {
      if (!curlx_str_number(&ptr, &k->offset, 9223372036854775807L) && (data->state.resume_from == k->offset))
        k->content_range = 1;
    } else
      if (*ptr == '*' && ptr[1] == '/' && k->httpcode == 416 && data->state.resume_from && data->state.httpreq == HTTPREQ_GET) {
        curl_off_t total;
        ptr += 2;
        if (!curlx_str_number(&ptr, &total, 9223372036854775807L)) {
          while ((((*ptr) == ' ') || ((*ptr) == '\x09')))
            ptr++;
          if ((*ptr == '\x0d' || *ptr == '\x0a' || !*ptr) && total != data->state.resume_from) {
            Curl_failf(data, "Cannot resume: remote file size differs from offset");
            return CURLE_RANGE_ERROR;
          }
        }
      } else
        if (k->httpcode < 300)
          data->state.resume_from = 0;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_l(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  const char * v = (!k->http_bodyless && (data->set.timecondition || data->set.get_filetime)) ? ((((hdlen) >= ((sizeof(("Last-Modified:"))) - 1)) && (hd) && curl_strnequal("Last-Modified:", hd, (sizeof(("Last-Modified:"))) - 1)) ? ((hd) + ((sizeof(("Last-Modified:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    if (Curl_getdate_capped(v, &k->timeofdoc))
      k->timeofdoc = 0;
    if (data->set.get_filetime)
      data->info.filetime = k->timeofdoc;
    return CURLE_OK;
  }
  if ((((hdlen) >= ((sizeof(("Location:"))) - 1)) && curl_strnequal("Location:", hd, (sizeof(("Location:"))) - 1)) && (k->httpcode / 100 >= 2)) {
    char * location = Curl_copy_header_value(hd);
    if (!location)
      return CURLE_OUT_OF_MEMORY;
    if (!*location || (data->req.location && !strcmp(data->req.location, location))) {
      Curl_cfree(location);
      return CURLE_OK;
    } else {
      if (data->req.location) {
        Curl_failf(data, "Multiple Location headers");
        Curl_cfree(location);
        return CURLE_WEIRD_SERVER_REPLY;
      }
      data->req.location = location;
      if (data->set.http_follow_mode && (k->httpcode / 100 == 3)) {
        CURLcode result;
        do {
        } while (0);
        data->req.newurl = Curl_cstrdup(data->req.location);
        if (!data->req.newurl)
          return CURLE_OUT_OF_MEMORY;
        result = http_perhapsrewind(data, conn);
        if (result)
          return result;
        data->state.this_is_a_follow = 1;
      }
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_p(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct SingleRequest * k = &data->req;
  const char * v = ((((hdlen) >= ((sizeof(("Proxy-Connection:"))) - 1)) && (hd) && curl_strnequal("Proxy-Connection:", hd, (sizeof(("Proxy-Connection:"))) - 1)) ? ((hd) + ((sizeof(("Proxy-Connection:"))) - 1)) : ((void *)0));
  if (v && (k->httpcode / 100 >= 2)) {
    struct connectdata * conn = data->conn;
    if ((k->httpversion == 10) && conn->http_proxy.peer && ((((hdlen) >= ((sizeof(("Proxy-Connection:"))) - 1)) && curl_strnequal("Proxy-Connection:", hd, (sizeof(("Proxy-Connection:"))) - 1)) && ((hdlen) > (((sizeof(("Proxy-Connection:"))) - 1) + ((sizeof(("keep-alive"))) - 1))) && Curl_compareheader(hd, "Proxy-Connection:", ((sizeof(("Proxy-Connection:"))) - 1), "keep-alive", ((sizeof(("keep-alive"))) - 1)))) {
      Curl_conncontrol((conn), 0);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "HTTP/1.0 proxy connection set to keep alive");
      } while (0);
    } else
      if ((k->httpversion == 11) && conn->http_proxy.peer && ((((hdlen) >= ((sizeof(("Proxy-Connection:"))) - 1)) && curl_strnequal("Proxy-Connection:", hd, (sizeof(("Proxy-Connection:"))) - 1)) && ((hdlen) > (((sizeof(("Proxy-Connection:"))) - 1) + ((sizeof(("close"))) - 1))) && Curl_compareheader(hd, "Proxy-Connection:", ((sizeof(("Proxy-Connection:"))) - 1), "close", ((sizeof(("close"))) - 1)))) {
        Curl_conncontrol((conn), 1);
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "HTTP/1.1 proxy connection set close");
        } while (0);
      }
    return CURLE_OK;
  }
  if ((407 == k->httpcode) && (((hdlen) >= ((sizeof(("Proxy-authenticate:"))) - 1)) && curl_strnequal("Proxy-authenticate:", hd, (sizeof(("Proxy-authenticate:"))) - 1))) {
    char * auth;
    CURLcode result;
    if (!data->conn->bits.origin_is_proxy)
      return CURLE_OK;
    auth = Curl_copy_header_value(hd);
    result = auth ? CURLE_OK : CURLE_OUT_OF_MEMORY;
    if (!result) {
      result = Curl_http_input_auth(data, 1, auth);
      Curl_cfree(auth);
    }
    return result;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_r(struct Curl_easy * data, const char * hd, size_t hdlen) {
  const char * v = ((((hdlen) >= ((sizeof(("Retry-After:"))) - 1)) && (hd) && curl_strnequal("Retry-After:", hd, (sizeof(("Retry-After:"))) - 1)) ? ((hd) + ((sizeof(("Retry-After:"))) - 1)) : ((void *)0));
  if (v && (data->req.httpcode / 100 >= 2)) {
    curl_off_t retry_after = 0;
    time_t date = 0;
    curlx_str_passblanks(&v);
    if (!Curl_getdate_capped(v, &date)) {
      time_t current = time(((void *)0));
      if (date >= current)
        retry_after = date - current;
    } else
      (void)curlx_str_number(&v, &retry_after, 9223372036854775807L);
    if (retry_after > 21600)
      retry_after = 21600;
    data->info.retry_after = retry_after;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_s(struct Curl_easy * data, const char * hd, size_t hdlen) {
  const char * v;
  v = (data->cookies && data->state.cookie_engine && (data->req.httpcode / 100 >= 2)) ? ((((hdlen) >= ((sizeof(("Set-Cookie:"))) - 1)) && (hd) && curl_strnequal("Set-Cookie:", hd, (sizeof(("Set-Cookie:"))) - 1)) ? ((hd) + ((sizeof(("Set-Cookie:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    const char * host = data->req.cookiehost ? data->req.cookiehost : data->state.origin->hostname;
    const unsigned char secure_context = Curl_secure_context(data, host, strlen(host)) ? (1 << 2) : 0;
    CURLcode result;
    Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
    result = Curl_cookie_add(data, data->cookies, v, host, data->state.up.path, (1 << 0) | secure_context);
    Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
    return result;
  }
  v = (data->hsts && (data->req.httpcode / 100 >= 2) && (Curl_xfer_is_secure(data) || 0)) ? ((((hdlen) >= ((sizeof(("Strict-Transport-Security:"))) - 1)) && (hd) && curl_strnequal("Strict-Transport-Security:", hd, (sizeof(("Strict-Transport-Security:"))) - 1)) ? ((hd) + ((sizeof(("Strict-Transport-Security:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    CURLcode result = Curl_hsts_parse(data->hsts, data->state.origin->hostname, v);
    if (result) {
      if (result == CURLE_OUT_OF_MEMORY)
        return result;
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Illegal STS header skipped");
      } while (0);
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_t(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  const char * v = (!k->http_bodyless && (data->state.httpreq != HTTPREQ_HEAD) && (k->httpcode != 304)) ? ((((hdlen) >= ((sizeof(("Transfer-Encoding:"))) - 1)) && (hd) && curl_strnequal("Transfer-Encoding:", hd, (sizeof(("Transfer-Encoding:"))) - 1)) ? ((hd) + ((sizeof(("Transfer-Encoding:"))) - 1)) : ((void *)0)) : ((void *)0);
  if (v) {
    CURLcode result = Curl_build_unencoding_stack(data, v, 1);
    if (result)
      return result;
    if (!k->chunk) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "HTTP/1.1 transfer-encoding without chunks");
      } while (0);
      Curl_conncontrol((conn), 1);
      k->ignore_cl = 1;
    }
    return CURLE_OK;
  }
  v = ((((hdlen) >= ((sizeof(("Trailer:"))) - 1)) && (hd) && curl_strnequal("Trailer:", hd, (sizeof(("Trailer:"))) - 1)) ? ((hd) + ((sizeof(("Trailer:"))) - 1)) : ((void *)0));
  if (v) {
    data->req.resp_trailer = 1;
    return CURLE_OK;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_header_w(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct SingleRequest * k = &data->req;
  CURLcode result = CURLE_OK;
  if ((401 == k->httpcode) && (((hdlen) >= ((sizeof(("WWW-Authenticate:"))) - 1)) && curl_strnequal("WWW-Authenticate:", hd, (sizeof(("WWW-Authenticate:"))) - 1))) {
    char * auth = Curl_copy_header_value(hd);
    if (!auth)
      result = CURLE_OUT_OF_MEMORY;
    else {
      result = Curl_http_input_auth(data, 0, auth);
      Curl_cfree(auth);
    }
  }
  return result;
}

c_fn static CURLcode http_header(struct Curl_easy * data, const char * hd, size_t hdlen) {
  CURLcode result = CURLE_OK;
  switch (hd[0]) {
  case 'a':
  case 'A':
    result = http_header_a(data, hd, hdlen);
  break;
  case 'c':
  case 'C':
    result = http_header_c(data, hd, hdlen);
  break;
  case 'l':
  case 'L':
    result = http_header_l(data, hd, hdlen);
  break;
  case 'p':
  case 'P':
    result = http_header_p(data, hd, hdlen);
  break;
  case 'r':
  case 'R':
    result = http_header_r(data, hd, hdlen);
  break;
  case 's':
  case 'S':
    result = http_header_s(data, hd, hdlen);
  break;
  case 't':
  case 'T':
    result = http_header_t(data, hd, hdlen);
  break;
  case 'w':
  case 'W':
    result = http_header_w(data, hd, hdlen);
  break;
  }
  if (!result) {
    struct connectdata * conn = data->conn;
    if (conn->scheme->protocol & (1L << 18))
      result = Curl_rtsp_parseheader(data, hd);
  }
  return result;
}

c_fn static CURLcode http_statusline(struct Curl_easy * data, struct connectdata * conn) {
  struct SingleRequest * k = &data->req;
  switch (k->httpversion) {
  case 10:
  case 11:
    if (k->httpversion_sent && (k->httpversion / 10 != k->httpversion_sent / 10)) {
      Curl_failf(data, "Version mismatch (from HTTP/%d to HTTP/%d)", k->httpversion_sent / 10, k->httpversion / 10);
      return CURLE_WEIRD_SERVER_REPLY;
    }
  break;
  default:
    Curl_failf(data, "Unsupported HTTP version (%d.%d) in response", k->httpversion / 10, k->httpversion % 10);
  return CURLE_UNSUPPORTED_PROTOCOL;
  }
  data->info.httpcode = k->httpcode;
  data->info.httpversion = k->httpversion;
  conn->httpversion_seen = k->httpversion;
  if (!data->state.http_neg.rcvd_min || data->state.http_neg.rcvd_min > k->httpversion)
    data->state.http_neg.rcvd_min = k->httpversion;
  if (data->state.resume_from && data->state.httpreq == HTTPREQ_GET && k->httpcode == 416) {
    k->ignorebody = 1;
  }
  if (k->httpversion == 10) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "HTTP 1.0, assume close after body");
    } while (0);
    Curl_conncontrol((conn), 1);
  }
  k->http_bodyless = k->httpcode >= 100 && k->httpcode < 200;
  switch (k->httpcode) {
  case 304:
    if (data->set.timecondition)
      data->info.timecond = 1;
  __c_fallthrough;
  case 204:
    k->size = 0;
  k->maxdownload = 0;
  k->http_bodyless = 1;
  break;
  default:
    break;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_size(struct Curl_easy * data) {
  struct SingleRequest * k = &data->req;
  if (data->req.ignore_cl || k->chunk) {
    k->size = k->maxdownload = -1;
  } else
    if (k->size != -1) {
      if (data->set.max_filesize && !k->ignorebody && (k->size > data->set.max_filesize)) {
        Curl_failf(data, "Maximum file size exceeded");
        return CURLE_FILESIZE_EXCEEDED;
      }
      if (k->ignorebody)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "setting size while ignoring");
        } while (0);
      Curl_pgrsSetDownloadSize(data, k->size);
      k->maxdownload = k->size;
    }
  return CURLE_OK;
}

c_fn CURLcode Curl_verify_header(struct Curl_easy * data, const char * hd, size_t hdlen) {
  struct SingleRequest * k = &data->req;
  const char * nul = (const void *)(memchr(hd, '\x00', hdlen));
  const char * cr = (const void *)(memchr(hd, '\x0d', nul ? (size_t)(nul - hd) : hdlen));
  if (cr && ((size_t)(cr - hd) < hdlen - 2)) {
    Curl_failf(data, "Carriage return found in header");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  if (nul) {
    Curl_failf(data, "NUL byte in header");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  if (k->headerline < 2)
    return CURLE_OK;
  if (((hd[0] == ' ') || (hd[0] == '\x09')) && k->headerline > 2)
    ;
  else
    if (!(const void *)(memchr(hd, ':', hdlen))) {
      Curl_failf(data, "Header without colon");
      return CURLE_WEIRD_SERVER_REPLY;
    }
  return CURLE_OK;
}

c_fn CURLcode Curl_bump_headersize(struct Curl_easy * data, size_t delta, _Bool connect_only) {
  size_t bad = 0;
  unsigned int max = (300 * 1024);
  if (delta < (300 * 1024)) {
    data->info.header_size += (unsigned int)delta;
    data->req.allheadercount += (unsigned int)delta;
    if (!connect_only)
      data->req.headerbytecount += (unsigned int)delta;
    if (data->req.allheadercount > max)
      bad = data->req.allheadercount;
    else
      if (data->info.header_size > (max * 20)) {
        bad = data->info.header_size;
        max *= 20;
      }
  } else
    bad = data->req.allheadercount + delta;
  if (bad) {
    Curl_failf(data, "Too large response headers: %zu > %u", bad, max);
    return CURLE_RECV_ERROR;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_on_101_upgrade(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed, _Bool * conn_changed) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  CURLcode result;
  int upgr101_requested = k->upgr101;
  if (k->httpversion_sent != 11) {
    Curl_failf(data, "server sent 101 response while not talking HTTP/1.1");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  k->upgr101 = UPGR101_RECEIVED;
  conn->bits.upgrade_in_progress = 0;
  *conn_changed = 1;
  if (upgr101_requested == UPGR101_WS) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Received 101, Switching to WebSocket");
    } while (0);
    result = Curl_ws_accept(data, buf, blen);
    if (!result)
      *pconsumed += blen;
    return result;
  }
  k->header = 0;
  return CURLE_OK;
}

c_fn static CURLcode http_on_1xx_response(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed, _Bool * conn_changed) {
  struct SingleRequest * k = &data->req;
  k->header = 1;
  k->headerline = 0;
  switch (k->httpcode) {
  case 100:
    http_exp100_got100(data);
  break;
  case 101:
    return http_on_101_upgrade(data, buf, blen, pconsumed, conn_changed);
  default:
    break;
  }
  return CURLE_OK;
}

c_fn static CURLcode http_handle_send_error(struct Curl_easy * data) {
  struct connectdata * conn = data->conn;
  struct SingleRequest * k = &data->req;
  CURLcode result = CURLE_OK;
  if (!data->req.authneg && !conn->bits.close && !Curl_creader_will_rewind(data)) {
    switch (data->state.httpreq) {
    case HTTPREQ_PUT:
    case HTTPREQ_POST:
    case HTTPREQ_POST_FORM:
    case HTTPREQ_POST_MIME:
      if (!Curl_req_done_sending(data)) {
        if ((k->httpcode == 417) && http_exp100_is_selected(data)) {
          if (!k->writebytecount && http_exp100_is_waiting(data)) {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "Got HTTP failure 417 while waiting for a 100");
            } while (0);
          } else {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "Got HTTP failure 417 while sending data");
            } while (0);
            Curl_conncontrol((conn), 2);
            result = http_perhapsrewind(data, conn);
            if (result)
              return result;
          }
          data->state.disableexpect = 1;
          Curl_req_abort_sending(data);
          do {
          } while (0);
          data->req.newurl = Curl_cstrdup(Curl_bufref_ptr(&data->state.url));
          if (!data->req.newurl)
            return CURLE_OUT_OF_MEMORY;
        } else
          if (data->set.http_keep_sending_on_error) {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "HTTP error before end of send, keep sending");
            } while (0);
            http_exp100_send_anyway(data);
          } else {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "HTTP error before end of send, stop sending");
            } while (0);
            Curl_conncontrol((conn), 2);
            result = Curl_req_abort_sending(data);
            if (result)
              return result;
          }
      }
    break;
    default:
      break;
    }
  }
  if (Curl_creader_will_rewind(data) && !Curl_req_done_sending(data)) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Keep sending data to get tossed away");
    } while (0);
    ((data)->req.io_flags |= (1 << 1));
  }
  return result;
}

c_fn static CURLcode http_on_response(struct Curl_easy * data, const char * last_hd, size_t last_hd_len, const char * buf, size_t blen, size_t * pconsumed) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  struct SingleRequest * k = &data->req;
  _Bool conn_changed = 0;
  (void)buf;
  *pconsumed = 0;
  if (k->upgr101 == UPGR101_RECEIVED) {
    if (data->req.httpversion != 20)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Lying server, not serving HTTP/2");
      } while (0);
  }
  if (k->httpcode < 200 && last_hd) {
    result = http_write_header(data, last_hd, last_hd_len);
    last_hd = ((void *)0);
    if (result)
      goto out;
  }
  if (k->httpcode < 100) {
    Curl_failf(data, "Unsupported response code in HTTP response");
    result = CURLE_UNSUPPORTED_PROTOCOL;
    goto out;
  } else
    if (k->httpcode < 200) {
      result = http_on_1xx_response(data, buf, blen, pconsumed, &conn_changed);
      goto out;
    }
  k->header = 0;
  if (conn->bits.upgrade_in_progress) {
    conn->bits.upgrade_in_progress = 0;
    conn_changed = 1;
  }
  if ((k->size == -1) && !k->chunk && !conn->bits.close && (k->httpversion == 11) && !(conn->scheme->protocol & (1L << 18)) && data->state.httpreq != HTTPREQ_HEAD) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "no chunk, no close, no size. Assume close to signal end");
    } while (0);
    Curl_conncontrol((conn), 2);
  }
  ;
  if (data->req.upgr101 == UPGR101_WS) {
    Curl_failf(data, "Refused WebSocket upgrade: %d", k->httpcode);
    result = CURLE_HTTP_RETURNED_ERROR;
    goto out;
  }
  if (http_should_fail(data, data->req.httpcode)) {
    Curl_failf(data, "The requested URL returned error: %d", k->httpcode);
    result = CURLE_HTTP_RETURNED_ERROR;
    goto out;
  }
  result = Curl_http_auth_act(data);
  if (result)
    goto out;
  if (k->httpcode >= 300) {
    result = http_handle_send_error(data);
    if (result)
      goto out;
  }
  result = http_firstwrite(data);
  if (result)
    goto out;
  result = http_size(data);
  if (result)
    goto out;
  if ((conn->scheme->protocol & (1L << 18)) && data->req.no_body && !data->set.opt_no_body && (k->size > 0))
    data->req.no_body = 0;
  if (data->req.no_body)
    k->download_done = 1;
  if ((k->maxdownload == 0) && (k->httpversion_sent < 20))
    k->download_done = 1;
  out:
  if (last_hd)
    result = Curl_1st_fatal(result, http_write_header(data, last_hd, last_hd_len));
  if (conn_changed)
    Curl_multi_connchanged(data->multi);
  return result;
}

c_fn static CURLcode http_rw_hd(struct Curl_easy * data, const char * hd, size_t hdlen, const char * buf_remain, size_t blen, size_t * pconsumed) {
  CURLcode result = CURLE_OK;
  struct SingleRequest * k = &data->req;
  int writetype;
  do {
  } while (0);
  *pconsumed = 0;
  if ((10 == *hd) || (13 == *hd)) {
    struct dynbuf last_header;
    size_t consumed;
    if ((hdlen != 1 || hd[0] != '\x0a') && (hdlen != 2 || hd[0] != '\x0d' || hd[1] != '\x0a')) {
      Curl_failf(data, "Invalid header termination");
      return CURLE_WEIRD_SERVER_REPLY;
    }
    curlx_dyn_init(&last_header, hdlen + 1);
    result = curlx_dyn_addn(&last_header, hd, hdlen);
    if (result)
      return result;
    curlx_dyn_reset(&data->state.headerb);
    result = http_on_response(data, curlx_dyn_ptr(&last_header), curlx_dyn_len(&last_header), buf_remain, blen, &consumed);
    *pconsumed += consumed;
    curlx_dyn_free(&last_header);
    return result;
  }
  writetype = (1 << 2);
  if (!k->headerline++) {
    _Bool fine_statusline = 0;
    k->httpversion = 0;
    if (data->conn->scheme->protocol & ((1L << 0) | (1L << 1) | (1L << 30) | ((curl_prot_t)1 << 31))) {
      const char * p = hd;
      curlx_str_passblanks(&p);
      if (!strncmp(p, "HTTP/", 5)) {
        p += 5;
        switch (*p) {
        case '1':
          p++;
        if ((p[0] == '.') && (p[1] == '0' || p[1] == '1')) {
          if ((((p[2]) == ' ') || ((p[2]) == '\x09'))) {
            k->httpversion = (unsigned char)(10 + (p[1] - '0'));
            p += 3;
            if ((((p[0]) >= '0') && ((p[0]) <= '9')) && (((p[1]) >= '0') && ((p[1]) <= '9')) && (((p[2]) >= '0') && ((p[2]) <= '9'))) {
              k->httpcode = ((p[0] - '0') * 100) + ((p[1] - '0') * 10) + (p[2] - '0');
              fine_statusline = 1;
            }
          }
        }
        if (!fine_statusline) {
          Curl_failf(data, "Unsupported HTTP/1 subversion in response");
          return CURLE_UNSUPPORTED_PROTOCOL;
        }
        break;
        case '2':
        case '3':
          if (!(((p[1]) == ' ') || ((p[1]) == '\x09')))
            break;
        k->httpversion = (unsigned char)((*p - '0') * 10);
        p += 2;
        if ((((p[0]) >= '0') && ((p[0]) <= '9')) && (((p[1]) >= '0') && ((p[1]) <= '9')) && (((p[2]) >= '0') && ((p[2]) <= '9'))) {
          k->httpcode = ((p[0] - '0') * 100) + ((p[1] - '0') * 10) + (p[2] - '0');
          p += 3;
          if (!(((*p) == ' ') || ((*p) == '\x09')))
            break;
          fine_statusline = 1;
        }
        break;
        default:
          Curl_failf(data, "Unsupported HTTP version in response");
        return CURLE_UNSUPPORTED_PROTOCOL;
        }
      }
      if (!fine_statusline) {
        statusline check = checkhttpprefix(data, hd, hdlen);
        if (check == STATUS_DONE) {
          fine_statusline = 1;
          k->httpcode = 200;
          k->httpversion = 10;
        }
      }
    } else
      if (data->conn->scheme->protocol & (1L << 18)) {
        const char * p = hd;
        struct Curl_str ver;
        curl_off_t status;
        if (!curlx_str_until(&p, &ver, 32, ' ') && !curlx_str_single(&p, ' ') && !curlx_str_number(&p, &status, 999)) {
          curlx_str_trimblanks(&ver);
          if (curlx_str_cmp(&ver, "RTSP/1.0")) {
            k->httpcode = (int)status;
            fine_statusline = 1;
            k->httpversion = 11;
          }
        }
        if (!fine_statusline)
          return CURLE_WEIRD_SERVER_REPLY;
      }
    if (fine_statusline) {
      result = http_statusline(data, data->conn);
      if (result)
        return result;
      writetype |= (1 << 3);
    } else {
      k->header = 0;
      return CURLE_WEIRD_SERVER_REPLY;
    }
  }
  result = Curl_verify_header(data, hd, hdlen);
  if (result)
    return result;
  result = http_header(data, hd, hdlen);
  if (result)
    return result;
  Curl_debug(data, CURLINFO_HEADER_IN, hd, hdlen);
  if (k->httpcode / 100 == 1)
    writetype |= (1 << 5);
  result = Curl_client_write(data, writetype, hd, hdlen);
  if (result)
    return result;
  result = Curl_bump_headersize(data, hdlen, 0);
  if (result)
    return result;
  return CURLE_OK;
}

c_fn void Curl_http_to_fold(struct dynbuf * bf) {
  size_t len = curlx_dyn_len(bf);
  const char * hd = curlx_dyn_ptr(bf);
  if (len && (hd[len - 1] == '\x0a'))
    len.-;
  if (len && (hd[len - 1] == '\x0d'))
    len.-;
  while (len && (((hd[len - 1]) == ' ') || ((hd[len - 1]) == '\x09')))
    len.-;
  curlx_dyn_setlen(bf, len);
}

c_fn static void unfold_header(struct Curl_easy * data) {
  Curl_http_to_fold(&data->state.headerb);
  data->state.leading_unfold = 1;
}

c_fn static CURLcode http_parse_headers(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  struct SingleRequest * k = &data->req;
  const char * end_ptr;
  _Bool leftover_body = 0;
  if (data->state.maybe_folded && blen) {
    if ((((buf[0]) == ' ') || ((buf[0]) == '\x09'))) {
      unfold_header(data);
    } else {
      size_t ignore_this;
      result = http_rw_hd(data, curlx_dyn_ptr(&data->state.headerb), curlx_dyn_len(&data->state.headerb), ((void *)0), 0, &ignore_this);
      curlx_dyn_reset(&data->state.headerb);
      if (result)
        return result;
    }
    data->state.maybe_folded = 0;
  }
  *pconsumed = 0;
  while (blen && k->header) {
    size_t consumed;
    size_t hlen;
    const char * hd;
    size_t unfold_len = 0;
    if (data->state.leading_unfold) {
      while (blen && (((buf[0]) == ' ') || ((buf[0]) == '\x09'))) {
        buf++;
        blen.-;
        unfold_len++;
      }
      if (blen) {
        result = curlx_dyn_addn(&data->state.headerb, " ", 1);
        if (result)
          return result;
        data->state.leading_unfold = 0;
      }
    }
    end_ptr = (const void *)(memchr(buf, '\x0a', blen));
    if (!end_ptr) {
      result = curlx_dyn_addn(&data->state.headerb, buf, blen);
      if (result)
        return result;
      *pconsumed += blen + unfold_len;
      if (!k->headerline) {
        statusline st = checkprotoprefix(data, conn, curlx_dyn_ptr(&data->state.headerb), curlx_dyn_len(&data->state.headerb));
        if (st == STATUS_BAD) {
          k->header = 0;
          Curl_conncontrol((conn), 2);
          if ((k->httpversion >= 10) || conn->bits.reuse) {
            Curl_failf(data, "Invalid status line");
            return CURLE_WEIRD_SERVER_REPLY;
          }
          if (!data->state.http_neg.accept_09) {
            Curl_failf(data, "Received HTTP/0.9 when not allowed");
            return CURLE_UNSUPPORTED_PROTOCOL;
          }
          leftover_body = 1;
          goto out;
        }
      }
      goto out;
    }
    consumed = (end_ptr - buf) + 1;
    result = curlx_dyn_addn(&data->state.headerb, buf, consumed);
    if (result)
      return result;
    blen -= consumed;
    buf += consumed;
    *pconsumed += consumed + unfold_len;
    hlen = curlx_dyn_len(&data->state.headerb);
    hd = curlx_dyn_ptr(&data->state.headerb);
    if (!k->headerline) {
      statusline st = checkprotoprefix(data, conn, hd, hlen);
      if (st == STATUS_BAD) {
        Curl_conncontrol((conn), 2);
        if ((k->httpversion >= 10) || conn->bits.reuse) {
          Curl_failf(data, "Invalid status line");
          return CURLE_WEIRD_SERVER_REPLY;
        }
        if (!data->state.http_neg.accept_09) {
          Curl_failf(data, "Received HTTP/0.9 when not allowed");
          return CURLE_UNSUPPORTED_PROTOCOL;
        }
        k->header = 0;
        leftover_body = 1;
        goto out;
      }
    } else {
      if (hlen && !(((hd[0]) == '\x0a') || (hd[0]) == '\x0d')) {
        if (blen && (((buf[0]) == ' ') || ((buf[0]) == '\x09'))) {
          unfold_header(data);
          continue;
        } else
          if (!blen) {
            data->state.maybe_folded = 1;
            break;
          }
      }
    }
    result = http_rw_hd(data, hd, hlen, buf, blen, &consumed);
    curlx_dyn_reset(&data->state.headerb);
    if (consumed) {
      blen -= consumed;
      buf += consumed;
      *pconsumed += consumed;
    }
    if (result)
      return result;
  }
  out:
  if (!k->header && !leftover_body) {
    curlx_dyn_free(&data->state.headerb);
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_http_write_resp_hd(struct Curl_easy * data, const char * hd, size_t hdlen, _Bool is_eos) {
  CURLcode result;
  size_t consumed;
  char tmp = 0;
  do {
  } while (0);
  result = http_rw_hd(data, hd, hdlen, &tmp, 0, &consumed);
  if (!result && is_eos) {
    result = Curl_client_write(data, ((1 << 0) | (1 << 7)), &tmp, 0);
  }
  return result;
}

c_fn CURLcode Curl_http_write_resp_hds(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed) {
  if (!data->req.header) {
    *pconsumed = 0;
    return CURLE_OK;
  } else {
    CURLcode result;
    result = http_parse_headers(data, buf, blen, pconsumed);
    if (!result && !data->req.header) {
      if (!data->req.no_body && curlx_dyn_len(&data->state.headerb)) {
        result = Curl_client_write(data, (1 << 0), curlx_dyn_ptr(&data->state.headerb), curlx_dyn_len(&data->state.headerb));
      }
      curlx_dyn_free(&data->state.headerb);
    }
    return result;
  }
}

c_fn CURLcode Curl_http_write_resp(struct Curl_easy * data, const char * buf, size_t blen, _Bool is_eos) {
  CURLcode result;
  size_t consumed;
  int flags;
  result = Curl_http_write_resp_hds(data, buf, blen, &consumed);
  if (result || data->req.done)
    goto out;
  do {
  } while (0);
  blen -= consumed;
  buf += consumed;
  do {
  } while (0);
  if (!data->req.header && (blen || is_eos)) {
    flags = (1 << 0);
    if (is_eos)
      flags |= (1 << 7);
    result = Curl_client_write(data, flags, buf, blen);
  }
  out:
  return result;
}

c_fn CURLcode Curl_http_decode_status(int32_t * pstatus, const char * s, size_t len) {
  CURLcode result = CURLE_BAD_FUNCTION_ARGUMENT;
  int32_t status = 0;
  int i;
  if (len != 3)
    goto out;
  for (i = 0; i < 3; ++i) {
    char c = s[i];
    if (c < '0' || c > '9')
      goto out;
    status *= 10;
    status += c - '0';
  }
  result = CURLE_OK;
  out:
  *pstatus = result ? -1 : status;
  return result;
}

c_fn CURLcode Curl_http_req_make(struct httpreq * * preq, const char * method, size_t m_len, const char * scheme, size_t s_len, const char * authority, size_t a_len, const char * path, size_t p_len) {
  struct httpreq * req;
  CURLcode result = CURLE_OUT_OF_MEMORY;
  do {
  } while (0);
  req = Curl_ccalloc(1, (sizeof((*req))) + m_len);
  if (!req)
    goto out;
  memcpy(req->method, method, m_len);
  if (scheme) {
    req->scheme = curlx_memdup0(scheme, s_len);
    if (!req->scheme)
      goto out;
  }
  if (authority) {
    req->authority = curlx_memdup0(authority, a_len);
    if (!req->authority)
      goto out;
  }
  if (path) {
    req->path = curlx_memdup0(path, p_len);
    if (!req->path)
      goto out;
  }
  Curl_dynhds_init(&req->headers, 0, (1024 * 1024));
  Curl_dynhds_init(&req->trailers, 0, (1024 * 1024));
  result = CURLE_OK;
  out:
  if (result && req)
    Curl_http_req_free(req);
  *preq = result ? ((void *)0) : req;
  return result;
}

c_fn static CURLcode req_assign_url_authority(struct httpreq * req, CURLU * url) {
  char * host;
  char * port;
  struct dynbuf buf;
  CURLUcode uc;
  CURLcode result = CURLE_URL_MALFORMAT;
  host = port = ((void *)0);
  curlx_dyn_init(&buf, (1024 * 1024));
  uc = curl_url_get(url, CURLUPART_HOST, &host, 0);
  if (uc && uc != CURLUE_NO_HOST)
    goto out;
  if (!host) {
    req->authority = ((void *)0);
    result = CURLE_OK;
    goto out;
  }
  uc = curl_url_get(url, CURLUPART_PORT, &port, (1 << 1));
  if (uc && uc != CURLUE_NO_PORT)
    goto out;
  result = curlx_dyn_add(&buf, host);
  if (result)
    goto out;
  if (port) {
    result = curlx_dyn_addf(&buf, ":%s", port);
    if (result)
      goto out;
  }
  req->authority = curlx_dyn_ptr(&buf);
  out:
  Curl_cfree(host);
  Curl_cfree(port);
  if (result)
    curlx_dyn_free(&buf);
  return result;
}

c_fn static CURLcode req_assign_url_path(struct httpreq * req, CURLU * url) {
  char * path;
  char * query;
  struct dynbuf buf;
  CURLUcode uc;
  CURLcode result = CURLE_URL_MALFORMAT;
  path = query = ((void *)0);
  curlx_dyn_init(&buf, (1024 * 1024));
  uc = curl_url_get(url, CURLUPART_PATH, &path, 0);
  if (uc)
    goto out;
  uc = curl_url_get(url, CURLUPART_QUERY, &query, 0);
  if (uc && uc != CURLUE_NO_QUERY)
    goto out;
  if (!query) {
    req->path = path;
    path = ((void *)0);
  } else {
    result = curlx_dyn_add(&buf, path);
    if (!result)
      result = curlx_dyn_addf(&buf, "?%s", query);
    if (result)
      goto out;
    req->path = curlx_dyn_ptr(&buf);
  }
  result = CURLE_OK;
  out:
  Curl_cfree(path);
  Curl_cfree(query);
  if (result)
    curlx_dyn_free(&buf);
  return result;
}

c_fn CURLcode Curl_http_req_make2(struct httpreq * * preq, const char * method, size_t m_len, CURLU * url, const char * scheme_default) {
  struct httpreq * req;
  CURLcode result = CURLE_OUT_OF_MEMORY;
  CURLUcode uc;
  do {
  } while (0);
  req = Curl_ccalloc(1, (sizeof((*req))) + m_len);
  if (!req)
    goto out;
  memcpy(req->method, method, m_len);
  uc = curl_url_get(url, CURLUPART_SCHEME, &req->scheme, 0);
  if (uc && uc != CURLUE_NO_SCHEME)
    goto out;
  if (!req->scheme && scheme_default) {
    req->scheme = Curl_cstrdup(scheme_default);
    if (!req->scheme)
      goto out;
  }
  result = req_assign_url_authority(req, url);
  if (result)
    goto out;
  result = req_assign_url_path(req, url);
  if (result)
    goto out;
  Curl_dynhds_init(&req->headers, 0, (1024 * 1024));
  Curl_dynhds_init(&req->trailers, 0, (1024 * 1024));
  result = CURLE_OK;
  out:
  if (result && req)
    Curl_http_req_free(req);
  *preq = result ? ((void *)0) : req;
  return result;
}

c_fn void Curl_http_req_free(struct httpreq * req) {
  if (req) {
    Curl_cfree(req->scheme);
    Curl_cfree(req->authority);
    Curl_cfree(req->path);
    Curl_dynhds_cleanup(&req->headers);
    Curl_dynhds_cleanup(&req->trailers);
    Curl_cfree(req);
  }
}

c_struct name_const {
  const char * name;
  size_t namelen;
};

c_global static const struct name_const H2_NON_FIELD[6] = { { "Host", ((sizeof(("Host"))) - 1) }, { "Upgrade", ((sizeof(("Upgrade"))) - 1) }, { "Connection", ((sizeof(("Connection"))) - 1) }, { "Keep-Alive", ((sizeof(("Keep-Alive"))) - 1) }, { "Proxy-Connection", ((sizeof(("Proxy-Connection"))) - 1) }, { "Transfer-Encoding", ((sizeof(("Transfer-Encoding"))) - 1) } };

c_fn static _Bool h2_permissible_field(struct dynhds_entry * e) {
  size_t i;
  for (i = 0; i < ((sizeof((H2_NON_FIELD))) / (sizeof(((H2_NON_FIELD)[0])))); ++i) {
    if (e->namelen == H2_NON_FIELD[i].namelen && curl_strnequal(H2_NON_FIELD[i].name, e->name, e->namelen))
      return 0;
  }
  return 1;
}

c_fn static _Bool http_TE_has_token(const char * fvalue, const char * token) {
  while (*fvalue) {
    struct Curl_str name;
    while ((((*fvalue) == ' ') || ((*fvalue) == '\x09')) || *fvalue == ',')
      fvalue++;
    if (curlx_str_cspn(&fvalue, &name, " \x09\x0d;,"))
      return 0;
    if (curlx_str_casecompare(&name, token))
      return 1;
    while (*fvalue && *fvalue != ',') {
      if (*fvalue == '"') {
        struct Curl_str qw;
        if (curlx_str_quotedword(&fvalue, &qw, (100 * 1024)))
          return 0;
      } else
        fvalue++;
    }
  }
  return 0;
}

c_fn CURLcode Curl_http_req_to_h2(struct dynhds * h2_headers, struct httpreq * req, struct Curl_easy * data) {
  const char * scheme = ((void *)0);
  const char * authority = ((void *)0);
  struct dynhds_entry * e;
  uint32_t i;
  uint32_t nheaders;
  CURLcode result;
  do {
  } while (0);
  do {
  } while (0);
  if (req->scheme) {
    scheme = req->scheme;
  } else
    if (strcmp("CONNECT", req->method)) {
      scheme = Curl_checkheaders(data, ":scheme", ((sizeof((":scheme"))) - 1));
      if (scheme) {
        scheme += (sizeof((":scheme")));
        curlx_str_passblanks(&scheme);
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "set pseudo header %s to %s", ":scheme", scheme);
        } while (0);
      } else {
        scheme = data->state.origin->scheme->name;
      }
    }
  if (req->authority) {
    authority = req->authority;
  } else {
    e = Curl_dynhds_get(&req->headers, "Host", ((sizeof(("Host"))) - 1));
    if (e)
      authority = e->value;
  }
  Curl_dynhds_reset(h2_headers);
  Curl_dynhds_set_opts(h2_headers, (1U << 0));
  result = Curl_dynhds_add(h2_headers, ":method", ((sizeof((":method"))) - 1), req->method, strlen(req->method));
  if (!result && scheme) {
    result = Curl_dynhds_add(h2_headers, ":scheme", ((sizeof((":scheme"))) - 1), scheme, strlen(scheme));
  }
  if (!result && authority) {
    result = Curl_dynhds_add(h2_headers, ":authority", ((sizeof((":authority"))) - 1), authority, strlen(authority));
  }
  if (!result && req->path) {
    result = Curl_dynhds_add(h2_headers, ":path", ((sizeof((":path"))) - 1), req->path, strlen(req->path));
  }
  nheaders = Curl_dynhds_count(&req->headers);
  for (i = 0; !result && (i < nheaders); ++i) {
    e = Curl_dynhds_getn(&req->headers, i);
    if (!e)
      break;
    if (e->namelen == 2 && curl_strequal("TE", e->name)) {
      if (http_TE_has_token(e->value, "trailers"))
        result = Curl_dynhds_add(h2_headers, e->name, e->namelen, "trailers", ((sizeof(("trailers"))) - 1));
    } else
      if (h2_permissible_field(e)) {
        result = Curl_dynhds_add(h2_headers, e->name, e->namelen, e->value, e->valuelen);
      }
  }
  return result;
}

c_fn CURLcode Curl_http_resp_make(struct http_resp * * presp, int status, const char * description) {
  struct http_resp * resp;
  CURLcode result = CURLE_OUT_OF_MEMORY;
  resp = Curl_ccalloc(1, (sizeof((*resp))));
  if (!resp)
    goto out;
  resp->status = status;
  if (description) {
    resp->description = Curl_cstrdup(description);
    if (!resp->description)
      goto out;
  }
  Curl_dynhds_init(&resp->headers, 0, (1024 * 1024));
  Curl_dynhds_init(&resp->trailers, 0, (1024 * 1024));
  result = CURLE_OK;
  out:
  if (result && resp)
    Curl_http_resp_free(resp);
  *presp = result ? ((void *)0) : resp;
  return result;
}

c_fn void Curl_http_resp_free(struct http_resp * resp) {
  if (resp) {
    Curl_cfree(resp->description);
    Curl_dynhds_cleanup(&resp->headers);
    Curl_dynhds_cleanup(&resp->trailers);
    if (resp->prev)
      Curl_http_resp_free(resp->prev);
    Curl_cfree(resp);
  }
}

c_fn CURLcode Curl_http_setup_conn(struct Curl_easy * data, struct connectdata * conn) {
  if (data->state.http_neg.wanted == (1 << 2)) {
    CURLcode result = Curl_conn_may_http3(data, conn);
    if (result)
      return result;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_http_setup_filters(struct Curl_easy * data, struct Curl_cfilter * cf) {
  const char * alpn = Curl_conn_cf_get_alpn_negotiated(cf, data);
  CURLcode result;
  if (alpn && !strcmp("h3", alpn)) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "using HTTP/3 (via ALPN)");
    } while (0);
  } else
    if (alpn && !strcmp("h2", alpn)) {
      if (Curl_conn_cf_http_version(data, cf) != 20) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "adding HTTP/2 filter");
        } while (0);
        result = CURLE_UNSUPPORTED_PROTOCOL;
        if (result)
          return result;
      }
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "using HTTP/2 (via ALPN)");
      } while (0);
    } else {
      if (0) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "adding HTTP/2 filter");
        } while (0);
        result = CURLE_UNSUPPORTED_PROTOCOL;
        if (result)
          return result;
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "using HTTP/2 (over clean TCP)");
        } while (0);
      } else
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "using HTTP/1.x");
        } while (0);
    }
  return CURLE_OK;
}

c_global const struct Curl_protocol Curl_protocol_http = {
  Curl_http_setup_conn, Curl_http_setup_filters, Curl_http, Curl_http_done, 0, 0, 0, 0,
  0, Curl_http_doing_pollset, 0, Curl_http_perform_pollset, 0, Curl_http_write_resp, Curl_http_write_resp_hd, 0,
  0, Curl_http_follow
};

c_tu_end sourceTU

end Curl.Lib.Http
