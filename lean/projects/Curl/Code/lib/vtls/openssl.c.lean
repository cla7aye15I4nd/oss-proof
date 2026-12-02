import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.LibVtls.Openssl

open C99

c_tu_begin sourceTU "lib/vtls/openssl.c"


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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_typedef unsigned long uintptr_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned int curl_bit;

c_proto int curlx_uztosi(size_t uznum);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef char * (*curl_strdup_callback)(const char *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_malloc_callback Curl_cmalloc;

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

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

c_struct curl_ssl_backend {
  curl_sslbackend id;
  const char * name;
};

c_typedef struct curl_ssl_backend curl_ssl_backend;

c_pp "struct curl_slist * curl_slist_append(struct curl_slist *, const char *) __attribute__((visibility(\"default\")));"
c_proto struct curl_slist * curl_slist_append(struct curl_slist * list, const char * data);

c_pp "void curl_slist_free_all(struct curl_slist *) __attribute__((visibility(\"default\")));"
c_proto void curl_slist_free_all(struct curl_slist * list);

c_struct curl_certinfo {
  int num_of_certs;
  struct curl_slist * * certinfo;
};

c_struct curl_tlssessioninfo {
  curl_sslbackend backend;
  void * internals;
};

c_typedef enum { CURLINFO_NONE, CURLINFO_EFFECTIVE_URL = 1048576 + 1, CURLINFO_RESPONSE_CODE = 2097152 + 2, CURLINFO_TOTAL_TIME = 3145728 + 3, CURLINFO_NAMELOOKUP_TIME = 3145728 + 4, CURLINFO_CONNECT_TIME = 3145728 + 5, CURLINFO_PRETRANSFER_TIME = 3145728 + 6, CURLINFO_SIZE_UPLOAD = 3145728 + 7, CURLINFO_SIZE_UPLOAD_T = 6291456 + 7, CURLINFO_SIZE_DOWNLOAD = 3145728 + 8, CURLINFO_SIZE_DOWNLOAD_T = 6291456 + 8, CURLINFO_SPEED_DOWNLOAD = 3145728 + 9, CURLINFO_SPEED_DOWNLOAD_T = 6291456 + 9, CURLINFO_SPEED_UPLOAD = 3145728 + 10, CURLINFO_SPEED_UPLOAD_T = 6291456 + 10, CURLINFO_HEADER_SIZE = 2097152 + 11, CURLINFO_REQUEST_SIZE = 2097152 + 12, CURLINFO_SSL_VERIFYRESULT = 2097152 + 13, CURLINFO_FILETIME = 2097152 + 14, CURLINFO_FILETIME_T = 6291456 + 14, CURLINFO_CONTENT_LENGTH_DOWNLOAD = 3145728 + 15, CURLINFO_CONTENT_LENGTH_DOWNLOAD_T = 6291456 + 15, CURLINFO_CONTENT_LENGTH_UPLOAD = 3145728 + 16, CURLINFO_CONTENT_LENGTH_UPLOAD_T = 6291456 + 16, CURLINFO_STARTTRANSFER_TIME = 3145728 + 17, CURLINFO_CONTENT_TYPE = 1048576 + 18, CURLINFO_REDIRECT_TIME = 3145728 + 19, CURLINFO_REDIRECT_COUNT = 2097152 + 20, CURLINFO_PRIVATE = 1048576 + 21, CURLINFO_HTTP_CONNECTCODE = 2097152 + 22, CURLINFO_HTTPAUTH_AVAIL = 2097152 + 23, CURLINFO_PROXYAUTH_AVAIL = 2097152 + 24, CURLINFO_OS_ERRNO = 2097152 + 25, CURLINFO_NUM_CONNECTS = 2097152 + 26, CURLINFO_SSL_ENGINES = 4194304 + 27, CURLINFO_COOKIELIST = 4194304 + 28, CURLINFO_LASTSOCKET = 2097152 + 29, CURLINFO_FTP_ENTRY_PATH = 1048576 + 30, CURLINFO_REDIRECT_URL = 1048576 + 31, CURLINFO_PRIMARY_IP = 1048576 + 32, CURLINFO_APPCONNECT_TIME = 3145728 + 33, CURLINFO_CERTINFO = 4194304 + 34, CURLINFO_CONDITION_UNMET = 2097152 + 35, CURLINFO_RTSP_SESSION_ID = 1048576 + 36, CURLINFO_RTSP_CLIENT_CSEQ = 2097152 + 37, CURLINFO_RTSP_SERVER_CSEQ = 2097152 + 38, CURLINFO_RTSP_CSEQ_RECV = 2097152 + 39, CURLINFO_PRIMARY_PORT = 2097152 + 40, CURLINFO_LOCAL_IP = 1048576 + 41, CURLINFO_LOCAL_PORT = 2097152 + 42, CURLINFO_TLS_SESSION = 4194304 + 43, CURLINFO_ACTIVESOCKET = 5242880 + 44, CURLINFO_TLS_SSL_PTR = 4194304 + 45, CURLINFO_HTTP_VERSION = 2097152 + 46, CURLINFO_PROXY_SSL_VERIFYRESULT = 2097152 + 47, CURLINFO_PROTOCOL = 2097152 + 48, CURLINFO_SCHEME = 1048576 + 49, CURLINFO_TOTAL_TIME_T = 6291456 + 50, CURLINFO_NAMELOOKUP_TIME_T = 6291456 + 51, CURLINFO_CONNECT_TIME_T = 6291456 + 52, CURLINFO_PRETRANSFER_TIME_T = 6291456 + 53, CURLINFO_STARTTRANSFER_TIME_T = 6291456 + 54, CURLINFO_REDIRECT_TIME_T = 6291456 + 55, CURLINFO_APPCONNECT_TIME_T = 6291456 + 56, CURLINFO_RETRY_AFTER = 6291456 + 57, CURLINFO_EFFECTIVE_METHOD = 1048576 + 58, CURLINFO_PROXY_ERROR = 2097152 + 59, CURLINFO_REFERER = 1048576 + 60, CURLINFO_CAINFO = 1048576 + 61, CURLINFO_CAPATH = 1048576 + 62, CURLINFO_XFER_ID = 6291456 + 63, CURLINFO_CONN_ID = 6291456 + 64, CURLINFO_QUEUE_TIME_T = 6291456 + 65, CURLINFO_USED_PROXY = 2097152 + 66, CURLINFO_POSTTRANSFER_TIME_T = 6291456 + 67, CURLINFO_EARLYDATA_SENT_T = 6291456 + 68, CURLINFO_HTTPAUTH_USED = 2097152 + 69, CURLINFO_PROXYAUTH_USED = 2097152 + 70, CURLINFO_SIZE_DELIVERED = 6291456 + 71, CURLINFO_LASTONE = 71 } CURLINFO;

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

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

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

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto timediff_t curlx_ptimediff_ms(const struct curltime * newer, const struct curltime * older);

c_typedef enum { CURL_CBAPI_FN_easy_chunk_bgn = 128, CURL_CBAPI_FN_easy_chunk_end, CURL_CBAPI_FN_easy_closesocket, CURL_CBAPI_FN_easy_cr_in_read, CURL_CBAPI_FN_easy_cr_in_resume_from, CURL_CBAPI_FN_easy_cw_out_cb, CURL_CBAPI_FN_easy_fdebug, CURL_CBAPI_FN_easy_fnmatch_data, CURL_CBAPI_FN_easy_fopensocket, CURL_CBAPI_FN_easy_fprereq, CURL_CBAPI_FN_easy_fprogress, CURL_CBAPI_FN_easy_fread_func, CURL_CBAPI_FN_easy_fsockopt, CURL_CBAPI_FN_easy_fsslctx, CURL_CBAPI_FN_easy_fwrite_rtp, CURL_CBAPI_FN_easy_fxferinfo, CURL_CBAPI_FN_easy_ioctl_func, CURL_CBAPI_FN_easy_resolver_start, CURL_CBAPI_FN_easy_seek_func, CURL_CBAPI_FN_easy_ssh_hostkeyfunc, CURL_CBAPI_FN_easy_ssh_keyfunc, CURL_CBAPI_FN_easy_trailer_callback, CURL_CBAPI_FN_multi_ntfy_cb, CURL_CBAPI_FN_multi_push_cb, CURL_CBAPI_FN_multi_socket_cb, CURL_CBAPI_FN_multi_timer_cb, CURL_CBAPI_FN_LAST } Curl_cbapi_fn;

c_struct Curl_eapi_stack {
  uint16_t count;
  uint16_t calls[7];
};

c_struct Curl_mapi_stack {
  uint8_t count;
  uint8_t calls[15];
};

c_fwd struct Curl_multi;

c_struct Curl_mapi_guard {
  struct Curl_multi * multi;
  uint8_t depth;
};

c_fwd struct Curl_easy;

c_proto void Curl_cbapi_enter(struct Curl_mapi_guard * guard, struct Curl_easy * data, struct Curl_multi * multi, Curl_cbapi_fn fn);

c_proto void Curl_cbapi_leave(struct Curl_mapi_guard * guard);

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

c_proto CURLcode Curl_conn_cf_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_conn_cf_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_struct cf_call_data {
  struct Curl_easy * data;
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

c_proto void curlx_dyn_reset(struct dynbuf * s);

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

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

c_proto void * Curl_hash_add2(struct Curl_hash * h, const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor);

c_proto void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len);

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_proto int curlx_str_until(const char * * linep, struct Curl_str * out, const size_t max, char delim);

c_proto int curlx_str_single(const char * * linep, char byte);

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

c_proto _Bool Curl_bufq_peek(struct bufq * q, const uint8_t * * pbuf, size_t * plen);

c_proto void Curl_bufq_skip(struct bufq * q, size_t amount);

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

c_proto void Curl_debug(struct Curl_easy * data, curl_infotype type, const char * ptr, size_t size);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, void (*func)(void *));

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ssl_ctx_st;

c_typedef struct ssl_ctx_st SSL_CTX;

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto const char * OpenSSL_version(int type);

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_new(void);

c_proto int OSSL_LIB_CTX_load_config(OSSL_LIB_CTX * ctx, const char * config_file);

c_proto void OSSL_LIB_CTX_free(OSSL_LIB_CTX * arg0);

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto void BIO_set_shutdown(BIO * a, int shut);

c_proto int BIO_get_shutdown(BIO * a);

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto BIO_METHOD * BIO_meth_new(int type, const char * name);

c_proto void BIO_meth_free(BIO_METHOD * biom);

c_proto int BIO_meth_set_write(BIO_METHOD * biom, int (*write)(BIO *, const char *, int));

c_proto int BIO_meth_set_read(BIO_METHOD * biom, int (*read)(BIO *, char *, int));

c_proto int BIO_meth_set_ctrl(BIO_METHOD * biom, long (*ctrl)(BIO *, int, long, void *));

c_proto int BIO_meth_set_create(BIO_METHOD * biom, int (*create)(BIO *));

c_proto int BIO_meth_set_destroy(BIO_METHOD * biom, int (*destroy)(BIO *));

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int BN_num_bits(const BIGNUM * a);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int BN_print(BIO * bio, const BIGNUM * a);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int ASN1_STRING_length(const ASN1_STRING * x);

c_proto int ASN1_STRING_type(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto int ASN1_TIME_print(BIO * bp, const ASN1_TIME * tm);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto extern struct rsa_st * EVP_PKEY_get1_RSA(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz);

c_proto const char * EVP_PKEY_get0_type_name(const EVP_PKEY * key);

c_proto int EVP_PKEY_get_bn_param(const EVP_PKEY * pkey, const char * key_name, BIGNUM * * bn);

c_proto int EVP_PKEY_get_group_name(const EVP_PKEY * pkey, char * name, size_t name_sz, size_t * gname_len);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_flags(const RSA * r);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct private_key_st {
  int version;
  X509_ALGOR * enc_algor;
  ASN1_OCTET_STRING * enc_pkey;
  EVP_PKEY * dec_pkey;
  int key_length;
  char * key_data;
  int key_free;
  EVP_CIPHER_INFO cipher;
};

c_typedef struct private_key_st X509_PKEY;

c_struct X509_info_st {
  X509 * x509;
  X509_CRL * crl;
  X509_PKEY * x_pkey;
  EVP_CIPHER_INFO enc_cipher;
  int enc_len;
  char * enc_data;
};

c_typedef struct X509_info_st X509_INFO;

c_fwd struct stack_st_X509_INFO;

c_typedef void (*sk_X509_INFO_freefunc)(X509_INFO *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_INFO_sk_type(const struct stack_st_X509_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_INFO_sk_type(struct stack_st_X509_INFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_INFO_freefunc_type(sk_X509_INFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void X509_STORE_free(X509_STORE * xs);

c_proto int X509_STORE_up_ref(X509_STORE * xs);

c_proto int X509_STORE_set_flags(X509_STORE * xs, unsigned long flags);

c_proto X509_LOOKUP * X509_STORE_add_lookup(X509_STORE * xs, X509_LOOKUP_METHOD * m);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_file(void);

c_proto int X509_STORE_add_cert(X509_STORE * xs, X509 * x);

c_proto int X509_STORE_add_crl(X509_STORE * xs, X509_CRL * x);

c_proto int X509_load_crl_file(X509_LOOKUP * ctx, const char * file, int type);

c_proto int X509_STORE_load_file(X509_STORE * xs, const char * file);

c_proto int X509_STORE_load_path(X509_STORE * xs, const char * path);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto int X509_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto X509 * d2i_X509_bio(BIO * bp, X509 * * x509);

c_proto EVP_PKEY * d2i_PrivateKey_bio(BIO * bp, EVP_PKEY * * a);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto int X509_get_signature_info(X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags);

c_proto void X509_get0_signature(const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg, const X509 * x);

c_proto void X509_INFO_free(X509_INFO * a);

c_proto long X509_get_version(const X509 * x);

c_proto ASN1_INTEGER * X509_get_serialNumber(X509 * x);

c_proto X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const ASN1_TIME * X509_get0_notBefore(const X509 * x);

c_proto const ASN1_TIME * X509_get0_notAfter(const X509 * x);

c_proto X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_proto ASN1_OBJECT * X509_EXTENSION_get_object(X509_EXTENSION * ex);

c_proto ASN1_OCTET_STRING * X509_EXTENSION_get_data(X509_EXTENSION * ne);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_proto struct stack_st_X509_INFO * PEM_X509_INFO_read_bio(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u);

c_proto extern X509 * PEM_read_bio_X509(BIO * out, X509 * * x, pem_password_cb * cb, void * u);

c_proto extern int PEM_write_bio_X509(BIO * out, const X509 * x);

c_proto extern X509 * PEM_read_bio_X509_AUX(BIO * out, X509 * * x, pem_password_cb * cb, void * u);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_fwd struct ssl_method_st;

c_typedef struct ssl_method_st SSL_METHOD;

c_fwd struct ssl_cipher_st;

c_typedef struct ssl_cipher_st SSL_CIPHER;

c_fwd struct ssl_session_st;

c_typedef struct ssl_session_st SSL_SESSION;

c_typedef int (*SSL_verify_cb)(int, X509_STORE_CTX *);

c_proto uint64_t SSL_CTX_set_options(SSL_CTX * ctx, uint64_t op);

c_proto void SSL_CTX_set_msg_callback(SSL_CTX * ctx, void (*cb)(int, int, int, const void *, size_t, SSL *, void *));

c_proto void SSL_CTX_sess_set_new_cb(SSL_CTX * ctx, int (*new_session_cb)(struct ssl_st *, SSL_SESSION *));

c_proto int SSL_set_alpn_protos(SSL * ssl, const unsigned char * protos, unsigned int protos_len);

c_proto void SSL_get0_alpn_selected(const SSL * ssl, const unsigned char * * data, unsigned int * len);

c_typedef void (*SSL_CTX_keylog_cb_func)(const SSL *, const char *);

c_proto void SSL_CTX_set_keylog_callback(SSL_CTX * ctx, SSL_CTX_keylog_cb_func cb);

c_proto int SSL_get_peer_signature_type_nid(const SSL * s, int * pnid);

c_proto const char * SSL_get0_group_name(SSL * s);

c_proto int SSL_CTX_set_cipher_list(SSL_CTX * arg0, const char * str);

c_proto SSL_CTX * SSL_CTX_new(const SSL_METHOD * meth);

c_proto SSL_CTX * SSL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const SSL_METHOD * meth);

c_proto void SSL_CTX_free(SSL_CTX * arg0);

c_proto X509_STORE * SSL_CTX_get_cert_store(const SSL_CTX * arg0);

c_proto void SSL_CTX_set_cert_store(SSL_CTX * arg0, X509_STORE * arg1);

c_proto const SSL_CIPHER * SSL_get_current_cipher(const SSL * s);

c_proto const char * SSL_CIPHER_get_name(const SSL_CIPHER * c);

c_proto void SSL_set0_rbio(SSL * s, BIO * rbio);

c_proto void SSL_set0_wbio(SSL * s, BIO * wbio);

c_proto int SSL_CTX_set_ciphersuites(SSL_CTX * ctx, const char * str);

c_proto int SSL_CTX_use_PrivateKey_file(SSL_CTX * ctx, const char * file, int type);

c_proto int SSL_CTX_use_certificate_file(SSL_CTX * ctx, const char * file, int type);

c_proto int SSL_CTX_use_certificate_chain_file(SSL_CTX * ctx, const char * file);

c_proto long SSL_SESSION_get_timeout(const SSL_SESSION * s);

c_proto uint32_t SSL_SESSION_get_max_early_data(const SSL_SESSION * s);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int i2d_SSL_SESSION(const SSL_SESSION * in, unsigned char * * pp);

c_proto int SSL_set_session(SSL * to, SSL_SESSION * session);

c_proto SSL_SESSION * d2i_SSL_SESSION(SSL_SESSION * * a, const unsigned char * * pp, long length);

c_proto X509 * SSL_get1_peer_certificate(const SSL * s);

c_proto struct stack_st_X509 * SSL_get_peer_cert_chain(const SSL * s);

c_proto void SSL_CTX_set_verify(SSL_CTX * ctx, int mode, SSL_verify_cb callback);

c_proto int SSL_CTX_use_PrivateKey(SSL_CTX * ctx, EVP_PKEY * pkey);

c_proto int SSL_CTX_use_certificate(SSL_CTX * ctx, X509 * x);

c_proto void SSL_CTX_set_default_passwd_cb(SSL_CTX * ctx, pem_password_cb * cb);

c_proto void SSL_CTX_set_default_passwd_cb_userdata(SSL_CTX * ctx, void * u);

c_proto int SSL_CTX_check_private_key(const SSL_CTX * ctx);

c_proto SSL * SSL_new(SSL_CTX * ctx);

c_proto void SSL_free(SSL * ssl);

c_proto int SSL_connect(SSL * ssl);

c_proto int SSL_read(SSL * ssl, void * buf, int num);

c_proto int SSL_write(SSL * ssl, const void * buf, int num);

c_proto int SSL_write_early_data(SSL * s, const void * buf, size_t num, size_t * written);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg);

c_proto int SSL_get_early_data_status(const SSL * s);

c_proto int SSL_get_error(const SSL * s, int ret_code);

c_proto const char * SSL_get_version(const SSL * s);

c_proto const SSL_METHOD * TLS_method(void);

c_proto const SSL_METHOD * TLS_client_method(void);

c_proto int SSL_shutdown(SSL * s);

c_proto void SSL_CTX_set_post_handshake_auth(SSL_CTX * ctx, int val);

c_proto const char * SSL_alert_desc_string_long(int value);

c_proto int SSL_CTX_add_client_CA(SSL_CTX * ctx, X509 * x);

c_proto void SSL_set_connect_state(SSL * s);

c_proto X509 * SSL_get_certificate(const SSL * ssl);

c_proto struct evp_pkey_st * SSL_get_privatekey(const SSL * ssl);

c_proto int SSL_get_shutdown(const SSL * ssl);

c_proto int SSL_version(const SSL * ssl);

c_proto long SSL_get_verify_result(const SSL * ssl);

c_proto struct stack_st_X509 * SSL_get0_verified_chain(const SSL * s);

c_proto int SSL_set_ex_data(SSL * ssl, int idx, void * data);

c_proto void * SSL_get_ex_data(const SSL * ssl, int idx);

c_proto void SSL_CTX_set_default_read_buffer_len(SSL_CTX * ctx, size_t len);

c_proto int SSL_session_reused(const SSL * s);

c_proto int OPENSSL_init_ssl(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef uint64_t ctx_option_t;

c_fwd struct alpn_spec;

c_fwd struct ssl_peer;

c_fwd struct Curl_ssl_session;

c_struct provider {
  void * engine;
  void * provider;
  void * baseprov;
  void * libctx;
  char * propq;
  curl_bit provider_loaded : 1;
};

c_struct ossl_ctx {
  SSL_CTX * ssl_ctx;
  SSL * ssl;
  BIO_METHOD * bio_method;
  struct provider p;
  CURLcode io_result;
  int blocked_ssl_write_len;
  curl_bit x509_store_setup : 1;
  curl_bit store_is_empty : 1;
  curl_bit reused_session : 1;
};

c_proto size_t Curl_ossl_version(char * buffer, size_t size);

c_typedef_fn CURLcode Curl_ossl_ctx_setup_cb(struct Curl_cfilter *, struct Curl_easy *, void *);

c_typedef_fn int Curl_ossl_new_session_cb(SSL *, SSL_SESSION *);

c_typedef_fn CURLcode Curl_ossl_init_session_reuse_cb(struct Curl_cfilter *, struct Curl_easy *, struct alpn_spec *, struct Curl_ssl_session *, _Bool *);

c_proto CURLcode Curl_ossl_ctx_init(struct ossl_ctx * octx, struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_peer * peer, const struct alpn_spec * alpns_requested, Curl_ossl_ctx_setup_cb * cb_setup, void * cb_user_data, Curl_ossl_new_session_cb * cb_new_session, void * ssl_user_data, Curl_ossl_init_session_reuse_cb * sess_reuse_cb);

c_fwd struct Curl_ssl;

c_global extern const struct Curl_ssl Curl_ssl_openssl;

c_proto CURLcode Curl_ssl_setup_x509_store(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx);

c_proto CURLcode Curl_ossl_add_session(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, const char * ssl_peer_key, SSL_SESSION * session, const char * alpn, unsigned char * quic_tp, size_t quic_tp_len, struct Curl_ssl_session * * psession);

c_proto CURLcode Curl_ossl_check_peer_cert(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, struct ssl_peer * peer);

c_proto void Curl_ossl_report_handshake(struct Curl_easy * data, struct ossl_ctx * octx);

c_proto void Curl_osslctx_cleanup(struct ossl_ctx * octx);

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_typedef enum { CURL_SSL_PEER_DNS, CURL_SSL_PEER_IPV4, CURL_SSL_PEER_IPV6 } ssl_peer_type;

c_struct ssl_peer {
  struct Curl_peer * origin;
  struct Curl_peer * peer;
  char * sni;
  char * scache_key;
  ssl_peer_type type;
  uint8_t transport;
};

c_proto void Curl_ssl_free_certinfo(struct Curl_easy * data);

c_proto CURLcode Curl_ssl_init_certinfo(struct Curl_easy * data, int num);

c_proto CURLcode Curl_ssl_push_certinfo_len(struct Curl_easy * data, int certnum, const char * label, const char * value, size_t valuelen);

c_proto CURLcode Curl_pin_peer_pubkey(struct Curl_easy * data, const char * pinnedpubkey, const unsigned char * pubkey, size_t pubkeylen);

c_proto struct ssl_easy_config * Curl_ssl_cf_get_easy_config(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto struct ssl_filter_config * Curl_ssl_cf_get_filter_config(struct Curl_cfilter * cf);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_fwd struct Curl_ssl;

c_fwd struct ssl_connect_data;

c_fwd struct Curl_ssl_session;

c_struct alpn_spec {
  char entries[3][10];
  size_t count;
};

c_struct alpn_proto_buf {
  unsigned char data[33];
  int len;
};

c_proto CURLcode Curl_alpn_to_proto_buf(struct alpn_proto_buf * buf, const struct alpn_spec * spec);

c_proto CURLcode Curl_alpn_to_proto_str(struct alpn_proto_buf * buf, const struct alpn_spec * spec);

c_proto void Curl_alpn_restrict_to(struct alpn_spec * spec, const char * proto);

c_proto void Curl_alpn_copy(struct alpn_spec * dest, const struct alpn_spec * src);

c_proto CURLcode Curl_alpn_set_negotiated(struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_connect_data * connssl, const unsigned char * proto, size_t proto_len);

c_typedef enum { ssl_connect_1, ssl_connect_2, ssl_connect_3, ssl_connect_done } ssl_connect_state;

c_typedef enum { ssl_connection_none, ssl_connection_deferred, ssl_connection_negotiating, ssl_connection_complete } ssl_connection_state;

c_typedef enum { ssl_earlydata_none, ssl_earlydata_await, ssl_earlydata_sending, ssl_earlydata_sent, ssl_earlydata_accepted, ssl_earlydata_rejected } ssl_earlydata_state;

c_struct ssl_connect_data {
  const struct Curl_ssl * ssl_impl;
  struct ssl_peer peer;
  const struct alpn_spec * alpn;
  void * backend;
  struct cf_call_data call_data;
  struct Curl_ssl_session * session;
  struct curltime handshake_done;
  struct {
    char * alpn;
  } negotiated;
  struct bufq earlydata;
  size_t earlydata_max;
  size_t earlydata_skip;
  ssl_connection_state state;
  ssl_connect_state connecting_state;
  ssl_earlydata_state earlydata_state;
  int io_need;
  curl_bit peer_closed : 1;
  curl_bit prefs_checked : 1;
  curl_bit input_pending : 1;
  curl_bit stats_reported : 1;
};

c_struct Curl_ssl {
  curl_ssl_backend info;
  unsigned int supports;
  size_t sizeof_ssl_backend_data;
  int (*init)(void);
  void (*cleanup)(void);
  size_t (*version)(char *, size_t);
  CURLcode (*shut_down)(struct Curl_cfilter *, struct Curl_easy *, _Bool, _Bool *);
  _Bool (*data_pending)(struct Curl_cfilter *, const struct Curl_easy *);
  CURLcode (*random)(struct Curl_easy *, unsigned char *, size_t);
  _Bool (*cert_status_request)(void);
  CURLcode (*do_connect)(struct Curl_cfilter *, struct Curl_easy *, _Bool *);
  CURLcode (*adjust_pollset)(struct Curl_cfilter *, struct Curl_easy *, struct easy_pollset *);
  void * (*get_internals)(struct ssl_connect_data *, CURLINFO);
  void (*close)(struct Curl_cfilter *, struct Curl_easy *);
  void (*close_all)(struct Curl_easy *);
  struct curl_slist * (*engines_list)(struct Curl_easy *);
  CURLcode (*recv_plain)(struct Curl_cfilter *, struct Curl_easy *, char *, size_t, size_t *);
  CURLcode (*send_plain)(struct Curl_cfilter *, struct Curl_easy *, const void *, size_t, size_t *);
  CURLcode (*get_channel_binding)(struct Curl_easy *, struct dynbuf *);
};

c_proto CURLcode Curl_ssl_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps);

c_proto _Bool Curl_ssl_cf_is_proxy(struct Curl_cfilter * cf);

c_proto CURLcode Curl_on_session_reuse(struct Curl_cfilter * cf, struct Curl_easy * data, struct alpn_spec * alpns, struct Curl_ssl_session * scs, _Bool * do_early_data, _Bool early_data_allowed);

c_proto struct Curl_ssl_session * Curl_ssl_get_primary_session(struct Curl_easy * data, const struct Curl_cftype * cft);

c_fwd struct Curl_ssl_scache;

c_fwd struct Curl_ssl_session;

c_proto _Bool Curl_ssl_scache_use(struct Curl_cfilter * cf, struct Curl_easy * data);

c_struct Curl_ssl_session {
  uint8_t * sdata;
  size_t sdata_len;
  curl_off_t valid_until;
  int ietf_tls_id;
  char * alpn;
  size_t earlydata_max;
  uint8_t * quic_tp;
  size_t quic_tp_len;
  struct Curl_llist_node list;
  curl_bit sectrust_verified : 1;
};

c_proto CURLcode Curl_ssl_session_create2(void * sdata, size_t sdata_len, int ietf_tls_id, const char * alpn, curl_off_t valid_until, size_t earlydata_max, unsigned char * quic_tp, size_t quic_tp_len, struct Curl_ssl_session * * psession);

c_proto CURLcode Curl_ssl_session_dup(struct Curl_ssl_session * src, struct Curl_ssl_session * * pdest);

c_proto void Curl_ssl_session_destroy(struct Curl_ssl_session * s);

c_proto CURLcode Curl_ssl_scache_put(struct Curl_cfilter * cf, struct Curl_easy * data, const char * ssl_peer_key, struct Curl_ssl_session * s);

c_proto CURLcode Curl_ssl_scache_take(struct Curl_cfilter * cf, struct Curl_easy * data, const char * ssl_peer_key, struct Curl_ssl_session * * ps);

c_proto void Curl_ssl_scache_return(struct Curl_cfilter * cf, struct Curl_easy * data, const char * ssl_peer_key, struct Curl_ssl_session * s);

c_proto void Curl_ssl_scache_remove_all(struct Curl_cfilter * cf, struct Curl_easy * data, const char * ssl_peer_key);

c_proto void Curl_tls_keylog_open(void);

c_proto void Curl_tls_keylog_close(void);

c_proto _Bool Curl_tls_keylog_enabled(void);

c_proto _Bool Curl_tls_keylog_write_line(const char * line);

c_proto _Bool Curl_cert_hostcheck(const char * match, size_t matchlen, const char * hostname, size_t hostlen);

c_proto CURLcode Curl_xfer_pause_recv(struct Curl_easy * data, _Bool enable, _Bool flush);

c_proto const char * curlx_strerror(int err, char * buf, size_t buflen);

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto int RAND_bytes(unsigned char * buf, int num);

c_proto int RAND_status(void);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_fwd struct stack_st_GENERAL_NAME;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto int X509V3_EXT_print(BIO * out, X509_EXTENSION * ext, unsigned long flag, int indent);

c_proto int X509_check_issued(X509 * issuer, X509 * subject);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto unsigned long ERR_get_error(void);

c_proto unsigned long ERR_peek_error(void);

c_proto unsigned long ERR_peek_last_error(void);

c_proto void ERR_clear_error(void);

c_proto void ERR_error_string_n(unsigned long e, char * buf, size_t len);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_proto extern void PKCS12_free(PKCS12 * a);

c_proto int PKCS12_parse(PKCS12 * p12, const char * pass, EVP_PKEY * * pkey, X509 * * cert, struct stack_st_X509 * * ca);

c_proto PKCS12 * d2i_PKCS12_bio(BIO * bp, PKCS12 * * p12);

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto OCSP_CERTID * OCSP_cert_to_id(const EVP_MD * dgst, const X509 * subject, const X509 * issuer);

c_proto int OCSP_response_status(OCSP_RESPONSE * resp);

c_proto OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp);

c_proto int OCSP_resp_find_status(OCSP_BASICRESP * bs, OCSP_CERTID * id, int * status, int * reason, ASN1_GENERALIZEDTIME * * revtime, ASN1_GENERALIZEDTIME * * thisupd, ASN1_GENERALIZEDTIME * * nextupd);

c_proto int OCSP_check_validity(ASN1_GENERALIZEDTIME * thisupd, ASN1_GENERALIZEDTIME * nextupd, long sec, long maxsec);

c_proto extern void OCSP_BASICRESP_free(OCSP_BASICRESP * a);

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_proto extern OCSP_RESPONSE * d2i_OCSP_RESPONSE(OCSP_RESPONSE * * a, const unsigned char * * in, long len);

c_proto extern void OCSP_CERTID_free(OCSP_CERTID * a);

c_proto const char * OCSP_response_status_str(long s);

c_proto const char * OCSP_cert_status_str(long s);

c_proto const char * OCSP_crl_reason_str(long s);

c_proto int OCSP_basic_verify(OCSP_BASICRESP * bs, struct stack_st_X509 * certs, X509_STORE * st, unsigned long flags);

c_proto void * UI_get0_user_data(UI * ui);

c_proto UI_METHOD * UI_OpenSSL(void);

c_fwd struct ui_string_st;

c_typedef struct ui_string_st UI_STRING;

c_enum UI_string_types {
  UIT_NONE = 0,
  UIT_PROMPT,
  UIT_VERIFY,
  UIT_BOOLEAN,
  UIT_INFO,
  UIT_ERROR
};

c_proto UI_METHOD * UI_create_method(const char * name);

c_proto void UI_destroy_method(UI_METHOD * ui_method);

c_proto int UI_method_set_opener(UI_METHOD * method, int (*opener)(UI *));

c_proto int UI_method_set_writer(UI_METHOD * method, int (*writer)(UI *, UI_STRING *));

c_proto int UI_method_set_reader(UI_METHOD * method, int (*reader)(UI *, UI_STRING *));

c_proto int UI_method_set_closer(UI_METHOD * method, int (*closer)(UI *));

c_typedef int (*c2lean_fnret_1)(UI *);

c_proto c2lean_fnret_1 UI_method_get_opener(const UI_METHOD * method);

c_typedef int (*c2lean_fnret_2)(UI *, UI_STRING *);

c_proto c2lean_fnret_2 UI_method_get_writer(const UI_METHOD * method);

c_proto c2lean_fnret_2 UI_method_get_reader(const UI_METHOD * method);

c_proto c2lean_fnret_1 UI_method_get_closer(const UI_METHOD * method);

c_proto enum UI_string_types UI_get_string_type(UI_STRING * uis);

c_proto int UI_get_input_flags(UI_STRING * uis);

c_proto int UI_set_result(UI * ui, UI_STRING * uis, const char * result);

c_proto extern ENGINE * ENGINE_get_first(void);

c_proto extern ENGINE * ENGINE_get_next(ENGINE * e);

c_proto extern ENGINE * ENGINE_by_id(const char * id);

c_proto extern int ENGINE_ctrl(ENGINE * e, int cmd, long i, void * p, void (*f)(void));

c_proto extern int ENGINE_ctrl_cmd(ENGINE * e, const char * cmd_name, long i, void * p, void (*f)(void), int cmd_optional);

c_proto extern int ENGINE_free(ENGINE * e);

c_proto extern const char * ENGINE_get_id(const ENGINE * e);

c_proto extern int ENGINE_init(ENGINE * e);

c_proto extern int ENGINE_finish(ENGINE * e);

c_proto extern EVP_PKEY * ENGINE_load_private_key(ENGINE * e, const char * key_id, UI_METHOD * ui_method, void * callback_data);

c_proto extern int ENGINE_set_default(ENGINE * e, unsigned int flags);

c_proto OSSL_PROVIDER * OSSL_PROVIDER_try_load(OSSL_LIB_CTX * arg0, const char * name, int retain_fallbacks);

c_proto int OSSL_PROVIDER_unload(OSSL_PROVIDER * prov);

c_proto int OSSL_PROVIDER_available(OSSL_LIB_CTX * arg0, const char * name);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_CTX * OSSL_STORE_open_ex(const char * uri, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params, OSSL_STORE_post_process_info_fn post_process, void * post_process_data);

c_proto OSSL_STORE_INFO * OSSL_STORE_load(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_close(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info);

c_proto EVP_PKEY * OSSL_STORE_INFO_get1_PKEY(const OSSL_STORE_INFO * info);

c_proto X509 * OSSL_STORE_INFO_get1_CERT(const OSSL_STORE_INFO * info);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_proto int OSSL_STORE_expect(OSSL_STORE_CTX * ctx, int expected_type);

c_typedef int numcert_t;

c_typedef unsigned long sslerr_t;

c_fn static size_t ossl_ASN1_STRING_get_length(const ASN1_STRING * str) {
  const int length = ASN1_STRING_length(str);
  return length >= 0 ? (size_t)length : 0;
}

c_proto static CURLcode push_certinfo(struct Curl_easy * data, BIO * mem, const char * label, int num);

c_fn static CURLcode push_certinfo(struct Curl_easy * data, BIO * mem, const char * label, int num) {
  char * ptr;
  long len = BIO_ctrl(mem, 3, 0, (char *)(&ptr));
  CURLcode result = Curl_ssl_push_certinfo_len(data, num, label, ptr, len);
  (void)(int)BIO_ctrl(mem, 1, 0, ((void *)0));
  return result;
}

c_proto static CURLcode pubkey_show(struct Curl_easy * data, BIO * mem, int num, const char * type, const char * name, const BIGNUM * bn);

c_fn static CURLcode pubkey_show(struct Curl_easy * data, BIO * mem, int num, const char * type, const char * name, const BIGNUM * bn) {
  char namebuf[32];
  curl_msnprintf(namebuf, (sizeof((namebuf))), "%s(%s)", type, name);
  if (bn)
    BN_print(mem, bn);
  return push_certinfo(data, mem, namebuf, num);
}

c_fn static int asn1_object_dump(const ASN1_OBJECT * a, char * buf, size_t len) {
  int i = i2t_ASN1_OBJECT(buf, (int)len, a);
  return (i >= (int)len);
}

c_fn static CURLcode X509V3_ext(struct Curl_easy * data, int certnum, const struct stack_st_X509_EXTENSION * extsarg) {
  int i;
  CURLcode result = CURLE_OK;
  const struct stack_st_X509_EXTENSION * exts = extsarg;
  if ((int)OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) <= 0)
    return result;
  for (i = 0; i < (int)OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); i++) {
    const ASN1_OBJECT * obj;
    X509_EXTENSION * ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), ((numcert_t)i)));
    BUF_MEM * biomem;
    char namebuf[128];
    BIO * bio_out = BIO_new(BIO_s_mem());
    if (!bio_out)
      return result;
    obj = X509_EXTENSION_get_object(ext);
    if (asn1_object_dump(obj, namebuf, (sizeof((namebuf)))))
      namebuf[((sizeof((namebuf))) - 1)] = 0;
    if (!X509V3_EXT_print(bio_out, ext, 0, 0))
      ASN1_STRING_print(bio_out, (const ASN1_STRING *)X509_EXTENSION_get_data(ext));
    BIO_ctrl(bio_out, 115, 0, (char *)(&biomem));
    result = Curl_ssl_push_certinfo_len(data, certnum, namebuf, biomem->data, biomem->length);
    BIO_free(bio_out);
    if (result)
      break;
  }
  return result;
}

c_fn static CURLcode get_pkey_rsa(struct Curl_easy * data, EVP_PKEY * pubkey, BIO * mem, int i) {
  CURLcode result = CURLE_OK;
  BIGNUM * n = ((void *)0);
  BIGNUM * e = ((void *)0);
  EVP_PKEY_get_bn_param(pubkey, "n", &n);
  EVP_PKEY_get_bn_param(pubkey, "e", &e);
  BIO_printf(mem, "%d", (int)(n ? BN_num_bits(n) : 0));
  result = push_certinfo(data, mem, "RSA Public Key", i);
  if (!result) {
    result = pubkey_show(data, mem, i, "rsa", "n", n);
    if (!result)
      result = pubkey_show(data, mem, i, "rsa", "e", e);
  }
  BN_clear_free(n);
  BN_clear_free(e);
  return result;
}

c_fn static CURLcode get_pkey_dsa(struct Curl_easy * data, EVP_PKEY * pubkey, BIO * mem, int i) {
  CURLcode result = CURLE_OK;
  BIGNUM * p = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * g = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  EVP_PKEY_get_bn_param(pubkey, "p", &p);
  EVP_PKEY_get_bn_param(pubkey, "q", &q);
  EVP_PKEY_get_bn_param(pubkey, "g", &g);
  EVP_PKEY_get_bn_param(pubkey, "pub", &pub_key);
  result = pubkey_show(data, mem, i, "dsa", "p", p);
  if (!result)
    result = pubkey_show(data, mem, i, "dsa", "q", q);
  if (!result)
    result = pubkey_show(data, mem, i, "dsa", "g", g);
  if (!result)
    result = pubkey_show(data, mem, i, "dsa", "pub_key", pub_key);
  BN_clear_free(p);
  BN_clear_free(q);
  BN_clear_free(g);
  BN_clear_free(pub_key);
  return result;
}

c_fn static CURLcode get_pkey_dh(struct Curl_easy * data, EVP_PKEY * pubkey, BIO * mem, int i) {
  CURLcode result;
  BIGNUM * p = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * g = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  EVP_PKEY_get_bn_param(pubkey, "p", &p);
  EVP_PKEY_get_bn_param(pubkey, "q", &q);
  EVP_PKEY_get_bn_param(pubkey, "g", &g);
  EVP_PKEY_get_bn_param(pubkey, "pub", &pub_key);
  result = pubkey_show(data, mem, i, "dh", "p", p);
  if (!result)
    result = pubkey_show(data, mem, i, "dh", "q", q);
  if (!result)
    result = pubkey_show(data, mem, i, "dh", "g", g);
  if (!result)
    result = pubkey_show(data, mem, i, "dh", "pub_key", pub_key);
  BN_clear_free(p);
  BN_clear_free(q);
  BN_clear_free(g);
  BN_clear_free(pub_key);
  return result;
}

c_typedef const X509_PUBKEY pubkeytype_t;

c_fn static CURLcode ossl_certchain(struct Curl_easy * data, SSL * ssl) {
  CURLcode result;
  struct stack_st_X509 * sk;
  int i;
  numcert_t numcerts;
  BIO * mem;
  do {
  } while (0);
  sk = SSL_get_peer_cert_chain(ssl);
  if (!sk)
    return CURLE_SSL_CONNECT_ERROR;
  numcerts = OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk));
  if (numcerts > 100) {
    Curl_failf(data, "%d certificates is more than allowed (%d)", (int)numcerts, 100);
    return CURLE_SSL_CONNECT_ERROR;
  }
  result = Curl_ssl_init_certinfo(data, (int)numcerts);
  if (result)
    return result;
  mem = BIO_new(BIO_s_mem());
  if (!mem)
    result = CURLE_OUT_OF_MEMORY;
  for (i = 0; !result && (i < (int)numcerts); i++) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), ((numcert_t)i)));
    EVP_PKEY * pubkey = ((void *)0);
    size_t j;
    const ASN1_BIT_STRING * psig = ((void *)0);
    X509_NAME_print_ex(mem, X509_get_subject_name(x), 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
    result = push_certinfo(data, mem, "Subject", i);
    if (result)
      break;
    X509_NAME_print_ex(mem, X509_get_issuer_name(x), 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
    result = push_certinfo(data, mem, "Issuer", i);
    if (result)
      break;
    BIO_printf(mem, "%lx", (unsigned long)X509_get_version(x));
    result = push_certinfo(data, mem, "Version", i);
    if (result)
      break;
    {
      ASN1_INTEGER * num = X509_get_serialNumber(x);
      const unsigned char * numdata = ASN1_STRING_get0_data(num);
      const size_t numlen = ossl_ASN1_STRING_get_length(num);
      if (ASN1_STRING_type(num) == (2 | 256))
        BIO_puts(mem, "-");
      for (j = 0; j < numlen; j++)
        BIO_printf(mem, "%02x", numdata[j]);
    }
    result = push_certinfo(data, mem, "Serial Number", i);
    if (result)
      break;
    {
      const X509_ALGOR * sigalg = ((void *)0);
      pubkeytype_t * xpubkey = ((void *)0);
      ASN1_OBJECT * pubkeyoid = ((void *)0);
      X509_get0_signature(&psig, &sigalg, x);
      if (sigalg) {
        const ASN1_OBJECT * sigalgoid = ((void *)0);
        X509_ALGOR_get0(&sigalgoid, ((void *)0), ((void *)0), sigalg);
        i2a_ASN1_OBJECT(mem, sigalgoid);
        result = push_certinfo(data, mem, "Signature Algorithm", i);
        if (result)
          break;
      }
      xpubkey = X509_get_X509_PUBKEY(x);
      if (xpubkey) {
        X509_PUBKEY_get0_param(&pubkeyoid, ((void *)0), ((void *)0), ((void *)0), xpubkey);
        if (pubkeyoid) {
          i2a_ASN1_OBJECT(mem, pubkeyoid);
          result = push_certinfo(data, mem, "Public Key Algorithm", i);
          if (result)
            break;
        }
      }
      result = X509V3_ext(data, i, X509_get0_extensions(x));
      if (result)
        break;
    }
    ASN1_TIME_print(mem, X509_get0_notBefore(x));
    result = push_certinfo(data, mem, "Start date", i);
    if (result)
      break;
    ASN1_TIME_print(mem, X509_get0_notAfter(x));
    result = push_certinfo(data, mem, "Expire date", i);
    if (result)
      break;
    pubkey = X509_get0_pubkey(x);
    if (!pubkey)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "   Unable to load public key");
      } while (0);
    else {
      switch (EVP_PKEY_get_id(pubkey)) {
      case 6:
        result = get_pkey_rsa(data, pubkey, mem, i);
      break;
      case 116:
        result = get_pkey_dsa(data, pubkey, mem, i);
      break;
      case 28:
        result = get_pkey_dh(data, pubkey, mem, i);
      break;
      }
    }
    if (!result && psig) {
      const unsigned char * psigdata = ASN1_STRING_get0_data(psig);
      const size_t psiglen = ossl_ASN1_STRING_get_length(psig);
      for (j = 0; j < psiglen; j++)
        BIO_printf(mem, "%02x:", psigdata[j]);
      result = push_certinfo(data, mem, "Signature", i);
    }
    if (!result) {
      PEM_write_bio_X509(mem, x);
      result = push_certinfo(data, mem, "Cert", i);
    }
  }
  BIO_free(mem);
  if (result)
    Curl_ssl_free_certinfo(data);
  return result;
}

c_fn static int ossl_bio_cf_create(BIO * bio) {
  BIO_set_shutdown(bio, 1);
  BIO_set_init(bio, 1);
  BIO_set_data(bio, ((void *)0));
  return 1;
}

c_fn static int ossl_bio_cf_destroy(BIO * bio) {
  if (!bio)
    return 0;
  return 1;
}

c_fn static long ossl_bio_cf_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  struct Curl_cfilter * cf = BIO_get_data(bio);
  long ret = 1;
  (void)ptr;
  switch (cmd) {
  case 8:
    ret = (long)BIO_get_shutdown(bio);
  break;
  case 9:
    BIO_set_shutdown(bio, (int)num);
  break;
  case 11:
    ret = 1;
  break;
  case 12:
    ret = 1;
  break;
  case 2:
    {
      struct ssl_connect_data * connssl = cf->ctx;
      return connssl->peer_closed;
    }
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int ossl_bio_cf_out_write(BIO * bio, const char * buf, int blen) {
  struct Curl_cfilter * cf = BIO_get_data(bio);
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  struct Curl_easy * data = ((cf) ? (((struct ssl_connect_data *)(cf)->ctx)->call_data.data) : ((void *)0));
  size_t nwritten;
  CURLcode result;
  do {
  } while (0);
  if (blen < 0)
    return 0;
  result = Curl_conn_cf_send(cf->next, data, (const uint8_t *)buf, (size_t)blen, 0, &nwritten);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "ossl_bio_cf_out_write(len=%d) -> %d, %zu", blen, (int)result, nwritten);
  } while (0);
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  octx->io_result = result;
  if (result) {
    if (result == CURLE_AGAIN)
      BIO_set_flags(bio, (2 | 8));
    return -1;
  }
  return (int)nwritten;
}

c_fn static int ossl_bio_cf_in_read(BIO * bio, char * buf, int blen) {
  struct Curl_cfilter * cf = BIO_get_data(bio);
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  struct Curl_easy * data = ((cf) ? (((struct ssl_connect_data *)(cf)->ctx)->call_data.data) : ((void *)0));
  size_t nread;
  CURLcode result;
  CURLcode r2;
  do {
  } while (0);
  if (!buf)
    return 0;
  if (blen < 0)
    return 0;
  result = Curl_conn_cf_recv(cf->next, data, buf, (size_t)blen, &nread);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "ossl_bio_cf_in_read(len=%d) -> %d, %zu", blen, (int)result, nread);
  } while (0);
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  octx->io_result = result;
  if (result) {
    if (result == CURLE_AGAIN)
      BIO_set_flags(bio, (1 | 8));
  } else {
    connssl->input_pending = 1;
    if (nread == 0)
      connssl->peer_closed = 1;
  }
  if (!octx->x509_store_setup) {
    r2 = Curl_ssl_setup_x509_store(cf, data, octx);
    if (r2) {
      BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
      octx->io_result = r2;
      return -1;
    }
    octx->x509_store_setup = 1;
  }
  return result ? -1 : (int)nread;
}

c_fn static BIO_METHOD * ossl_bio_cf_method_create(void) {
  BIO_METHOD * m = BIO_meth_new((1 | 1024), "OpenSSL CF BIO");
  if (m) {
    BIO_meth_set_write(m, &ossl_bio_cf_out_write);
    BIO_meth_set_read(m, &ossl_bio_cf_in_read);
    BIO_meth_set_ctrl(m, &ossl_bio_cf_ctrl);
    BIO_meth_set_create(m, &ossl_bio_cf_create);
    BIO_meth_set_destroy(m, &ossl_bio_cf_destroy);
  }
  return m;
}

c_fn static void ossl_bio_cf_method_free(BIO_METHOD * m) {
  if (m)
    BIO_meth_free(m);
}

c_fn static void ossl_keylog_callback(const SSL * ssl, const char * line) {
  (void)ssl;
  Curl_tls_keylog_write_line(line);
}

c_fn static const char * SSL_ERROR_to_str(int err) {
  switch (err) {
  case 0:
    return "SSL_ERROR_NONE";
  case 1:
    return "SSL_ERROR_SSL";
  case 2:
    return "SSL_ERROR_WANT_READ";
  case 3:
    return "SSL_ERROR_WANT_WRITE";
  case 4:
    return "SSL_ERROR_WANT_X509_LOOKUP";
  case 5:
    return "SSL_ERROR_SYSCALL";
  case 6:
    return "SSL_ERROR_ZERO_RETURN";
  case 7:
    return "SSL_ERROR_WANT_CONNECT";
  case 8:
    return "SSL_ERROR_WANT_ACCEPT";
  case 9:
    return "SSL_ERROR_WANT_ASYNC";
  case 10:
    return "SSL_ERROR_WANT_ASYNC_JOB";
  case 11:
    return "SSL_ERROR_WANT_CLIENT_HELLO_CB";
  default:
    return "SSL_ERROR unknown";
  }
}

c_fn static char * ossl_strerror(unsigned long error, char * buf, size_t size) {
  size_t len;
  do {
  } while (0);
  *buf = '\x00';
  len = Curl_ossl_version(buf, size);
  do {
  } while (0);
  if (len < (size - 2)) {
    buf += len;
    size -= (len + 2);
    *buf++ = ':';
    *buf++ = ' ';
    *buf = '\x00';
  }
  ERR_error_string_n(error, buf, size);
  if (!*buf) {
    const char * msg = error ? "Unknown error" : "No error";
    curlx_strcopy(buf, size, msg, strlen(msg));
  }
  return buf;
}

c_fn static int passwd_callback(char * buf, int num, int encrypting, void * password) {
  do {
  } while (0);
  if (!encrypting && num >= 0 && password) {
    int klen = curlx_uztosi(strlen((char *)password));
    if (num > klen) {
      memcpy(buf, password, klen + 1);
      return klen;
    }
  }
  return 0;
}

c_fn static _Bool rand_enough(void) {
  return RAND_status() != 0;
}

c_fn static CURLcode ossl_seed(struct Curl_easy * data) {
  if (data->multi && data->multi->ssl_seeded)
    return CURLE_OK;
  if (rand_enough()) {
    if (data->multi)
      data->multi->ssl_seeded = 1;
    return CURLE_OK;
  }
  Curl_failf(data, "Insufficient randomness");
  return CURLE_SSL_CONNECT_ERROR;
}

c_fn static int ossl_do_file_type(const char * type) {
  if (!type || !type[0])
    return 1;
  if (curl_strequal(type, "PEM"))
    return 1;
  if (curl_strequal(type, "DER"))
    return 2;
  if (curl_strequal(type, "PROV"))
    return 44;
  if (curl_strequal(type, "ENG"))
    return 42;
  if (curl_strequal(type, "P12"))
    return 43;
  return -1;
}

c_fn static int ssl_ui_reader(UI * ui, UI_STRING * uis) {
  const char * password;
  switch (UI_get_string_type(uis)) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    password = (const char *)UI_get0_user_data(ui);
  if (password && (UI_get_input_flags(uis) & 2)) {
    UI_set_result(ui, uis, password);
    return 1;
  }
  __c_fallthrough;
  default:
    break;
  }
  return UI_method_get_reader(UI_OpenSSL())(ui, uis);
}

c_fn static int ssl_ui_writer(UI * ui, UI_STRING * uis) {
  switch (UI_get_string_type(uis)) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    if (UI_get0_user_data(ui) && (UI_get_input_flags(uis) & 2)) {
      return 1;
    }
  __c_fallthrough;
  default:
    break;
  }
  return UI_method_get_writer(UI_OpenSSL())(ui, uis);
}

c_fn static _Bool is_pkcs11_uri(const char * string) {
  return string && curl_strnequal(string, "pkcs11:", 7);
}

c_proto static CURLcode ossl_set_engine(struct Curl_easy * data, struct ossl_ctx * octx, const char * name);

c_proto static CURLcode ossl_set_provider(struct Curl_easy * data, struct ossl_ctx * octx, const char * iname);

c_fn static int use_certificate_blob(SSL_CTX * ctx, const struct curl_blob * blob, int type, const char * key_passwd) {
  int ret = 0;
  X509 * x = ((void *)0);
  BIO * in = BIO_new_mem_buf(blob->data, (int)blob->len);
  if (!in)
    return CURLE_OUT_OF_MEMORY;
  if (type == 2) {
    x = d2i_X509_bio(in, ((void *)0));
  } else
    if (type == 1) {
      x = PEM_read_bio_X509(in, ((void *)0), passwd_callback, ((void *)(uintptr_t)(const void *)(key_passwd)));
    } else {
      ret = 0;
      goto end;
    }
  if (!x) {
    ret = 0;
    goto end;
  }
  ret = SSL_CTX_use_certificate(ctx, x);
  end:
  X509_free(x);
  BIO_free(in);
  return ret;
}

c_fn static int use_privatekey_blob(SSL_CTX * ctx, const struct curl_blob * blob, int type, const char * key_passwd) {
  int ret = 0;
  EVP_PKEY * pkey = ((void *)0);
  BIO * in = BIO_new_mem_buf(blob->data, (int)blob->len);
  if (!in)
    return CURLE_OUT_OF_MEMORY;
  if (type == 1)
    pkey = PEM_read_bio_PrivateKey(in, ((void *)0), passwd_callback, ((void *)(uintptr_t)(const void *)(key_passwd)));
  else
    if (type == 2)
      pkey = d2i_PrivateKey_bio(in, ((void *)0));
    else
      goto end;
  if (!pkey)
    goto end;
  ret = SSL_CTX_use_PrivateKey(ctx, pkey);
  EVP_PKEY_free(pkey);
  end:
  BIO_free(in);
  return ret;
}

c_fn static int use_certificate_chain_blob(SSL_CTX * ctx, const struct curl_blob * blob, const char * key_passwd) {
  int ret = 0;
  X509 * x = ((void *)0);
  BIO * in = BIO_new_mem_buf(blob->data, (int)blob->len);
  if (!in)
    return CURLE_OUT_OF_MEMORY;
  ERR_clear_error();
  x = PEM_read_bio_X509_AUX(in, ((void *)0), passwd_callback, ((void *)(uintptr_t)(const void *)(key_passwd)));
  if (!x)
    goto end;
  ret = SSL_CTX_use_certificate(ctx, x);
  if (ERR_peek_error() != 0)
    ret = 0;
  if (ret) {
    X509 * ca;
    sslerr_t err;
    if (!SSL_CTX_ctrl(ctx, 88, 0, (char *)(((void *)0)))) {
      ret = 0;
      goto end;
    }
    while ((ca = PEM_read_bio_X509(in, ((void *)0), passwd_callback, ((void *)(uintptr_t)(const void *)(key_passwd)))) != ((void *)0)) {
      if (!SSL_CTX_ctrl(ctx, 89, 0, (char *)(ca))) {
        X509_free(ca);
        ret = 0;
        goto end;
      }
    }
    err = ERR_peek_last_error();
    if ((ERR_GET_LIB(err) == 9) && (ERR_GET_REASON(err) == 108))
      ERR_clear_error();
    else
      ret = 0;
  }
  end:
  X509_free(x);
  BIO_free(in);
  return ret;
}

c_fn static int enginecheck(struct Curl_easy * data, struct ossl_ctx * octx, const char * key_file, const char * key_passwd) {
  EVP_PKEY * priv_key = ((void *)0);
  SSL_CTX * ctx = octx->ssl_ctx;
  if (!octx->p.engine && is_pkcs11_uri(key_file) && ossl_set_engine(data, octx, "pkcs11") != CURLE_OK)
    return 0;
  if (octx->p.engine) {
    UI_METHOD * ui_method = UI_create_method("curl user interface");
    if (!ui_method) {
      Curl_failf(data, "unable to create OpenSSL user-interface method");
      return 0;
    }
    UI_method_set_opener(ui_method, UI_method_get_opener(UI_OpenSSL()));
    UI_method_set_closer(ui_method, UI_method_get_closer(UI_OpenSSL()));
    UI_method_set_reader(ui_method, ssl_ui_reader);
    UI_method_set_writer(ui_method, ssl_ui_writer);
    priv_key = ENGINE_load_private_key(octx->p.engine, key_file, ui_method, ((void *)(uintptr_t)(const void *)(key_passwd)));
    UI_destroy_method(ui_method);
    if (!priv_key) {
      Curl_failf(data, "failed to load private key from crypto engine");
      return 0;
    }
    if (SSL_CTX_use_PrivateKey(ctx, priv_key) != 1) {
      Curl_failf(data, "unable to set private key");
      EVP_PKEY_free(priv_key);
      return 0;
    }
    EVP_PKEY_free(priv_key);
  } else {
    Curl_failf(data, "crypto engine not set, cannot load private key");
    return 0;
  }
  return 1;
}

c_fn static int providercheck(struct Curl_easy * data, struct ossl_ctx * octx, const char * key_file) {
  char error_buffer[256];
  SSL_CTX * ctx = octx->ssl_ctx;
  if (!octx->p.provider_loaded && is_pkcs11_uri(key_file) && ossl_set_provider(data, octx, "pkcs11") != CURLE_OK) {
    return 0;
  }
  if (octx->p.provider_loaded) {
    EVP_PKEY * priv_key = ((void *)0);
    OSSL_STORE_CTX * store = ((void *)0);
    OSSL_STORE_INFO * info = ((void *)0);
    UI_METHOD * ui_method = UI_create_method("curl user interface");
    if (!ui_method) {
      Curl_failf(data, "unable to create OpenSSL user-interface method");
      return 0;
    }
    UI_method_set_opener(ui_method, UI_method_get_opener(UI_OpenSSL()));
    UI_method_set_closer(ui_method, UI_method_get_closer(UI_OpenSSL()));
    UI_method_set_reader(ui_method, ssl_ui_reader);
    UI_method_set_writer(ui_method, ssl_ui_writer);
    store = OSSL_STORE_open_ex(key_file, octx->p.libctx, octx->p.propq, ui_method, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
    if (!store) {
      Curl_failf(data, "Failed to open OpenSSL store: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      UI_destroy_method(ui_method);
      return 0;
    }
    if (OSSL_STORE_expect(store, 4) != 1) {
      Curl_failf(data, "Failed to set store preference. Ignoring the error: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
    }
    info = OSSL_STORE_load(store);
    if (info) {
      int ossl_type = OSSL_STORE_INFO_get_type(info);
      if (ossl_type == 4)
        priv_key = OSSL_STORE_INFO_get1_PKEY(info);
      OSSL_STORE_INFO_free(info);
    }
    OSSL_STORE_close(store);
    UI_destroy_method(ui_method);
    if (!priv_key) {
      Curl_failf(data, "No private key found in the openssl store: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
    if (SSL_CTX_use_PrivateKey(ctx, priv_key) != 1) {
      Curl_failf(data, "unable to set private key [%s]", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      EVP_PKEY_free(priv_key);
      return 0;
    }
    EVP_PKEY_free(priv_key);
  } else {
    Curl_failf(data, "crypto provider not set, cannot load private key");
    return 0;
  }
  return 1;
}

c_struct c2lean_anon_1 {
  const char * cert_id;
  X509 * cert;
};

c_fn static int engineload(struct Curl_easy * data, struct ossl_ctx * octx, const char * cert_file) {
  char error_buffer[256];
  SSL_CTX * ctx = octx->ssl_ctx;
  if (!octx->p.engine && is_pkcs11_uri(cert_file) && ossl_set_engine(data, octx, "pkcs11") != CURLE_OK)
    return 0;
  if (octx->p.engine) {
    static const char cmd_name[15] = "LOAD_CERT_CTRL";
    struct c2lean_anon_1 params;
    params.cert_id = cert_file;
    params.cert = ((void *)0);
    if (!ENGINE_ctrl(octx->p.engine, 13, 0, ((void *)(uintptr_t)(const void *)(cmd_name)), ((void *)0))) {
      Curl_failf(data, "SSL engine does not support loading certificates");
      return 0;
    }
    if (!ENGINE_ctrl_cmd(octx->p.engine, cmd_name, 0, &params, ((void *)0), 1)) {
      Curl_failf(data, "SSL engine cannot load client cert with id '%s' [%s]", cert_file, ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
    if (!params.cert) {
      Curl_failf(data, "SSL engine did not initialize the certificate properly.");
      return 0;
    }
    if (SSL_CTX_use_certificate(ctx, params.cert) != 1) {
      Curl_failf(data, "unable to set client certificate [%s]", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      X509_free(params.cert);
      return 0;
    }
    X509_free(params.cert);
  } else {
    Curl_failf(data, "crypto engine not set, cannot load certificate");
    return 0;
  }
  return 1;
}

c_fn static int providerload(struct Curl_easy * data, struct ossl_ctx * octx, const char * cert_file) {
  char error_buffer[256];
  SSL_CTX * ctx = octx->ssl_ctx;
  if (!octx->p.provider_loaded && is_pkcs11_uri(cert_file) && ossl_set_provider(data, octx, "pkcs11") != CURLE_OK)
    return 0;
  if (octx->p.provider_loaded) {
    OSSL_STORE_INFO * info = ((void *)0);
    X509 * cert = ((void *)0);
    OSSL_STORE_CTX * store = OSSL_STORE_open_ex(cert_file, octx->p.libctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0));
    int rc;
    if (!store) {
      Curl_failf(data, "Failed to open OpenSSL store: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
    if (OSSL_STORE_expect(store, 5) != 1) {
      Curl_failf(data, "Failed to set store preference. Ignoring the error: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
    }
    info = OSSL_STORE_load(store);
    if (info) {
      int ossl_type = OSSL_STORE_INFO_get_type(info);
      if (ossl_type == 5)
        cert = OSSL_STORE_INFO_get1_CERT(info);
      OSSL_STORE_INFO_free(info);
    }
    OSSL_STORE_close(store);
    if (!cert) {
      Curl_failf(data, "No cert found in the openssl store: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
    rc = SSL_CTX_use_certificate(ctx, cert);
    X509_free(cert);
    if (rc != 1) {
      Curl_failf(data, "unable to set client certificate [%s]", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
  } else {
    Curl_failf(data, "crypto provider not set, cannot load certificate");
    return 0;
  }
  return 1;
}

c_fn static int pkcs12load(struct Curl_easy * data, SSL_CTX * ctx, const struct curl_blob * cert_blob, const char * cert_file, const char * key_passwd) {
  char error_buffer[256];
  BIO * cert_bio = ((void *)0);
  PKCS12 * p12 = ((void *)0);
  EVP_PKEY * pri;
  X509 * x509;
  int cert_done = 0;
  struct stack_st_X509 * ca = ((void *)0);
  if (cert_blob) {
    cert_bio = BIO_new_mem_buf(cert_blob->data, (int)cert_blob->len);
    if (!cert_bio) {
      Curl_failf(data, "BIO_new_mem_buf NULL, OpenSSL error %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
  } else {
    cert_bio = BIO_new(BIO_s_file());
    if (!cert_bio) {
      Curl_failf(data, "BIO_new return NULL, OpenSSL error %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return 0;
    }
    if ((int)BIO_ctrl(cert_bio, 108, 1 | 2, (char *)(((void *)(uintptr_t)(const void *)(cert_file)))) <= 0) {
      Curl_failf(data, "could not open PKCS12 file '%s'", cert_file);
      BIO_free(cert_bio);
      return 0;
    }
  }
  p12 = d2i_PKCS12_bio(cert_bio, ((void *)0));
  BIO_free(cert_bio);
  if (!p12) {
    Curl_failf(data, "error reading PKCS12 file '%s'", cert_blob ? "(memory blob)" : cert_file);
    return 0;
  }
  if (!PKCS12_parse(p12, key_passwd, &pri, &x509, &ca)) {
    Curl_failf(data, "could not parse PKCS12 file, check password, OpenSSL error %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
    PKCS12_free(p12);
    return 0;
  }
  PKCS12_free(p12);
  if (SSL_CTX_use_certificate(ctx, x509) != 1) {
    Curl_failf(data, "could not load PKCS12 client certificate, OpenSSL error %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
    goto fail;
  }
  if (SSL_CTX_use_PrivateKey(ctx, pri) != 1) {
    Curl_failf(data, "unable to use private key from PKCS12 file '%s'", cert_file);
    goto fail;
  }
  if (!SSL_CTX_check_private_key(ctx)) {
    Curl_failf(data, "private key from PKCS12 file '%s' does not match certificate in same file", cert_file);
    goto fail;
  }
  if (ca) {
    while (OPENSSL_sk_num(ossl_check_const_X509_sk_type(ca))) {
      X509 * x = ((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(ca)));
      if (!SSL_CTX_add_client_CA(ctx, x)) {
        X509_free(x);
        Curl_failf(data, "cannot add certificate to client CA list");
        goto fail;
      }
      if (!SSL_CTX_ctrl(ctx, 14, 0, (char *)(x))) {
        X509_free(x);
        Curl_failf(data, "cannot add certificate to certificate chain");
        goto fail;
      }
    }
  }
  cert_done = 1;
  fail:
  EVP_PKEY_free(pri);
  X509_free(x509);
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(ca), ossl_check_X509_freefunc_type(X509_free));
  if (!cert_done)
    return 0;
  return 1;
}

c_fn static CURLcode client_cert(struct Curl_easy * data, struct ossl_ctx * octx, char * cert_file, const struct curl_blob * cert_blob, const char * cert_type, char * key_file, const struct curl_blob * key_blob, const char * key_type, char * key_passwd) {
  char error_buffer[256];
  _Bool check_privkey = 1;
  int file_type = ossl_do_file_type(cert_type);
  SSL_CTX * ctx = octx->ssl_ctx;
  if (cert_file || cert_blob || (file_type == 42) || (file_type == 44)) {
    SSL * ssl;
    X509 * x509;
    _Bool pcks12_done = 0;
    int cert_use_result;
    if (key_passwd) {
      SSL_CTX_set_default_passwd_cb_userdata(ctx, key_passwd);
      SSL_CTX_set_default_passwd_cb(ctx, passwd_callback);
    }
    switch (file_type) {
    case 1:
      cert_use_result = cert_blob ? use_certificate_chain_blob(ctx, cert_blob, key_passwd) : SSL_CTX_use_certificate_chain_file(ctx, cert_file);
    if (cert_use_result != 1) {
      Curl_failf(data, "could not load PEM client certificate from %s, OpenSSL error %s, (no key found, wrong passphrase, or wrong file format?)", (cert_blob ? "CURLOPT_SSLCERT_BLOB" : cert_file), ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return CURLE_SSL_CERTPROBLEM;
    }
    break;
    case 2:
      cert_use_result = cert_blob ? use_certificate_blob(ctx, cert_blob, file_type, key_passwd) : SSL_CTX_use_certificate_file(ctx, cert_file, file_type);
    if (cert_use_result != 1) {
      Curl_failf(data, "could not load ASN1 client certificate from %s, OpenSSL error %s, (no key found, wrong passphrase, or wrong file format?)", (cert_blob ? "CURLOPT_SSLCERT_BLOB" : cert_file), ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      return CURLE_SSL_CERTPROBLEM;
    }
    break;
    case 42:
      if (!cert_file || !engineload(data, octx, cert_file))
        return CURLE_SSL_CERTPROBLEM;
    break;
    case 44:
      if (!cert_file || !providerload(data, octx, cert_file))
        return CURLE_SSL_CERTPROBLEM;
    break;
    case 43:
      if (!pkcs12load(data, ctx, cert_blob, cert_file, key_passwd))
        return CURLE_SSL_CERTPROBLEM;
    pcks12_done = 1;
    break;
    default:
      Curl_failf(data, "not supported file type '%s' for certificate", cert_type);
    return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    if (!key_file && !key_blob) {
      key_file = cert_file;
      key_blob = cert_blob;
    } else
      file_type = ossl_do_file_type(key_type);
    switch (file_type) {
    case 1:
    case 2:
      cert_use_result = key_blob ? use_privatekey_blob(ctx, key_blob, file_type, key_passwd) : SSL_CTX_use_PrivateKey_file(ctx, key_file, file_type);
    if (cert_use_result != 1) {
      Curl_failf(data, "unable to set private key file: '%s' type %s", key_file ? key_file : "(memory blob)", key_type ? key_type : "PEM");
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    break;
    case 42:
      if (!enginecheck(data, octx, key_file, key_passwd))
        return CURLE_SSL_CERTPROBLEM;
    break;
    case 44:
      if (!providercheck(data, octx, key_file))
        return CURLE_SSL_CERTPROBLEM;
    break;
    case 43:
      if (!pcks12_done) {
        Curl_failf(data, "file type P12 for private key not supported");
        return CURLE_SSL_CERTPROBLEM;
      }
    break;
    default:
      Curl_failf(data, "not supported file type for private key");
    return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    ssl = SSL_new(ctx);
    if (!ssl) {
      Curl_failf(data, "unable to create an SSL structure");
      return CURLE_OUT_OF_MEMORY;
    }
    x509 = SSL_get_certificate(ssl);
    if (x509)
      EVP_PKEY_copy_parameters(X509_get0_pubkey(x509), SSL_get_privatekey(ssl));
    {
      EVP_PKEY * priv_key = SSL_get_privatekey(ssl);
      if (EVP_PKEY_get_id(priv_key) == 6) {
        RSA * rsa = EVP_PKEY_get1_RSA(priv_key);
        if (RSA_flags(rsa) & 1)
          check_privkey = 0;
        RSA_free(rsa);
      }
    }
    SSL_free(ssl);
    if (check_privkey == 1) {
      if (!SSL_CTX_check_private_key(ctx)) {
        Curl_failf(data, "Private key does not match the certificate public key");
        return CURLE_SSL_CERTPROBLEM;
      }
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode x509_name_oneline(const X509_NAME * a, struct dynbuf * d) {
  BIO * bio_out = BIO_new(BIO_s_mem());
  BUF_MEM * biomem;
  int rc;
  CURLcode result = CURLE_OUT_OF_MEMORY;
  if (bio_out) {
    unsigned long flags = (3 << 16) | (((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0) & ~4 & ~(1 << 23));
    curlx_dyn_reset(d);
    rc = X509_NAME_print_ex(bio_out, a, 0, flags);
    if (rc != -1) {
      BIO_ctrl(bio_out, 115, 0, (char *)(&biomem));
      result = curlx_dyn_addn(d, biomem->data, biomem->length);
    }
    BIO_free(bio_out);
  }
  return result;
}

c_fn static int ossl_init(void) {
  const uint64_t flags = (512L | 1024L | 4096L | 8192L | 16384L) | 64L | 0;
  OPENSSL_init_ssl(flags, ((void *)0));
  Curl_tls_keylog_open();
  return 1;
}

c_fn static void ossl_cleanup(void) {
  Curl_tls_keylog_close();
}

c_fn static CURLcode ossl_set_engine(struct Curl_easy * data, struct ossl_ctx * octx, const char * name) {
  CURLcode result = CURLE_SSL_ENGINE_NOTFOUND;
  ENGINE * e = ENGINE_by_id(name);
  if (e) {
    if (octx->p.engine) {
      ENGINE_finish(octx->p.engine);
      ENGINE_free(octx->p.engine);
      octx->p.engine = ((void *)0);
    }
    if (!ENGINE_init(e)) {
      char buf[256];
      ENGINE_free(e);
      Curl_failf(data, "Failed to initialize SSL Engine '%s': %s", name, ossl_strerror(ERR_get_error(), buf, (sizeof((buf)))));
      result = CURLE_SSL_ENGINE_INITFAILED;
      e = ((void *)0);
    } else {
      result = CURLE_OK;
    }
    octx->p.engine = e;
    return result;
  }
  return ossl_set_provider(data, octx, name);
}

c_fn static CURLcode ossl_set_engine_default(struct Curl_easy * data, struct ossl_ctx * octx) {
  if (octx->p.engine) {
    if (ENGINE_set_default(octx->p.engine, (unsigned int)65535) > 0) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "set default crypto engine '%s'", ENGINE_get_id(octx->p.engine));
      } while (0);
    } else {
      Curl_failf(data, "set default crypto engine '%s' failed", ENGINE_get_id(octx->p.engine));
      return CURLE_SSL_ENGINE_SETFAILED;
    }
  }
  return CURLE_OK;
}

c_fn static struct curl_slist * ossl_engines_list(struct Curl_easy * data) {
  struct curl_slist * list = ((void *)0);
  struct curl_slist * beg;
  ENGINE * e;
  for (e = ENGINE_get_first(); e; e = ENGINE_get_next(e)) {
    beg = curl_slist_append(list, ENGINE_get_id(e));
    if (!beg) {
      curl_slist_free_all(list);
      return ((void *)0);
    }
    list = beg;
  }
  (void)data;
  return list;
}

c_fn static void ossl_provider_cleanup(struct ossl_ctx * octx) {
  if (!octx)
    return;
  if (octx->p.baseprov) {
    OSSL_PROVIDER_unload(octx->p.baseprov);
    octx->p.baseprov = ((void *)0);
  }
  if (octx->p.provider) {
    OSSL_PROVIDER_unload(octx->p.provider);
    octx->p.provider = ((void *)0);
  }
  OSSL_LIB_CTX_free(octx->p.libctx);
  octx->p.libctx = ((void *)0);
  do {
    Curl_cfree(octx->p.propq);
    (octx->p.propq) = ((void *)0);
  } while (0);
  octx->p.provider_loaded = 0;
}

c_fn static CURLcode ossl_set_provider(struct Curl_easy * data, struct ossl_ctx * octx, const char * iname) {
  char name[129];
  struct Curl_str prov;
  const char * propq = ((void *)0);
  if (!iname) {
    ossl_provider_cleanup(octx);
    return CURLE_OK;
  }
  if (curlx_str_until(&iname, &prov, 128, ':'))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (!curlx_str_single(&iname, ':'))
    propq = iname;
  memcpy(name, ((&prov)->str), ((&prov)->len));
  name[((&prov)->len)] = 0;
  if (!octx->p.libctx) {
    OSSL_LIB_CTX * libctx = OSSL_LIB_CTX_new();
    if (!libctx)
      return CURLE_OUT_OF_MEMORY;
    if (propq) {
      octx->p.propq = Curl_cstrdup(propq);
      if (!octx->p.propq) {
        OSSL_LIB_CTX_free(libctx);
        return CURLE_OUT_OF_MEMORY;
      }
    }
    octx->p.libctx = libctx;
  }
  if (!OSSL_LIB_CTX_load_config(octx->p.libctx, ((void *)0))) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Failed to load default openssl config. Proceeding.");
    } while (0);
  }
  if (OSSL_PROVIDER_available(octx->p.libctx, name)) {
    octx->p.provider_loaded = 1;
    return CURLE_OK;
  }
  octx->p.provider = OSSL_PROVIDER_try_load(octx->p.libctx, name, 1);
  if (!octx->p.provider) {
    char error_buffer[256];
    Curl_failf(data, "Failed to initialize provider: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
    ossl_provider_cleanup(octx);
    return CURLE_SSL_ENGINE_NOTFOUND;
  }
  octx->p.baseprov = OSSL_PROVIDER_try_load(octx->p.libctx, "base", 1);
  if (!octx->p.baseprov) {
    ossl_provider_cleanup(octx);
    Curl_failf(data, "Failed to load base");
    return CURLE_SSL_ENGINE_NOTFOUND;
  } else
    octx->p.provider_loaded = 1;
  return CURLE_OK;
}

c_fn static CURLcode ossl_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool send_shutdown, _Bool * done) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  CURLcode result = CURLE_OK;
  char buf[1024];
  int nread = -1;
  int err;
  size_t i;
  do {
  } while (0);
  if (!octx->ssl || cf->shutdown) {
    *done = 1;
    goto out;
  }
  connssl->io_need = 0;
  *done = 0;
  if (!(SSL_get_shutdown(octx->ssl) & 1)) {
    ERR_clear_error();
    for (i = 0; i < 10; ++i) {
      nread = SSL_read(octx->ssl, buf, (int)(sizeof((buf))));
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown not sent, read -> %d", nread);
      } while (0);
      if (nread <= 0)
        break;
    }
    err = SSL_get_error(octx->ssl, nread);
    if (err == 1 || err == 5) {
      unsigned long sslerr = ERR_get_error();
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown, fatal recv before send: %s (%s), errno %d", SSL_ERROR_to_str(err), (sslerr ? ossl_strerror(sslerr, buf, (sizeof((buf)))) : "no OpenSSL error"), (*__errno_location()));
      } while (0);
      *done = 1;
      goto out;
    }
    if (!nread && err == 6) {
      _Bool input_pending;
      if (!send_shutdown) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "SSL shutdown received, not sending");
        } while (0);
        *done = 1;
        goto out;
      } else
        if (!cf->next->cft->is_alive(cf->next, data, &input_pending)) {
          connssl->peer_closed = 1;
          do {
            if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
              Curl_trc_cf_infof(data, cf, "peer closed connection");
          } while (0);
          *done = 1;
          goto out;
        }
    }
  }
  if (send_shutdown && !(SSL_get_shutdown(octx->ssl) & 1)) {
    int rc;
    ERR_clear_error();
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "send SSL close notify");
    } while (0);
    rc = SSL_shutdown(octx->ssl);
    if (rc == 1) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown finished");
      } while (0);
      *done = 1;
      goto out;
    }
    if (rc < 0) {
      err = SSL_get_error(octx->ssl, rc);
      if (err == 3) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "SSL shutdown still wants to send");
        } while (0);
        connssl->io_need = (1 << 1);
        goto out;
      }
      if (err != 2) {
        unsigned long sslerr = ERR_get_error();
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "SSL shutdown, ignore send error: %s (%s), errno %d", SSL_ERROR_to_str(err), (sslerr ? ossl_strerror(sslerr, buf, (sizeof((buf)))) : "no OpenSSL error"), (*__errno_location()));
        } while (0);
        *done = 1;
        goto out;
      }
    }
  }
  for (i = 0; i < 10; ++i) {
    ERR_clear_error();
    nread = SSL_read(octx->ssl, buf, (int)(sizeof((buf))));
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL shutdown read -> %d", nread);
    } while (0);
    if (nread <= 0)
      break;
  }
  err = SSL_get_error(octx->ssl, nread);
  switch (err) {
  case 6:
    if (SSL_shutdown(octx->ssl) == 1)
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown finished");
      } while (0);
    else
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown not received, but closed");
      } while (0);
  *done = 1;
  break;
  case 0:
  case 2:
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL shutdown sent, want receive");
    } while (0);
  connssl->io_need = (1 << 0);
  break;
  case 3:
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL shutdown send blocked");
    } while (0);
  connssl->io_need = (1 << 1);
  break;
  default:
    {
      unsigned long sslerr = ERR_get_error();
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL shutdown, ignore recv error: '%s', errno %d", (sslerr ? ossl_strerror(sslerr, buf, (sizeof((buf)))) : SSL_ERROR_to_str(err)), (*__errno_location()));
      } while (0);
    }
  *done = 1;
  result = CURLE_OK;
  break;
  }
  out:
  cf->shutdown = (result || *done);
  if (cf->shutdown || (connssl->io_need != 0))
    connssl->input_pending = 0;
  return result;
}

c_fn void Curl_osslctx_cleanup(struct ossl_ctx * octx) {
  do {
  } while (0);
  if (octx->ssl) {
    SSL_free(octx->ssl);
    octx->ssl = ((void *)0);
  }
  if (octx->ssl_ctx) {
    SSL_CTX_free(octx->ssl_ctx);
    octx->ssl_ctx = ((void *)0);
    octx->x509_store_setup = 0;
  }
  if (octx->bio_method) {
    ossl_bio_cf_method_free(octx->bio_method);
    octx->bio_method = ((void *)0);
  }
  if (octx->p.engine) {
    ENGINE_finish(octx->p.engine);
    ENGINE_free(octx->p.engine);
    octx->p.engine = ((void *)0);
  }
  ossl_provider_cleanup(octx);
}

c_fn static void ossl_close(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  (void)data;
  Curl_osslctx_cleanup(octx);
}

c_fn static void ossl_close_all(struct Curl_easy * data) {
  (void)data;
}

c_fn static CURLcode ossl_verifyhost(struct Curl_easy * data, struct connectdata * conn, struct ssl_peer * peer, X509 * server_cert) {
  _Bool matched = 0;
  int target;
  size_t addrlen = 0;
  struct stack_st_GENERAL_NAME * altnames;
  struct in6_addr addr;
  CURLcode result = CURLE_OK;
  size_t hostlen = strlen(peer->origin->hostname);
  (void)conn;
  switch (peer->type) {
  case CURL_SSL_PEER_IPV4:
    if (!curlx_inet_pton(2, peer->origin->hostname, &addr))
      return CURLE_PEER_FAILED_VERIFICATION;
  target = 7;
  addrlen = (sizeof(struct in_addr));
  break;
  case CURL_SSL_PEER_IPV6:
    if (!curlx_inet_pton(10, peer->origin->hostname, &addr))
      return CURLE_PEER_FAILED_VERIFICATION;
  target = 7;
  addrlen = (sizeof(struct in6_addr));
  break;
  case CURL_SSL_PEER_DNS:
    target = 2;
  break;
  default:
    do {
    } while (0);
  Curl_failf(data, "unexpected SSL peer type: %d", (int)peer->type);
  return CURLE_PEER_FAILED_VERIFICATION;
  }
  altnames = X509_get_ext_d2i(server_cert, 85, ((void *)0), ((void *)0));
  if (altnames) {
    int numalts;
    int i;
    numalts = OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(altnames));
    for (i = 0; (i < numalts) && !matched; i++) {
      const GENERAL_NAME * check = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(altnames), (i)));
      if (check->type == target) {
        const char * altptr = (const char *)ASN1_STRING_get0_data(check->d.ia5);
        size_t altlen = ossl_ASN1_STRING_get_length(check->d.ia5);
        switch (target) {
        case 2:
          if (!(const void *)(memchr(altptr, '\x00', altlen)) && Curl_cert_hostcheck(altptr, altlen, peer->origin->hostname, hostlen)) {
            matched = 1;
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "  subjectAltName: \"%s\" matches cert's \"%.*s\"", peer->origin->user_hostname, (int)altlen, altptr);
            } while (0);
          }
        break;
        case 7:
          if ((altlen == addrlen) && !memcmp(altptr, &addr, altlen)) {
            matched = 1;
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "  subjectAltName: \"%s\" matches cert's IP address!", peer->origin->user_hostname);
            } while (0);
          }
        break;
        }
      }
    }
    GENERAL_NAMES_free(altnames);
  }
  if (matched)
    ;
  else {
    const char * tname = (peer->type == CURL_SSL_PEER_DNS) ? "hostname" : (peer->type == CURL_SSL_PEER_IPV4) ? "IPv4 address" : "IPv6 address";
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, " subjectAltName does not match %s %s", tname, peer->origin->user_hostname);
    } while (0);
    Curl_failf(data, "SSL: no alternative certificate subject name matches target %s '%s'", tname, peer->origin->user_hostname);
    result = CURLE_PEER_FAILED_VERIFICATION;
  }
  return result;
}

c_fn static CURLcode verifystatus(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx) {
  int i;
  int ocsp_status;
  unsigned char * status;
  const unsigned char * p;
  CURLcode result = CURLE_OK;
  OCSP_RESPONSE * rsp = ((void *)0);
  OCSP_BASICRESP * br = ((void *)0);
  X509_STORE * st = ((void *)0);
  struct stack_st_X509 * ch = ((void *)0);
  X509 * cert;
  OCSP_CERTID * id = ((void *)0);
  int cert_status;
  int crl_reason;
  ASN1_GENERALIZEDTIME * rev;
  ASN1_GENERALIZEDTIME * thisupd;
  ASN1_GENERALIZEDTIME * nextupd;
  int ret;
  long len;
  (void)cf;
  do {
  } while (0);
  len = (long)SSL_ctrl(octx->ssl, 70, 0, &status);
  if (!status) {
    Curl_failf(data, "No OCSP response received");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  p = status;
  rsp = d2i_OCSP_RESPONSE(((void *)0), &p, len);
  if (!rsp) {
    Curl_failf(data, "Invalid OCSP response");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  ocsp_status = OCSP_response_status(rsp);
  if (ocsp_status != 0) {
    Curl_failf(data, "Invalid OCSP response status: %s (%d)", OCSP_response_status_str(ocsp_status), ocsp_status);
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  br = OCSP_response_get1_basic(rsp);
  if (!br) {
    Curl_failf(data, "Invalid OCSP response");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  ch = SSL_get0_verified_chain(octx->ssl);
  if (!ch) {
    Curl_failf(data, "Could not get peer certificate chain");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  st = SSL_CTX_get_cert_store(octx->ssl_ctx);
  if (OCSP_basic_verify(br, ch, st, 0) <= 0) {
    Curl_failf(data, "OCSP response verification failed");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  cert = SSL_get1_peer_certificate(octx->ssl);
  if (!cert) {
    Curl_failf(data, "Error getting peer certificate");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  for (i = 0; i < (int)OPENSSL_sk_num(ossl_check_const_X509_sk_type(ch)); i++) {
    X509 * issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ch), ((numcert_t)i)));
    if (X509_check_issued(issuer, cert) == 0) {
      id = OCSP_cert_to_id(EVP_sha1(), cert, issuer);
      break;
    }
  }
  X509_free(cert);
  if (!id) {
    Curl_failf(data, "Error computing OCSP ID");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  ret = OCSP_resp_find_status(br, id, &cert_status, &crl_reason, &rev, &thisupd, &nextupd);
  OCSP_CERTID_free(id);
  if (ret != 1) {
    Curl_failf(data, "Could not find certificate ID in OCSP response");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  if (!OCSP_check_validity(thisupd, nextupd, 300L, 345600)) {
    Curl_failf(data, "OCSP response has expired");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto end;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "SSL certificate status: %s (%d)", OCSP_cert_status_str(cert_status), cert_status);
  } while (0);
  switch (cert_status) {
  case 0:
    break;
  case 1:
    result = CURLE_SSL_INVALIDCERTSTATUS;
  Curl_failf(data, "SSL certificate revocation reason: %s (%d)", OCSP_crl_reason_str(crl_reason), crl_reason);
  goto end;
  case 2:
  default:
    result = CURLE_SSL_INVALIDCERTSTATUS;
  goto end;
  }
  end:
  if (br)
    OCSP_BASICRESP_free(br);
  OCSP_RESPONSE_free(rsp);
  return result;
}

c_fn static const char * ssl_msg_type(int ssl_ver, int msg) {
  if (ssl_ver == 3) {
    switch (msg) {
    case 0:
      return "Hello request";
    case 1:
      return "Client hello";
    case 2:
      return "Server hello";
    case 4:
      return "Newsession Ticket";
    case 11:
      return "Certificate";
    case 12:
      return "Server key exchange";
    case 16:
      return "Client key exchange";
    case 13:
      return "Request CERT";
    case 14:
      return "Server finished";
    case 15:
      return "CERT verify";
    case 20:
      return "Finished";
    case 22:
      return "Certificate Status";
    case 8:
      return "Encrypted Extensions";
    case 23:
      return "Supplemental data";
    case 5:
      return "End of early data";
    case 24:
      return "Key update";
    case 67:
      return "Next protocol";
    case 254:
      return "Message hash";
    }
  }
  return "Unknown";
}

c_fn static const char * tls_rt_type(int type) {
  switch (type) {
  case 256:
    return "TLS header";
  case 20:
    return "TLS change cipher";
  case 21:
    return "TLS alert";
  case 22:
    return "TLS handshake";
  case 23:
    return "TLS app data";
  default:
    return "TLS Unknown";
  }
}

c_fn static void ossl_trace(int direction, int ssl_ver, int content_type, const void * buf, size_t len, SSL * ssl, void * userp) {
  const char * verstr;
  struct Curl_cfilter * cf = userp;
  struct Curl_easy * data = ((void *)0);
  char unknown[32];
  if (!cf)
    return;
  data = ((cf) ? (((struct ssl_connect_data *)(cf)->ctx)->call_data.data) : ((void *)0));
  if (!data || !data->set.fdebug || (direction && direction != 1))
    return;
  switch (ssl_ver) {
  case 768:
    verstr = "SSLv3";
  break;
  case 769:
    verstr = "TLSv1.0";
  break;
  case 770:
    verstr = "TLSv1.1";
  break;
  case 771:
    verstr = "TLSv1.2";
  break;
  case 772:
    verstr = "TLSv1.3";
  break;
  default:
    curl_msnprintf(unknown, (sizeof((unknown))), "(%x)", (unsigned int)ssl_ver);
  verstr = unknown;
  break;
  }
  if (ssl_ver && content_type != 256 && content_type != 257) {
    const char * msg_name = "Truncated message";
    const char * tls_rt_name;
    char ssl_buf[1024];
    int msg_type = 0;
    int txt_len;
    ssl_ver >>= 8;
    if (ssl_ver == 3 && content_type)
      tls_rt_name = tls_rt_type(content_type);
    else
      tls_rt_name = "";
    if (content_type == 20) {
      if (len) {
        msg_type = *(const unsigned char *)buf;
        msg_name = "Change cipher spec";
      }
    } else
      if (content_type == 21) {
        if (len >= 2) {
          msg_type = (((const unsigned char *)buf)[0] << 8) + ((const unsigned char *)buf)[1];
          msg_name = SSL_alert_desc_string_long(msg_type);
        }
      } else
        if (len) {
          msg_type = *(const unsigned char *)buf;
          msg_name = ssl_msg_type(ssl_ver, msg_type);
        }
    txt_len = curl_msnprintf(ssl_buf, (sizeof((ssl_buf))), "%s (%s), %s, %s (%d):\x0a", verstr, direction ? "OUT" : "IN", tls_rt_name, msg_name, msg_type);
    Curl_debug(data, CURLINFO_TEXT, ssl_buf, (size_t)txt_len);
  }
  Curl_debug(data, (direction == 1) ? CURLINFO_SSL_DATA_OUT : CURLINFO_SSL_DATA_IN, (const char *)buf, len);
  (void)ssl;
}

c_fn static CURLcode ossl_set_ssl_version_min_max(struct Curl_cfilter * cf, SSL_CTX * ctx, unsigned int ssl_version_min) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  long curl_ssl_version_min = (long)ssl_version_min;
  long curl_ssl_version_max;
  long ossl_ssl_version_min = 0;
  long ossl_ssl_version_max = 0;
  do {
  } while (0);
  switch (curl_ssl_version_min) {
  case 1L:
  case 4L:
    ossl_ssl_version_min = 769;
  break;
  case 5L:
    ossl_ssl_version_min = 770;
  break;
  case 6L:
    ossl_ssl_version_min = 771;
  break;
  case 7L:
    ossl_ssl_version_min = 772;
  break;
  }
  curl_ssl_version_max = (long)conn_config->version_max;
  switch (curl_ssl_version_max) {
  case (4L << 16):
    ossl_ssl_version_max = 769;
  break;
  case (5L << 16):
    ossl_ssl_version_max = 770;
  break;
  case (6L << 16):
    ossl_ssl_version_max = 771;
  break;
  case (7L << 16):
    ossl_ssl_version_max = 772;
  break;
  case 0L:
  case (1L << 16):
  default:
    ossl_ssl_version_max = 0;
  break;
  }
  if (!SSL_CTX_ctrl(ctx, 123, ossl_ssl_version_min, ((void *)0)) || !SSL_CTX_ctrl(ctx, 124, ossl_ssl_version_max, ((void *)0)))
    return CURLE_SSL_CONNECT_ERROR;
  return CURLE_OK;
}

c_fn CURLcode Curl_ossl_add_session(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, const char * ssl_peer_key, SSL_SESSION * session, const char * alpn, unsigned char * quic_tp, size_t quic_tp_len, struct Curl_ssl_session * * psession) {
  struct Curl_ssl_session * sc_session = ((void *)0);
  struct Curl_ssl_session * sc_dup = ((void *)0);
  unsigned char * der_session_buf = ((void *)0);
  unsigned char * qtp_clone = ((void *)0);
  CURLcode result = CURLE_OK;
  if (psession)
    *psession = ((void *)0);
  if (!cf || !data)
    goto out;
  if (Curl_ssl_scache_use(cf, data)) {
    size_t der_session_size;
    unsigned char * der_session_ptr;
    size_t earlydata_max = 0;
    int ietf_tls_id = SSL_version(octx->ssl);
    der_session_size = i2d_SSL_SESSION(session, ((void *)0));
    if (der_session_size == 0) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
    der_session_buf = der_session_ptr = Curl_cmalloc(der_session_size);
    if (!der_session_buf) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
    der_session_size = i2d_SSL_SESSION(session, &der_session_ptr);
    if (der_session_size == 0) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
    earlydata_max = SSL_SESSION_get_max_early_data(session);
    if (quic_tp && quic_tp_len) {
      qtp_clone = curlx_memdup0((const char *)quic_tp, quic_tp_len);
      if (!qtp_clone) {
        result = CURLE_OUT_OF_MEMORY;
        goto out;
      }
    }
    result = Curl_ssl_session_create2(der_session_buf, der_session_size, ietf_tls_id, alpn, (curl_off_t)time(((void *)0)) + SSL_SESSION_get_timeout(session), earlydata_max, qtp_clone, quic_tp_len, &sc_session);
    der_session_buf = ((void *)0);
    if (!result && psession && ((cf)->chain->conn->scheme->family == (1L << 2))) {
      result = Curl_ssl_session_dup(sc_session, &sc_dup);
    }
    if (!result) {
      result = Curl_ssl_scache_put(cf, data, ssl_peer_key, sc_session);
      sc_session = ((void *)0);
    }
  }
  out:
  Curl_cfree(der_session_buf);
  if (!result && psession) {
    *psession = sc_dup;
    sc_dup = ((void *)0);
  }
  Curl_ssl_session_destroy(sc_session);
  Curl_ssl_session_destroy(sc_dup);
  return result;
}

c_fn static int ossl_new_session_cb(SSL * ssl, SSL_SESSION * ssl_sessionid) {
  struct Curl_cfilter * cf = (struct Curl_cfilter *)(SSL_get_ex_data(ssl, 0));
  if (cf) {
    struct Curl_easy * data = ((cf) ? (((struct ssl_connect_data *)(cf)->ctx)->call_data.data) : ((void *)0));
    struct ssl_connect_data * connssl = cf->ctx;
    struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
    struct Curl_ssl_session * session = ((void *)0);
    Curl_ossl_add_session(cf, data, octx, connssl->peer.scache_key, ssl_sessionid, connssl->negotiated.alpn, ((void *)0), 0, &session);
    if (session) {
      Curl_ssl_session_destroy(connssl->session);
      connssl->session = session;
    }
  }
  return 0;
}

c_fn static CURLcode load_cacert_from_memory(X509_STORE * store, const struct curl_blob * ca_info_blob) {
  BIO * cbio = ((void *)0);
  struct stack_st_X509_INFO * inf = ((void *)0);
  int i;
  int count = 0;
  X509_INFO * itmp = ((void *)0);
  if (ca_info_blob->len > (size_t)2147483647)
    return CURLE_SSL_CACERT_BADFILE;
  cbio = BIO_new_mem_buf(ca_info_blob->data, (int)ca_info_blob->len);
  if (!cbio)
    return CURLE_OUT_OF_MEMORY;
  inf = PEM_X509_INFO_read_bio(cbio, ((void *)0), ((void *)0), ((void *)0));
  if (!inf) {
    BIO_free(cbio);
    return CURLE_SSL_CACERT_BADFILE;
  }
  for (i = 0; i < (int)OPENSSL_sk_num(ossl_check_const_X509_INFO_sk_type(inf)); ++i) {
    itmp = ((X509_INFO *)OPENSSL_sk_value(ossl_check_const_X509_INFO_sk_type(inf), ((numcert_t)i)));
    if (itmp->x509) {
      if (X509_STORE_add_cert(store, itmp->x509)) {
        ++count;
      } else {
        count = 0;
        break;
      }
    }
    if (itmp->crl) {
      if (X509_STORE_add_crl(store, itmp->crl)) {
        ++count;
      } else {
        count = 0;
        break;
      }
    }
  }
  OPENSSL_sk_pop_free(ossl_check_X509_INFO_sk_type(inf), ossl_check_X509_INFO_freefunc_type(X509_INFO_free));
  BIO_free(cbio);
  return (count > 0) ? CURLE_OK : CURLE_SSL_CACERT_BADFILE;
}

c_fn static CURLcode ossl_load_trust_anchors(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, X509_STORE * store) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  CURLcode result = CURLE_OK;
  const char *const ssl_cafile = (conn_config->ca_info_blob ? ((void *)0) : conn_config->CAfile);
  const char *const ssl_capath = conn_config->CApath;
  _Bool have_native_check = 0;
  octx->store_is_empty = 1;
  if (conn_config->native_ca_store) {
  }
  if (conn_config->ca_info_blob) {
    result = load_cacert_from_memory(store, conn_config->ca_info_blob);
    if (result) {
      Curl_failf(data, "error adding trust anchors from certificate blob: %d", (int)result);
      return result;
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "  CA Blob from configuration");
    } while (0);
    octx->store_is_empty = 0;
  }
  if (ssl_cafile || ssl_capath) {
    if (ssl_cafile) {
      if (!X509_STORE_load_file(store, ssl_cafile)) {
        if (octx->store_is_empty && !have_native_check) {
          Curl_failf(data, "error adding trust anchors from file: %s", ssl_cafile);
          return CURLE_SSL_CACERT_BADFILE;
        } else
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "error setting certificate file, continuing anyway");
          } while (0);
      }
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "  CAfile: %s", ssl_cafile);
      } while (0);
      octx->store_is_empty = 0;
    }
    if (ssl_capath) {
      if (!X509_STORE_load_path(store, ssl_capath)) {
        if (octx->store_is_empty && !have_native_check) {
          Curl_failf(data, "error adding trust anchors from path: %s", ssl_capath);
          return CURLE_SSL_CACERT_BADFILE;
        } else
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "error setting certificate path, continuing anyway");
          } while (0);
      }
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "  CApath: %s", ssl_capath);
      } while (0);
      octx->store_is_empty = 0;
    }
  }
  if (octx->store_is_empty && !have_native_check)
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "  no trust anchors configured");
    } while (0);
  return result;
}

c_fn static CURLcode ossl_populate_x509_store(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, X509_STORE * store) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  CURLcode result = CURLE_OK;
  X509_LOOKUP * lookup = ((void *)0);
  const char *const ssl_crlfile = conn_config->CRLfile;
  unsigned long x509flags = 0;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "configuring OpenSSL's x509 trust store");
  } while (0);
  if (!store)
    return CURLE_OUT_OF_MEMORY;
  if (!conn_config->verifypeer) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "SSL Trust: peer verification disabled");
    } while (0);
    return CURLE_OK;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "SSL Trust Anchors:");
  } while (0);
  result = ossl_load_trust_anchors(cf, data, octx, store);
  if (result)
    return result;
  if (ssl_crlfile) {
    lookup = X509_STORE_add_lookup(store, X509_LOOKUP_file());
    if (!lookup || (!X509_load_crl_file(lookup, ssl_crlfile, 1))) {
      Curl_failf(data, "error loading CRL file: %s", ssl_crlfile);
      return CURLE_SSL_CRL_BADFILE;
    }
    x509flags = 4 | 8;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, " CRLfile: %s", ssl_crlfile);
    } while (0);
  }
  x509flags |= 32768;
  if (!conn_config->no_partialchain && !ssl_crlfile) {
    x509flags |= 524288;
  }
  (void)X509_STORE_set_flags(store, x509flags);
  return result;
}

c_struct ossl_x509_share {
  char * CAfile;
  char * CApath;
  X509_STORE * store;
  struct curltime time;
  curl_bit store_is_empty : 1;
  curl_bit no_partialchain : 1;
};

c_fn static void oss_x509_share_free(const void * key, size_t key_len, void * p) {
  struct ossl_x509_share * share = p;
  do {
  } while (0);
  do {
  } while (0);
  (void)key;
  (void)key_len;
  if (share->store) {
    X509_STORE_free(share->store);
  }
  Curl_cfree(share->CAfile);
  Curl_cfree(share->CApath);
  Curl_cfree(share);
}

c_fn static _Bool ossl_cached_x509_store_expired(struct Curl_easy * data, const struct ossl_x509_share * mb) {
  if (data->set.ssl_ca_cache_timeout < 0)
    return 0;
  else {
    timediff_t elapsed_ms = curlx_ptimediff_ms(Curl_pgrs_now(data), &mb->time);
    timediff_t timeout_ms = data->set.ssl_ca_cache_timeout * (timediff_t)1000;
    return elapsed_ms >= timeout_ms;
  }
}

c_fn static _Bool ossl_cached_x509_store_different(struct Curl_cfilter * cf, const struct Curl_easy * data, const struct ossl_x509_share * mb) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  (void)data;
  if (mb->no_partialchain != conn_config->no_partialchain)
    return 1;
  if (!mb->CAfile || !conn_config->CAfile) {
    if (mb->CAfile != conn_config->CAfile)
      return 1;
  } else
    if (strcmp(mb->CAfile, conn_config->CAfile))
      return 1;
  if (!mb->CApath || !conn_config->CApath) {
    if (mb->CApath != conn_config->CApath)
      return 1;
  } else
    if (strcmp(mb->CApath, conn_config->CApath))
      return 1;
  return 0;
}

c_fn static X509_STORE * ossl_get_cached_x509_store(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * pempty) {
  struct Curl_multi * multi = data->multi;
  struct ossl_x509_share * share;
  X509_STORE * store = ((void *)0);
  do {
  } while (0);
  *pempty = 1;
  share = multi ? Curl_hash_pick(&multi->proto_hash, "tls:ossl:x509:share", ((sizeof(("tls:ossl:x509:share"))) - 1)) : ((void *)0);
  if (share && share->store && !ossl_cached_x509_store_expired(data, share) && !ossl_cached_x509_store_different(cf, data, share)) {
    store = share->store;
    *pempty = (_Bool)share->store_is_empty;
  }
  return store;
}

c_fn static void ossl_set_cached_x509_store(struct Curl_cfilter * cf, struct Curl_easy * data, X509_STORE * store, _Bool is_empty) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  struct Curl_multi * multi = data->multi;
  struct ossl_x509_share * share;
  do {
  } while (0);
  if (!multi)
    return;
  share = Curl_hash_pick(&multi->proto_hash, "tls:ossl:x509:share", ((sizeof(("tls:ossl:x509:share"))) - 1));
  if (!share) {
    share = Curl_ccalloc(1, (sizeof((*share))));
    if (!share)
      return;
    if (!Curl_hash_add2(&multi->proto_hash, "tls:ossl:x509:share", ((sizeof(("tls:ossl:x509:share"))) - 1), share, oss_x509_share_free)) {
      Curl_cfree(share);
      return;
    }
  }
  if (X509_STORE_up_ref(store)) {
    char * CAfile = ((void *)0);
    char * CApath = ((void *)0);
    if (conn_config->CAfile) {
      CAfile = Curl_cstrdup(conn_config->CAfile);
      if (!CAfile) {
        X509_STORE_free(store);
        return;
      }
    }
    if (conn_config->CApath) {
      CApath = Curl_cstrdup(conn_config->CApath);
      if (!CApath) {
        Curl_cfree(CAfile);
        X509_STORE_free(store);
        return;
      }
    }
    if (share->store) {
      X509_STORE_free(share->store);
      Curl_cfree(share->CAfile);
      Curl_cfree(share->CApath);
    }
    share->time = *Curl_pgrs_now(data);
    share->store = store;
    share->store_is_empty = is_empty;
    share->CAfile = CAfile;
    share->CApath = CApath;
    share->no_partialchain = conn_config->no_partialchain;
  }
}

c_fn CURLcode Curl_ssl_setup_x509_store(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  CURLcode result = CURLE_OK;
  X509_STORE * cached_store;
  _Bool cache_criteria_met;
  _Bool is_empty;
  cache_criteria_met = (data->set.ssl_ca_cache_timeout != 0) && conn_config->verifypeer && !conn_config->ca_info_blob && !conn_config->CRLfile && !conn_config->native_ca_store && !(octx)->p.libctx;
  ERR_set_mark();
  cached_store = ossl_get_cached_x509_store(cf, data, &is_empty);
  if (cached_store && cache_criteria_met && X509_STORE_up_ref(cached_store)) {
    SSL_CTX_set_cert_store(octx->ssl_ctx, cached_store);
    octx->store_is_empty = is_empty;
  } else {
    X509_STORE * store = SSL_CTX_get_cert_store(octx->ssl_ctx);
    result = ossl_populate_x509_store(cf, data, octx, store);
    if (result == CURLE_OK && cache_criteria_met) {
      ossl_set_cached_x509_store(cf, data, store, (_Bool)octx->store_is_empty);
    }
  }
  ERR_pop_to_mark();
  return result;
}

c_fn static _Bool ossl_apply_session(struct ossl_ctx * octx, struct Curl_cfilter * cf, struct Curl_easy * data, struct alpn_spec * alpns, Curl_ossl_init_session_reuse_cb * sess_reuse_cb, struct Curl_ssl_session * scs) {
  struct ssl_filter_config * conn_cfg = Curl_ssl_cf_get_filter_config(cf);
  const unsigned char * der_sessionid = scs->sdata;
  size_t der_sessionid_size = scs->sdata_len;
  SSL_SESSION * ssl_session = ((void *)0);
  ssl_session = d2i_SSL_SESSION(((void *)0), &der_sessionid, (long)der_sessionid_size);
  if (ssl_session) {
    if (!SSL_set_session(octx->ssl, ssl_session)) {
      char error_buffer[256];
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "SSL: SSL_set_session not accepted, continuing without: %s", ossl_strerror(ERR_get_error(), error_buffer, (sizeof((error_buffer)))));
      } while (0);
    } else {
      if (conn_cfg->verifypeer && (SSL_get_verify_result(octx->ssl) != 0)) {
        SSL_set_session(octx->ssl, ((void *)0));
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "SSL session not peer verified, not reusing");
        } while (0);
      } else {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "SSL reusing session with ALPN '%s'", scs->alpn ? scs->alpn : "-");
        } while (0);
        octx->reused_session = 1;
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "SSL verify result: %lx", (unsigned long)SSL_get_verify_result(octx->ssl));
        } while (0);
        if (conn_cfg->earlydata && scs->alpn && SSL_SESSION_get_max_early_data(ssl_session) && !(cf)->chain->conn->bits.connect_only && (SSL_version(octx->ssl) == 772)) {
          _Bool do_early_data = 0;
          if (sess_reuse_cb)
            (void)sess_reuse_cb(cf, data, alpns, scs, &do_early_data);
          if (do_early_data) {
            Curl_alpn_restrict_to(alpns, scs->alpn);
          }
        }
      }
    }
    SSL_SESSION_free(ssl_session);
  } else {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "SSL session not accepted by OpenSSL, continuing without");
    } while (0);
  }
  return (_Bool)octx->reused_session;
}

c_fn static CURLcode ossl_init_session_and_alpns(struct ossl_ctx * octx, struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_peer * peer, const struct alpn_spec * alpns_requested, Curl_ossl_init_session_reuse_cb * sess_reuse_cb) {
  struct ssl_filter_config * conn_cfg = Curl_ssl_cf_get_filter_config(cf);
  struct alpn_spec alpns;
  CURLcode result;
  Curl_alpn_copy(&alpns, alpns_requested);
  octx->reused_session = 0;
  if (!(_Bool)(cf)->chain->primary && !(cf->cft->flags & (1 << 3))) {
    struct Curl_ssl_session * scs = Curl_ssl_get_primary_session(data, cf->cft);
    if (scs) {
      if (ossl_apply_session(octx, cf, data, &alpns, sess_reuse_cb, scs))
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "applied SSL session from control connection");
        } while (0);
    }
  }
  if (!octx->reused_session && Curl_ssl_scache_use(cf, data) && !conn_cfg->verifystatus) {
    struct Curl_ssl_session * scs = ((void *)0);
    result = Curl_ssl_scache_take(cf, data, peer->scache_key, &scs);
    if (!result && scs && scs->sdata && scs->sdata_len) {
      (void)ossl_apply_session(octx, cf, data, &alpns, sess_reuse_cb, scs);
    }
    Curl_ssl_scache_return(cf, data, peer->scache_key, scs);
  }
  if (alpns.count) {
    struct alpn_proto_buf proto;
    memset(&proto, 0, (sizeof((proto))));
    result = Curl_alpn_to_proto_buf(&proto, &alpns);
    if (result) {
      Curl_failf(data, "Error determining ALPN");
      return CURLE_SSL_CONNECT_ERROR;
    }
    if (SSL_set_alpn_protos(octx->ssl, proto.data, proto.len)) {
      Curl_failf(data, "Error setting ALPN");
      return CURLE_SSL_CONNECT_ERROR;
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode ossl_init_ssl(struct ossl_ctx * octx, struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_peer * peer, const struct alpn_spec * alpns_requested, void * ssl_user_data, Curl_ossl_init_session_reuse_cb * sess_reuse_cb) {
  if (octx->ssl)
    SSL_free(octx->ssl);
  octx->ssl = SSL_new(octx->ssl_ctx);
  if (!octx->ssl) {
    Curl_failf(data, "SSL: could not create a context (handle)");
    return CURLE_OUT_OF_MEMORY;
  }
  (SSL_set_ex_data(octx->ssl, 0, (char *)(ssl_user_data)));
  if (Curl_ssl_cf_get_filter_config(cf)->verifystatus)
    SSL_ctrl(octx->ssl, 65, 1, ((void *)0));
  SSL_set_connect_state(octx->ssl);
  if (peer->sni) {
    if (!SSL_ctrl(octx->ssl, 55, 0, (void *)peer->sni)) {
      Curl_failf(data, "Failed set SNI");
      return CURLE_SSL_CONNECT_ERROR;
    }
  }
  return ossl_init_session_and_alpns(octx, cf, data, peer, alpns_requested, sess_reuse_cb);
}

c_fn static CURLcode ossl_init_method(struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_peer * peer, const SSL_METHOD * * pmethod, unsigned int * pssl_version_min) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  *pmethod = ((void *)0);
  *pssl_version_min = conn_config->version;
  do {
  } while (0);
  switch (peer->transport) {
  case 3:
    switch (*pssl_version_min) {
    case 1L:
    case 4L:
    case 5L:
    case 6L:
    case 7L:
      *pmethod = TLS_client_method();
    break;
    case 2L:
      Curl_failf(data, "No SSLv2 support");
    return CURLE_NOT_BUILT_IN;
    case 3L:
      Curl_failf(data, "No SSLv3 support");
    return CURLE_NOT_BUILT_IN;
    default:
      Curl_failf(data, "Unrecognized parameter passed via CURLOPT_SSLVERSION");
    return CURLE_SSL_CONNECT_ERROR;
    }
  break;
  case 5:
    *pssl_version_min = 7L;
  if (conn_config->version_max && (conn_config->version_max != (1L << 16)) && (conn_config->version_max != (7L << 16))) {
    Curl_failf(data, "QUIC needs at least TLS version 1.3");
    return CURLE_SSL_CONNECT_ERROR;
  }
  *pmethod = TLS_method();
  break;
  default:
    Curl_failf(data, "unsupported transport %d in SSL init", peer->transport);
  return CURLE_SSL_CONNECT_ERROR;
  }
  return *pmethod ? CURLE_OK : CURLE_SSL_CONNECT_ERROR;
}

c_fn CURLcode Curl_ossl_ctx_init(struct ossl_ctx * octx, struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_peer * peer, const struct alpn_spec * alpns_requested, Curl_ossl_ctx_setup_cb * cb_setup, void * cb_user_data, Curl_ossl_new_session_cb * cb_new_session, void * ssl_user_data, Curl_ossl_init_session_reuse_cb * sess_reuse_cb) {
  CURLcode result = CURLE_OK;
  const char * ciphers;
  const SSL_METHOD * req_method = ((void *)0);
  ctx_option_t ctx_options = 0;
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  struct ssl_easy_config * ssl_config = Curl_ssl_cf_get_easy_config(cf, data);
  char *const ssl_cert = conn_config->clientcert;
  const struct curl_blob * ssl_cert_blob = conn_config->cert_blob;
  const char *const ssl_cert_type = conn_config->cert_type;
  unsigned int ssl_version_min = 0L;
  char error_buffer[256];
  result = ossl_seed(data);
  if (!result) {
    if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SSL_ENGINE)))
      result = ossl_set_engine(data, octx, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SSL_ENGINE)));
    if (!result && data->set.engine_default)
      result = ossl_set_engine_default(data, octx);
  }
  if (!result) {
    ssl_config->certverifyresult = !0;
    result = ossl_init_method(cf, data, peer, &req_method, &ssl_version_min);
  }
  if (result)
    return result;
  do {
  } while (0);
  do {
  } while (0);
  octx->ssl_ctx = octx->p.libctx ? SSL_CTX_new_ex(octx->p.libctx, octx->p.propq, req_method) : SSL_CTX_new(req_method);
  if (!octx->ssl_ctx) {
    Curl_failf(data, "SSL: could not create a context: %s", ossl_strerror(ERR_peek_error(), error_buffer, (sizeof((error_buffer)))));
    return CURLE_OUT_OF_MEMORY;
  }
  if (cb_setup) {
    result = cb_setup(cf, data, cb_user_data);
    if (result)
      return result;
  }
  if (data->set.fdebug && data->set.verbose && (peer->transport != 5)) {
    SSL_CTX_set_msg_callback(octx->ssl_ctx, ossl_trace);
    SSL_CTX_ctrl((octx->ssl_ctx), 16, 0, (cf));
  }
  ctx_options = (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)4) | ((uint64_t)1 << (uint64_t)6)) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)17);
  ctx_options &= ~(ctx_option_t)0;
  if (!conn_config->enable_beast)
    ctx_options &= ~(ctx_option_t)((uint64_t)1 << (uint64_t)11);
  do {
  } while (0);
  switch (ssl_version_min) {
  case 2L:
  case 3L:
    return CURLE_NOT_BUILT_IN;
  case 1L:
  case 4L:
  case 5L:
  case 6L:
  case 7L:
    ctx_options |= 0;
  ctx_options |= ((uint64_t)1 << (uint64_t)25);
  result = ossl_set_ssl_version_min_max(cf, octx->ssl_ctx, ssl_version_min);
  if (result)
    return result;
  break;
  default:
    Curl_failf(data, "Unrecognized parameter passed via CURLOPT_SSLVERSION");
  return CURLE_SSL_CONNECT_ERROR;
  }
  SSL_CTX_set_options(octx->ssl_ctx, ctx_options);
  SSL_CTX_ctrl(octx->ssl_ctx, 41, 1, ((void *)0));
  SSL_CTX_set_default_read_buffer_len(octx->ssl_ctx, 16414 * 4);
  SSL_CTX_ctrl((octx->ssl_ctx), 33, (2U), ((void *)0));
  SSL_CTX_ctrl((octx->ssl_ctx), 78, (4U), ((void *)0));
  ciphers = conn_config->cipher_list;
  if (!ciphers && (peer->transport != 5))
    ciphers = ((void *)0);
  if (ciphers && (ssl_version_min < 7L)) {
    if (!SSL_CTX_set_cipher_list(octx->ssl_ctx, ciphers)) {
      Curl_failf(data, "failed setting cipher list: %s", ciphers);
      return CURLE_SSL_CIPHER;
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Cipher selection: %s", ciphers);
    } while (0);
  }
  {
    const char * ciphers13 = conn_config->cipher_list13;
    if (ciphers13 && (!conn_config->version_max || (conn_config->version_max == (1L << 16)) || (conn_config->version_max >= (7L << 16)))) {
      if (!SSL_CTX_set_ciphersuites(octx->ssl_ctx, ciphers13)) {
        Curl_failf(data, "failed setting TLS 1.3 cipher suite: %s", ciphers13);
        return CURLE_SSL_CIPHER;
      }
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "TLS 1.3 cipher selection: %s", ciphers13);
      } while (0);
    }
  }
  if (ssl_cert || ssl_cert_blob || ssl_cert_type) {
    result = client_cert(data, octx, ssl_cert, ssl_cert_blob, ssl_cert_type, conn_config->key, conn_config->key_blob, conn_config->key_type, conn_config->key_passwd);
    if (result)
      return result;
  }
  SSL_CTX_set_post_handshake_auth(octx->ssl_ctx, 1);
  {
    const char * curves = conn_config->curves;
    if (curves) {
      if (!SSL_CTX_ctrl(octx->ssl_ctx, 92, 0, (char *)((char *)((void *)(uintptr_t)(const void *)(curves))))) {
        Curl_failf(data, "failed setting curves list: '%s'", curves);
        return CURLE_SSL_CIPHER;
      }
    }
  }
  {
    const char * signature_algorithms = conn_config->signature_algorithms;
    if (signature_algorithms) {
      if (!SSL_CTX_ctrl(octx->ssl_ctx, 98, 0, (char *)((char *)((void *)(uintptr_t)(const void *)(signature_algorithms))))) {
        Curl_failf(data, "failed setting signature algorithms: '%s'", signature_algorithms);
        return CURLE_SSL_CIPHER;
      }
    }
  }
  {
    int (*verify_cb)(int, X509_STORE_CTX *) = ((void *)0);
    int verify_mode = conn_config->verifypeer ? 1 : 0;
    SSL_CTX_set_verify(octx->ssl_ctx, verify_mode, verify_cb);
  }
  if (Curl_tls_keylog_enabled()) {
    SSL_CTX_set_keylog_callback(octx->ssl_ctx, ossl_keylog_callback);
  }
  if (cb_new_session) {
    SSL_CTX_ctrl(octx->ssl_ctx, 44, 1 | (256 | 512), ((void *)0));
    SSL_CTX_sess_set_new_cb(octx->ssl_ctx, cb_new_session);
  }
  if (data->set.ssl_fsslctx) {
    struct Curl_mapi_guard guard;
    if (!octx->x509_store_setup) {
      result = Curl_ssl_setup_x509_store(cf, data, octx);
      if (result)
        return result;
      octx->x509_store_setup = 1;
    }
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fsslctx);
    result = (*data->set.ssl_fsslctx)(data, octx->ssl_ctx, data->set.ssl_fsslctxp);
    Curl_cbapi_leave(&guard);
    if (result) {
      Curl_failf(data, "error signaled by SSL ctx callback");
      return result;
    }
  }
  return ossl_init_ssl(octx, cf, data, peer, alpns_requested, ssl_user_data, sess_reuse_cb);
}

c_fn static CURLcode ossl_on_session_reuse(struct Curl_cfilter * cf, struct Curl_easy * data, struct alpn_spec * alpns, struct Curl_ssl_session * scs, _Bool * do_early_data) {
  struct ssl_connect_data * connssl = cf->ctx;
  connssl->earlydata_max = scs->earlydata_max;
  return Curl_on_session_reuse(cf, data, alpns, scs, do_early_data, connssl->earlydata_max);
}

c_fn void Curl_ossl_report_handshake(struct Curl_easy * data, struct ossl_ctx * octx) {
  if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1)))) {
    int psigtype_nid = 0;
    const char * negotiated_group_name = ((void *)0);
    SSL_get_peer_signature_type_nid(octx->ssl, &psigtype_nid);
    negotiated_group_name = SSL_get0_group_name(octx->ssl);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "SSL connection using %s / %s / %s / %s", SSL_get_version(octx->ssl), SSL_CIPHER_get_name(SSL_get_current_cipher(octx->ssl)), negotiated_group_name ? negotiated_group_name : "[blank]", OBJ_nid2sn(psigtype_nid));
    } while (0);
  }
}

c_fn static CURLcode ossl_connect_step1(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  BIO * bio;
  CURLcode result;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  result = Curl_ossl_ctx_init(octx, cf, data, &connssl->peer, connssl->alpn, ((void *)0), ((void *)0), ossl_new_session_cb, cf, ossl_on_session_reuse);
  if (result)
    return result;
  octx->bio_method = ossl_bio_cf_method_create();
  if (!octx->bio_method)
    return CURLE_OUT_OF_MEMORY;
  bio = BIO_new(octx->bio_method);
  if (!bio)
    return CURLE_OUT_OF_MEMORY;
  BIO_set_data(bio, cf);
  BIO_up_ref(bio);
  SSL_set0_rbio(octx->ssl, bio);
  SSL_set0_wbio(octx->ssl, bio);
  if (connssl->alpn && (connssl->state != ssl_connection_deferred)) {
    struct alpn_proto_buf proto;
    memset(&proto, 0, (sizeof((proto))));
    Curl_alpn_to_proto_str(&proto, connssl->alpn);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "ALPN: curl offers %s", proto.data);
    } while (0);
  }
  connssl->connecting_state = ssl_connect_2;
  return CURLE_OK;
}

c_fn static CURLcode ossl_connect_step2(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  struct ssl_easy_config * ssl_config = Curl_ssl_cf_get_easy_config(cf, data);
  int err;
  do {
  } while (0);
  do {
  } while (0);
  connssl->io_need = 0;
  ERR_clear_error();
  err = SSL_connect(octx->ssl);
  if (!octx->x509_store_setup) {
    CURLcode result = Curl_ssl_setup_x509_store(cf, data, octx);
    if (result)
      return result;
    octx->x509_store_setup = 1;
  }
  if (err != 1) {
    int detail = SSL_get_error(octx->ssl, err);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL_connect() -> err=%d, detail=%d", err, detail);
    } while (0);
    if (detail == 2) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL_connect() -> want recv");
      } while (0);
      connssl->io_need = (1 << 0);
      return CURLE_AGAIN;
    }
    if (detail == 3) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL_connect() -> want send");
      } while (0);
      connssl->io_need = (1 << 1);
      return CURLE_AGAIN;
    }
    if (detail == 9) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL_connect() -> want async");
      } while (0);
      connssl->io_need = (1 << 0);
      return CURLE_AGAIN;
    }
    if (detail == 12) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL_connect() -> want retry_verify");
      } while (0);
      Curl_xfer_pause_recv(data, 1, 0);
      return CURLE_AGAIN;
    } else {
      sslerr_t errdetail;
      char error_buffer[256] = "";
      CURLcode result;
      long lerr;
      int lib;
      int reason;
      connssl->connecting_state = ssl_connect_2;
      errdetail = ERR_get_error();
      lib = ERR_GET_LIB(errdetail);
      reason = ERR_GET_REASON(errdetail);
      if ((lib == 20) && ((reason == 134) || (reason == 1045))) {
        result = CURLE_PEER_FAILED_VERIFICATION;
        lerr = SSL_get_verify_result(octx->ssl);
        if (lerr != 0) {
          ssl_config->certverifyresult = lerr;
          Curl_failf(data, "SSL certificate problem: %s", X509_verify_cert_error_string(lerr));
        } else
          Curl_failf(data, "%s", "SSL certificate verification failed");
      } else
        if ((lib == 20) && (reason == 1116)) {
          result = CURLE_SSL_CLIENTCERT;
          Curl_failf(data, "TLS cert problem: %s", ossl_strerror(errdetail, error_buffer, (sizeof((error_buffer)))));
        } else {
          result = CURLE_SSL_CONNECT_ERROR;
          Curl_failf(data, "TLS connect error: %s", ossl_strerror(errdetail, error_buffer, (sizeof((error_buffer)))));
        }
      if (result == CURLE_SSL_CONNECT_ERROR && errdetail == 0) {
        char extramsg[80] = "";
        int sockerr = (*__errno_location());
        if (sockerr && detail == 5)
          curlx_strerror(sockerr, extramsg, (sizeof((extramsg))));
        Curl_failf(data, "OpenSSL SSL_connect: %s in connection to %s:%d ", extramsg[0] ? extramsg : SSL_ERROR_to_str(detail), connssl->peer.origin->hostname, connssl->peer.origin->port);
      }
      return result;
    }
  } else {
    connssl->connecting_state = ssl_connect_3;
    Curl_ossl_report_handshake(data, octx);
    if (connssl->alpn) {
      const unsigned char * neg_protocol;
      unsigned int len;
      SSL_get0_alpn_selected(octx->ssl, &neg_protocol, &len);
      return Curl_alpn_set_negotiated(cf, data, connssl, neg_protocol, len);
    }
    return CURLE_OK;
  }
}

c_fn static CURLcode ossl_pkp_pin_peer_pubkey(struct Curl_easy * data, X509 * cert, const char * pinnedpubkey) {
  int len1 = 0;
  int len2 = 0;
  unsigned char * buff1 = ((void *)0);
  unsigned char * temp = ((void *)0);
  CURLcode result = CURLE_SSL_PINNEDPUBKEYNOTMATCH;
  if (!pinnedpubkey)
    return CURLE_OK;
  if (!cert)
    return result;
  do {
    len1 = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), ((void *)0));
    if (len1 < 1)
      break;
    buff1 = temp = Curl_cmalloc(len1);
    if (!buff1)
      break;
    len2 = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), &temp);
    if ((len1 != len2) || !temp || ((temp - buff1) != len1))
      break;
    result = Curl_pin_peer_pubkey(data, pinnedpubkey, buff1, len1);
  } while (0);
  if (buff1)
    Curl_cfree(buff1);
  return result;
}

c_fn static void infof_certstack(struct Curl_easy * data, const SSL * ssl) {
  struct stack_st_X509 * certstack;
  long verify_result;
  int num_cert_levels;
  int cert_level;
  if (!((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
    return;
  verify_result = SSL_get_verify_result(ssl);
  if (verify_result != 0)
    certstack = SSL_get_peer_cert_chain(ssl);
  else
    certstack = SSL_get0_verified_chain(ssl);
  if (!certstack)
    return;
  num_cert_levels = OPENSSL_sk_num(ossl_check_const_X509_sk_type(certstack));
  for (cert_level = 0; cert_level < num_cert_levels; cert_level++) {
    char cert_algorithm[80] = "";
    char group_name_final[80] = "";
    const X509_ALGOR * palg_cert = ((void *)0);
    const ASN1_OBJECT * paobj_cert = ((void *)0);
    X509 * current_cert;
    EVP_PKEY * current_pkey;
    int key_bits;
    int key_sec_bits;
    int get_group_name;
    const char * type_name;
    current_cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certstack), (cert_level)));
    if (!current_cert)
      continue;
    current_pkey = X509_get0_pubkey(current_cert);
    if (!current_pkey)
      continue;
    X509_get0_signature(((void *)0), &palg_cert, current_cert);
    X509_ALGOR_get0(&paobj_cert, ((void *)0), ((void *)0), palg_cert);
    OBJ_obj2txt(cert_algorithm, (sizeof((cert_algorithm))), paobj_cert, 0);
    key_bits = EVP_PKEY_get_bits(current_pkey);
    key_sec_bits = EVP_PKEY_get_security_bits(current_pkey);
    {
      char group_name[80] = "";
      get_group_name = EVP_PKEY_get_group_name(current_pkey, group_name, (sizeof((group_name))), ((void *)0));
      curl_msnprintf(group_name_final, (sizeof((group_name_final))), "/%s", group_name);
    }
    type_name = EVP_PKEY_get0_type_name(current_pkey);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "  Certificate level %d: Public key type %s%s (%d/%d Bits/secBits), signed using %s", cert_level, type_name ? type_name : "?", get_group_name == 0 ? "" : group_name_final, key_bits, key_sec_bits, cert_algorithm);
    } while (0);
  }
}

c_fn static CURLcode ossl_check_issuer(struct Curl_cfilter * cf, struct Curl_easy * data, X509 * server_cert) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  X509 * issuer = ((void *)0);
  BIO * fp = ((void *)0);
  char err_buf[256] = "";
  _Bool verify_enabled = (conn_config->verifypeer || conn_config->verifyhost);
  CURLcode result = CURLE_OK;
  if (conn_config->issuercert_blob) {
    fp = BIO_new_mem_buf(conn_config->issuercert_blob->data, (int)conn_config->issuercert_blob->len);
    if (!fp) {
      Curl_failf(data, "BIO_new_mem_buf NULL, OpenSSL error %s", ossl_strerror(ERR_get_error(), err_buf, (sizeof((err_buf)))));
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
  } else
    if (conn_config->issuercert) {
      fp = BIO_new(BIO_s_file());
      if (!fp) {
        Curl_failf(data, "BIO_new return NULL, OpenSSL error %s", ossl_strerror(ERR_get_error(), err_buf, (sizeof((err_buf)))));
        result = CURLE_OUT_OF_MEMORY;
        goto out;
      }
      if ((int)BIO_ctrl(fp, 108, 1 | 2, (char *)(conn_config->issuercert)) <= 0) {
        if (verify_enabled)
          Curl_failf(data, "SSL: Unable to open issuer cert (%s)", conn_config->issuercert);
        result = CURLE_SSL_ISSUER_ERROR;
        goto out;
      }
    }
  if (fp) {
    issuer = PEM_read_bio_X509(fp, ((void *)0), 0, ((void *)0));
    if (!issuer) {
      if (verify_enabled)
        Curl_failf(data, "SSL: Unable to read issuer cert (%s)", conn_config->issuercert);
      result = CURLE_SSL_ISSUER_ERROR;
      goto out;
    }
    if (X509_check_issued(issuer, server_cert) != 0) {
      if (verify_enabled)
        Curl_failf(data, "SSL: Certificate issuer check failed (%s)", conn_config->issuercert);
      result = CURLE_SSL_ISSUER_ERROR;
      goto out;
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, " SSL certificate issuer check ok (%s)", conn_config->issuercert);
    } while (0);
  }
  out:
  if (fp)
    BIO_free(fp);
  if (issuer)
    X509_free(issuer);
  return result;
}

c_fn static CURLcode ossl_check_pinned_key(struct Curl_cfilter * cf, struct Curl_easy * data, X509 * server_cert) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  if (conn_config->pinned_key) {
    CURLcode result = ossl_pkp_pin_peer_pubkey(data, server_cert, conn_config->pinned_key);
    if (result) {
      Curl_failf(data, "SSL: public key does not match pinned public key");
      return result;
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode ossl_infof_cert(struct Curl_cfilter * cf, struct Curl_easy * data, X509 * server_cert) {
  BIO * mem = ((void *)0);
  struct dynbuf dname;
  char err_buf[256] = "";
  char * buf;
  long len;
  CURLcode result = CURLE_OK;
  if (!((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
    return CURLE_OK;
  curlx_dyn_init(&dname, 2048);
  mem = BIO_new(BIO_s_mem());
  if (!mem) {
    Curl_failf(data, "BIO_new return NULL, OpenSSL error %s", ossl_strerror(ERR_get_error(), err_buf, (sizeof((err_buf)))));
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "%s certificate:", Curl_ssl_cf_is_proxy(cf) ? "Proxy" : "Server");
  } while (0);
  result = x509_name_oneline(X509_get_subject_name(server_cert), &dname);
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "  subject: %s", result ? "[NONE]" : curlx_dyn_ptr(&dname));
  } while (0);
  ASN1_TIME_print(mem, X509_get0_notBefore(server_cert));
  len = BIO_ctrl(mem, 3, 0, (char *)((char * *)&buf));
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "  start date: %.*s", (int)len, buf);
  } while (0);
  (void)(int)BIO_ctrl(mem, 1, 0, ((void *)0));
  ASN1_TIME_print(mem, X509_get0_notAfter(server_cert));
  len = BIO_ctrl(mem, 3, 0, (char *)((char * *)&buf));
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "  expire date: %.*s", (int)len, buf);
  } while (0);
  (void)(int)BIO_ctrl(mem, 1, 0, ((void *)0));
  result = x509_name_oneline(X509_get_issuer_name(server_cert), &dname);
  if (result)
    goto out;
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "  issuer: %s", curlx_dyn_ptr(&dname));
  } while (0);
  out:
  BIO_free(mem);
  curlx_dyn_free(&dname);
  return result;
}

c_fn CURLcode Curl_ossl_check_peer_cert(struct Curl_cfilter * cf, struct Curl_easy * data, struct ossl_ctx * octx, struct ssl_peer * peer) {
  struct connectdata * conn = (cf)->chain->conn;
  struct ssl_easy_config * ssl_config = Curl_ssl_cf_get_easy_config(cf, data);
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  CURLcode result = CURLE_OK;
  long ossl_verify;
  X509 * server_cert;
  _Bool verified = 0;
  if (octx->reused_session && !SSL_session_reused(octx->ssl)) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "SSL session not resumed by server, doing full checks");
    } while (0);
    octx->reused_session = 0;
  }
  if (data->set.ssl.certinfo && !octx->reused_session) {
    result = ossl_certchain(data, octx->ssl);
    if (result)
      return result;
  }
  server_cert = SSL_get1_peer_certificate(octx->ssl);
  if (!server_cert) {
    if (!(conn_config->verifypeer || conn_config->verifyhost) && !conn_config->pinned_key)
      goto out;
    Curl_failf(data, "SSL: could not get peer certificate");
    result = CURLE_PEER_FAILED_VERIFICATION;
    goto out;
  }
  result = ossl_infof_cert(cf, data, server_cert);
  if (result)
    goto out;
  infof_certstack(data, octx->ssl);
  if (conn_config->verifyhost) {
    result = ossl_verifyhost(data, conn, peer, server_cert);
    if (result)
      goto out;
  }
  ossl_verify = SSL_get_verify_result(octx->ssl);
  ssl_config->certverifyresult = ossl_verify;
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "OpenSSL verify result: %lx", (unsigned long)ossl_verify);
  } while (0);
  verified = (ossl_verify == 0);
  if (verified)
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "SSL certificate verified via OpenSSL.");
    } while (0);
  if (!verified) {
    if (conn_config->verifypeer) {
      Curl_failf(data, "SSL certificate OpenSSL verify result: %s (%ld)", X509_verify_cert_error_string(ossl_verify), ossl_verify);
      result = CURLE_PEER_FAILED_VERIFICATION;
      goto out;
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, " SSL certificate verification failed, continuing anyway!");
    } while (0);
  }
  if (conn_config->verifystatus && !octx->reused_session) {
    result = verifystatus(cf, data, octx);
    if (result)
      goto out;
  }
  result = ossl_check_issuer(cf, data, server_cert);
  if (result)
    goto out;
  result = ossl_check_pinned_key(cf, data, server_cert);
  out:
  X509_free(server_cert);
  return result;
}

c_fn static CURLcode ossl_connect_step3(struct Curl_cfilter * cf, struct Curl_easy * data) {
  CURLcode result = CURLE_OK;
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  do {
  } while (0);
  result = Curl_ossl_check_peer_cert(cf, data, octx, &connssl->peer);
  if (result)
    Curl_ssl_scache_remove_all(cf, data, connssl->peer.scache_key);
  return result;
}

c_fn static CURLcode ossl_send_earlydata(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  CURLcode result = CURLE_OK;
  const unsigned char * buf;
  size_t blen;
  size_t nwritten;
  int rc;
  do {
  } while (0);
  octx->io_result = CURLE_OK;
  while (Curl_bufq_peek(&connssl->earlydata, &buf, &blen)) {
    nwritten = 0;
    rc = SSL_write_early_data(octx->ssl, buf, blen, &nwritten);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL_write_early_data(len=%zu) -> %d, %zu", blen, rc, nwritten);
    } while (0);
    if (rc <= 0) {
      long sslerror;
      char error_buffer[256];
      int err = SSL_get_error(octx->ssl, rc);
      switch (err) {
      case 2:
        connssl->io_need = (1 << 0);
      result = CURLE_AGAIN;
      goto out;
      case 3:
        connssl->io_need = (1 << 1);
      result = CURLE_AGAIN;
      goto out;
      case 5:
        {
          int sockerr = (*__errno_location());
          if (octx->io_result == CURLE_AGAIN) {
            result = CURLE_AGAIN;
            goto out;
          }
          sslerror = ERR_get_error();
          if (sslerror)
            ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer))));
          else
            if (sockerr)
              curlx_strerror(sockerr, error_buffer, (sizeof((error_buffer))));
            else
              curl_msnprintf(error_buffer, (sizeof((error_buffer))), "%s", SSL_ERROR_to_str(err));
          Curl_failf(data, "OpenSSL SSL_write:early_data: %s, errno %d", error_buffer, sockerr);
          result = CURLE_SEND_ERROR;
          goto out;
        }
      case 1:
        {
          sslerror = ERR_get_error();
          Curl_failf(data, "SSL_write_early_data() error: %s", ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer)))));
          result = CURLE_SEND_ERROR;
          goto out;
        }
      default:
        Curl_failf(data, "OpenSSL SSL_write_early_data: %s, errno %d", SSL_ERROR_to_str(err), (*__errno_location()));
      result = CURLE_SEND_ERROR;
      goto out;
      }
    }
    Curl_bufq_skip(&connssl->earlydata, nwritten);
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "SSL sending %zu bytes of early data", connssl->earlydata_skip);
  } while (0);
  out:
  return result;
}

c_fn static CURLcode ossl_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct ssl_connect_data * connssl = cf->ctx;
  if (ssl_connection_complete == connssl->state) {
    *done = 1;
    return CURLE_OK;
  }
  *done = 0;
  connssl->io_need = 0;
  if (connssl->connecting_state == ssl_connect_1) {
    if (0 && !1) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "need HTTPS-RR, delaying connect");
      } while (0);
      return CURLE_OK;
    }
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "ossl_connect, step1");
    } while (0);
    result = ossl_connect_step1(cf, data);
    if (result)
      goto out;
  }
  if (connssl->connecting_state == ssl_connect_2) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "ossl_connect, step2");
    } while (0);
    if (connssl->earlydata_state == ssl_earlydata_await) {
      goto out;
    } else
      if (connssl->earlydata_state == ssl_earlydata_sending) {
        result = ossl_send_earlydata(cf, data);
        if (result)
          goto out;
        connssl->earlydata_state = ssl_earlydata_sent;
      }
    do {
    } while (0);
    result = ossl_connect_step2(cf, data);
    if (result)
      goto out;
  }
  if (connssl->connecting_state == ssl_connect_3) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "ossl_connect, step3");
    } while (0);
    result = ossl_connect_step3(cf, data);
    if (result)
      goto out;
    connssl->connecting_state = ssl_connect_done;
    if (connssl->earlydata_state > ssl_earlydata_none) {
      struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
      do {
      } while (0);
      connssl->earlydata_state = (SSL_get_early_data_status(octx->ssl) == 2) ? ssl_earlydata_accepted : ssl_earlydata_rejected;
    }
  }
  if (connssl->connecting_state == ssl_connect_done) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "ossl_connect, done");
    } while (0);
    connssl->state = ssl_connection_complete;
  }
  out:
  if (result == CURLE_AGAIN) {
    *done = 0;
    return CURLE_OK;
  }
  *done = ((connssl->state == ssl_connection_complete) || (connssl->state == ssl_connection_deferred));
  return result;
}

c_fn static _Bool ossl_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  (void)data;
  return (_Bool)connssl->input_pending;
}

c_fn static CURLcode ossl_send(struct Curl_cfilter * cf, struct Curl_easy * data, const void * mem, size_t len, size_t * pnwritten) {
  int err;
  char error_buffer[256];
  sslerr_t sslerror;
  int memlen;
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  CURLcode result = CURLE_OK;
  int nwritten;
  do {
  } while (0);
  *pnwritten = 0;
  ERR_clear_error();
  connssl->io_need = 0;
  memlen = (len > (size_t)2147483647) ? 2147483647 : (int)len;
  if (octx->blocked_ssl_write_len && (octx->blocked_ssl_write_len != memlen)) {
    if (octx->blocked_ssl_write_len > memlen) {
      do {
      } while (0);
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    memlen = octx->blocked_ssl_write_len;
  }
  octx->blocked_ssl_write_len = 0;
  nwritten = SSL_write(octx->ssl, mem, memlen);
  if (nwritten > 0) {
    if (nwritten > memlen) {
      Curl_failf(data, "SSL_write(len=%d) returned %d", memlen, nwritten);
      result = CURLE_SEND_ERROR;
      goto out;
    }
    *pnwritten = (size_t)nwritten;
  } else {
    err = SSL_get_error(octx->ssl, nwritten);
    switch (err) {
    case 2:
      connssl->io_need = (1 << 0);
    octx->blocked_ssl_write_len = memlen;
    result = CURLE_AGAIN;
    goto out;
    case 3:
      result = CURLE_AGAIN;
    octx->blocked_ssl_write_len = memlen;
    goto out;
    case 5:
      {
        int sockerr = (*__errno_location());
        if (octx->io_result == CURLE_AGAIN) {
          octx->blocked_ssl_write_len = memlen;
          result = CURLE_AGAIN;
          goto out;
        }
        sslerror = ERR_get_error();
        if (sslerror)
          ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer))));
        else
          if (sockerr)
            curlx_strerror(sockerr, error_buffer, (sizeof((error_buffer))));
          else
            curl_msnprintf(error_buffer, (sizeof((error_buffer))), "%s", SSL_ERROR_to_str(err));
        Curl_failf(data, "OpenSSL SSL_write: %s, errno %d", error_buffer, sockerr);
        result = CURLE_SEND_ERROR;
        goto out;
      }
    case 1:
      {
        sslerror = ERR_get_error();
        Curl_failf(data, "SSL_write() error: %s", ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer)))));
        result = CURLE_SEND_ERROR;
        goto out;
      }
    default:
      Curl_failf(data, "OpenSSL SSL_write: %s, errno %d", SSL_ERROR_to_str(err), (*__errno_location()));
    result = CURLE_SEND_ERROR;
    goto out;
    }
  }
  out:
  return result;
}

c_fn static CURLcode ossl_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t buffersize, size_t * pnread) {
  char error_buffer[256];
  sslerr_t sslerror;
  int buffsize;
  struct ssl_connect_data * connssl = cf->ctx;
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  CURLcode result = CURLE_OK;
  int nread;
  do {
  } while (0);
  *pnread = 0;
  ERR_clear_error();
  connssl->io_need = 0;
  buffsize = (buffersize > (size_t)2147483647) ? 2147483647 : (int)buffersize;
  nread = SSL_read(octx->ssl, buf, buffsize);
  if (nread > 0)
    *pnread = (size_t)nread;
  else {
    int err = SSL_get_error(octx->ssl, nread);
    switch (err) {
    case 0:
      break;
    case 6:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "TLS close_notify");
      } while (0);
    break;
    case 2:
      connssl->io_need = (1 << 0);
    result = CURLE_AGAIN;
    goto out;
    case 3:
      connssl->io_need = (1 << 1);
    result = CURLE_AGAIN;
    goto out;
    default:
      if (octx->io_result == CURLE_AGAIN) {
        result = CURLE_AGAIN;
        goto out;
      }
    sslerror = ERR_get_error();
    if ((err == 1) && (ERR_GET_LIB(sslerror) == 20) && (ERR_GET_REASON(sslerror) == 294)) {
      ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer))));
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "OpenSSL SSL_read: %s", error_buffer);
      } while (0);
      Curl_failf(data, "Unexpected TLS EOF (missing close_notify)");
      result = CURLE_RECV_ERROR;
      goto out;
    }
    if ((nread < 0) || sslerror) {
      int sockerr = (*__errno_location());
      if (sslerror)
        ossl_strerror(sslerror, error_buffer, (sizeof((error_buffer))));
      else
        if (sockerr && err == 5)
          curlx_strerror(sockerr, error_buffer, (sizeof((error_buffer))));
        else
          curl_msnprintf(error_buffer, (sizeof((error_buffer))), "%s", SSL_ERROR_to_str(err));
      Curl_failf(data, "OpenSSL SSL_read: %s, errno %d", error_buffer, sockerr);
      result = CURLE_RECV_ERROR;
      goto out;
    } else
      if (err == 5) {
        if (octx->io_result) {
          result = octx->io_result;
        } else
          if (connssl->peer_closed) {
            Curl_failf(data, "Connection closed abruptly");
            result = CURLE_RECV_ERROR;
          } else {
            int sockerr = (*__errno_location());
            if (sockerr)
              curlx_strerror(sockerr, error_buffer, (sizeof((error_buffer))));
            else {
              curl_msnprintf(error_buffer, (sizeof((error_buffer))), "Connection closed abruptly");
            }
            Curl_failf(data, "OpenSSL SSL_read: %s, errno %d", error_buffer, sockerr);
            result = CURLE_RECV_ERROR;
          }
        goto out;
      }
    }
  }
  out:
  if ((!result && !*pnread) || (result == CURLE_AGAIN)) {
    connssl->input_pending = 0;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "ossl_recv(len=%zu) -> %d, %zu (in_pending=%d)", buffersize, (int)result, *pnread, connssl->input_pending);
  } while (0);
  return result;
}

c_fn static CURLcode ossl_get_channel_binding(struct Curl_easy * data, struct dynbuf * binding) {
  X509 * cert;
  int mdnid;
  _Bool no_digest_acceptable = 0;
  const EVP_MD * algo_type = ((void *)0);
  const char * algo_name = ((void *)0);
  unsigned int length;
  unsigned char buf[64];
  static const char prefix[22] = "tls-server-end-point:";
  struct connectdata * conn = data->conn;
  struct Curl_cfilter * cf = conn->chain.cf;
  struct ossl_ctx * octx = ((void *)0);
  CURLcode result = CURLE_OK;
  do {
    const struct Curl_cftype * cft = cf->cft;
    struct ssl_connect_data * connssl = cf->ctx;
    if (cft->name && !strcmp(cft->name, "SSL")) {
      octx = (struct ossl_ctx *)connssl->backend;
      break;
    }
    cf = cf->next;
  } while (cf);
  if (!octx) {
    Curl_failf(data, "Failed to find the SSL filter");
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  cert = SSL_get1_peer_certificate(octx->ssl);
  if (!cert)
    return CURLE_OK;
  {
    int pknid;
    int secbits;
    uint32_t flags;
    EVP_PKEY * pkey = X509_get0_pubkey(cert);
    if (!X509_get_signature_info(cert, &mdnid, &pknid, &secbits, &flags)) {
      Curl_failf(data, "certificate signature algorithm not recognized");
      result = CURLE_SSL_INVALIDCERTSTATUS;
      goto out;
    }
    if (mdnid != 0) {
      if (mdnid == 4 || mdnid == 64) {
        algo_type = EVP_sha256();
      } else
        algo_type = EVP_get_digestbyname(OBJ_nid2sn(mdnid));
    } else
      if (pkey && !EVP_PKEY_is_a(pkey, OBJ_nid2sn(pknid))) {
        no_digest_acceptable = 1;
      } else
        if (pkey) {
          char mdname[128] = "";
          int rc = EVP_PKEY_get_default_digest_name(pkey, mdname, (sizeof((mdname))));
          _Bool md_is_undef = !strcmp(mdname, "UNDEF");
          if (rc == 2 && md_is_undef) {
            no_digest_acceptable = 1;
          } else
            if (rc > 0 && mdname[0] != '\x00' && !md_is_undef) {
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "Digest algorithm : %s%s (derived from public key), but unavailable", mdname, rc == 2 ? " [mandatory]" : " [advisory]");
              } while (0);
            }
        }
  }
  if (!algo_type) {
    if (no_digest_acceptable) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "certificate exposes no signing digest algorithm, nothing to add to channel binding");
      } while (0);
      result = CURLE_OK;
      goto out;
    }
    algo_name = OBJ_nid2sn(mdnid);
    Curl_failf(data, "Unable to find digest algorithm %s (NID %d) for channel binding", algo_name ? algo_name : "(null)", mdnid);
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto out;
  }
  if (!X509_digest(cert, algo_type, buf, &length)) {
    Curl_failf(data, "X509_digest() failed for channel binding");
    result = CURLE_SSL_INVALIDCERTSTATUS;
    goto out;
  }
  result = curlx_dyn_addn(binding, prefix, ((sizeof((prefix))) - 1));
  if (result)
    goto out;
  result = curlx_dyn_addn(binding, buf, length);
  out:
  X509_free(cert);
  return result;
}

c_fn size_t Curl_ossl_version(char * buffer, size_t size) {
  return curl_msnprintf(buffer, size, "%s/%s", "OpenSSL", OpenSSL_version(6));
}

c_fn static CURLcode ossl_random(struct Curl_easy * data, unsigned char * entropy, size_t length) {
  int rc;
  if (data) {
    if (ossl_seed(data))
      return CURLE_FAILED_INIT;
  } else {
    if (!rand_enough())
      return CURLE_FAILED_INIT;
  }
  rc = RAND_bytes(entropy, (numcert_t)curlx_uztosi(length));
  return rc == 1 ? CURLE_OK : CURLE_FAILED_INIT;
}

c_fn static _Bool ossl_cert_status_request(void) {
  return 1;
}

c_fn static void * ossl_get_internals(struct ssl_connect_data * connssl, CURLINFO info) {
  struct ossl_ctx * octx = (struct ossl_ctx *)connssl->backend;
  do {
  } while (0);
  return info == CURLINFO_TLS_SESSION ? (void *)octx->ssl_ctx : (void *)octx->ssl;
}

c_global const struct Curl_ssl Curl_ssl_openssl = {
  { CURLSSLBACKEND_OPENSSL, "openssl" }, (1 << 0) | (1 << 6) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 5) | (1 << 10) | (1 << 8) | (1 << 4) | (1 << 9) | (1 << 11) | (1 << 14) | (1 << 12) | (1 << 13), (sizeof(struct ossl_ctx)), ossl_init, ossl_cleanup, Curl_ossl_version, ossl_shutdown, ossl_data_pending,
  ossl_random, ossl_cert_status_request, ossl_connect, Curl_ssl_adjust_pollset, ossl_get_internals, ossl_close, ossl_close_all, ossl_engines_list,
  ossl_recv, ossl_send, ossl_get_channel_binding
};

c_tu_end sourceTU

end Curl.LibVtls.Openssl
