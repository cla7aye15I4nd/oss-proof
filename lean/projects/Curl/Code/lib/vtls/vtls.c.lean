import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.LibVtls.Vtls

open C99

c_tu_begin sourceTU "lib/vtls/vtls.c"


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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __asm__(\"fopen64\") __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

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

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz(curl_off_t sonum);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_malloc_callback Curl_cmalloc;

c_global extern curl_free_callback Curl_cfree;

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

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "char * curl_getenv(const char *) __attribute__((visibility(\"default\")));"
c_proto char * curl_getenv(const char * variable);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

c_struct curl_ssl_backend {
  curl_sslbackend id;
  const char * name;
};

c_typedef struct curl_ssl_backend curl_ssl_backend;

c_typedef enum { CURLSSLSET_OK = 0, CURLSSLSET_UNKNOWN_BACKEND, CURLSSLSET_TOO_LATE, CURLSSLSET_NO_BACKENDS } CURLsslset;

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

c_proto CURLcode Curl_cf_def_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2);

c_proto _Bool Curl_cf_def_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending);

c_proto CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx);

c_proto void Curl_conn_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_cfilter * cf_new);

c_proto void Curl_cfchain_add(struct Curl_cfchain * chain, struct Curl_cfilter * cf);

c_proto _Bool Curl_conn_cf_discard(struct Curl_cfilter * * pcf, struct Curl_easy * data);

c_proto void Curl_conn_cf_discard_chain(struct Curl_cfilter * * pcf, struct Curl_easy * data);

c_proto int Curl_conn_cf_poll(struct Curl_cfilter * cf, struct Curl_easy * data, timediff_t timeout_ms);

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

c_proto CURLcode curlx_dyn_add(struct dynbuf * s, const char * str);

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

c_proto void Curl_peer_link(struct Curl_peer * * pdest, struct Curl_peer * src);

c_proto void Curl_peer_unlink(struct Curl_peer * * ppeer);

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

c_proto void Curl_bufq_init2(struct bufq * q, size_t chunk_size, size_t max_chunks, int opts);

c_proto void Curl_bufq_free(struct bufq * q);

c_proto size_t Curl_bufq_len(const struct bufq * q);

c_proto CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten);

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

c_proto void Curl_cshutdn_start_timer(struct Curl_easy * data, struct Curl_cfchain * chain, int timeout_ms);

c_proto void Curl_cshutdn_clear_timer(struct Curl_cfchain * chain);

c_proto timediff_t Curl_cshutdn_timeleft_ms(struct Curl_easy * data, struct Curl_cfchain * chain);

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

c_typedef enum { CURL_SSL_PEER_DNS, CURL_SSL_PEER_IPV4, CURL_SSL_PEER_IPV6 } ssl_peer_type;

c_struct ssl_peer {
  struct Curl_peer * origin;
  struct Curl_peer * peer;
  char * sni;
  char * scache_key;
  ssl_peer_type type;
  uint8_t transport;
};

c_proto CURLsslset Curl_init_sslset_nolock(curl_sslbackend id, const char * name, const curl_ssl_backend * * * avail);

c_proto curl_sslbackend Curl_ssl_backend(void);

c_proto CURLcode Curl_ssl_peer_init(struct ssl_peer * ssl_peer, struct Curl_peer * origin, struct Curl_peer * peer, struct ssl_filter_config * sslc, const char * tls_id, uint8_t transport);

c_proto void Curl_ssl_peer_cleanup(struct ssl_peer * peer);

c_proto int Curl_ssl_init(void);

c_proto void Curl_ssl_cleanup(void);

c_proto void Curl_ssl_close_all(struct Curl_easy * data);

c_proto struct curl_slist * Curl_ssl_engines_list(struct Curl_easy * data);

c_proto void Curl_ssl_version(char * buffer, size_t size);

c_proto void Curl_ssl_free_certinfo(struct Curl_easy * data);

c_proto CURLcode Curl_ssl_init_certinfo(struct Curl_easy * data, int num);

c_proto CURLcode Curl_ssl_push_certinfo_len(struct Curl_easy * data, int certnum, const char * label, const char * value, size_t valuelen);

c_proto CURLcode Curl_ssl_random(struct Curl_easy * data, unsigned char * buffer, size_t length);

c_proto CURLcode Curl_pin_peer_pubkey(struct Curl_easy * data, const char * pinnedpubkey, const unsigned char * pubkey, size_t pubkeylen);

c_proto _Bool Curl_ssl_cert_status_request(void);

c_proto CURLcode Curl_ssl_get_channel_binding(struct Curl_easy * data, struct dynbuf * binding);

c_proto CURLcode Curl_ssl_cfilter_add(struct Curl_easy * data, struct Curl_peer * origin, struct Curl_cfchain * chain);

c_proto CURLcode Curl_ssl_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer);

c_proto CURLcode Curl_ssl_cfilter_remove(struct Curl_easy * data, _Bool send_shutdown);

c_proto CURLcode Curl_cf_ssl_proxy_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * peer);

c_proto _Bool Curl_ssl_supports(struct Curl_easy * data, unsigned int ssl_option);

c_proto struct ssl_easy_config * Curl_ssl_cf_get_easy_config(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto struct ssl_filter_config * Curl_ssl_cf_get_filter_config(struct Curl_cfilter * cf);

c_global extern struct Curl_cftype Curl_cft_ssl;

c_global extern struct Curl_cftype Curl_cft_ssl_proxy;

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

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

c_proto _Bool Curl_alpn_contains_proto(const struct alpn_spec * spec, const char * proto);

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

c_global extern const struct Curl_ssl * Curl_ssl;

c_proto CURLcode Curl_ssl_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps);

c_proto _Bool Curl_ssl_cf_is_proxy(struct Curl_cfilter * cf);

c_proto CURLcode Curl_on_session_reuse(struct Curl_cfilter * cf, struct Curl_easy * data, struct alpn_spec * alpns, struct Curl_ssl_session * scs, _Bool * do_early_data, _Bool early_data_allowed);

c_proto struct Curl_ssl_session * Curl_ssl_get_primary_session(struct Curl_easy * data, const struct Curl_cftype * cft);

c_fwd struct Curl_ssl_scache;

c_fwd struct Curl_ssl_session;

c_proto CURLcode Curl_ssl_peer_key_make(const struct ssl_peer * peer, struct ssl_filter_config * sslc, const char * tls_id, char * * ppeer_key);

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

c_proto void Curl_ssl_session_destroy(struct Curl_ssl_session * s);

c_proto _Bool Curl_tls_keylog_enabled(void);

c_proto const char * Curl_tls_keylog_file_name(void);

c_global extern const struct Curl_ssl Curl_ssl_openssl;

c_proto struct curl_slist * Curl_slist_append_nodup(struct curl_slist * list, const char * data);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto void Curl_strntolower(char * dest, const char * src, size_t n);

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsTimeWas(struct Curl_easy * data, timerid timer, struct curltime timestamp);

c_proto void Curl_pgrsEarlyData(struct Curl_easy * data, curl_off_t sent);

c_proto CURLcode Curl_sha256it(uint8_t * digest, const void * input, size_t input_len);

c_proto CURLcode curlx_base64_encode(const uint8_t * inputbuff, size_t insize, char * * outptr, size_t * outlen);

c_proto CURLcode curlx_base64_decode(const char * src, uint8_t * * outptr, size_t * outlen);

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_proto struct Curl_peer * Curl_cfchain_get_via_peer(struct Curl_cfchain * chain);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_global static const struct alpn_spec ALPN_SPEC_H11 = { { "http/1.1" }, 1 };

c_global static const struct alpn_spec ALPN_SPEC_H10_H11 = { { "http/1.0", "http/1.1" }, 2 };

c_fn static const struct alpn_spec * alpn_get_spec(http_majors wanted, http_majors preferred, _Bool only_http_10, _Bool use_alpn) {
  if (!use_alpn)
    return ((void *)0);
  if (only_http_10 && (wanted & (1 << 0)))
    return &ALPN_SPEC_H10_H11;
  (void)wanted;
  (void)preferred;
  return &ALPN_SPEC_H11;
}

c_proto static int multissl_setup(const struct Curl_ssl * backend);

c_fn curl_sslbackend Curl_ssl_backend(void) {
  multissl_setup(((void *)0));
  return Curl_ssl->info.id;
}

c_global static _Bool init_ssl = 0;

c_fn int Curl_ssl_init(void) {
  if (init_ssl)
    return 1;
  init_ssl = 1;
  if (Curl_ssl->init)
    return Curl_ssl->init();
  return 1;
}

c_fn static _Bool ssl_prefs_check(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_filter_config * conn_config = Curl_ssl_cf_get_filter_config(cf);
  if (conn_config->version >= 8L) {
    Curl_failf(data, "Unrecognized parameter value passed via CURLOPT_SSLVERSION");
    return 0;
  }
  switch (conn_config->version_max) {
  case 0L:
  case (1L << 16):
    break;
  default:
    if ((conn_config->version_max >> 16) < conn_config->version) {
      Curl_failf(data, "CURL_SSLVERSION_MAX incompatible with CURL_SSLVERSION");
      return 0;
    }
  }
  return 1;
}

c_fn static struct ssl_connect_data * cf_ctx_new(struct Curl_easy * data, const struct alpn_spec * alpn) {
  struct ssl_connect_data * ctx;
  (void)data;
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx)
    return ((void *)0);
  ctx->ssl_impl = Curl_ssl;
  ctx->alpn = alpn;
  Curl_bufq_init2(&ctx->earlydata, (64 * 1024), 1, (1 << 1));
  ctx->backend = Curl_ccalloc(1, ctx->ssl_impl->sizeof_ssl_backend_data);
  if (!ctx->backend) {
    Curl_cfree(ctx);
    return ((void *)0);
  }
  return ctx;
}

c_fn static void cf_ctx_free(struct ssl_connect_data * ctx) {
  if (ctx) {
    do {
      Curl_cfree(ctx->negotiated.alpn);
      (ctx->negotiated.alpn) = ((void *)0);
    } while (0);
    Curl_bufq_free(&ctx->earlydata);
    Curl_cfree(ctx->backend);
    Curl_cfree(ctx);
  }
}

c_fn CURLcode Curl_ssl_get_channel_binding(struct Curl_easy * data, struct dynbuf * binding) {
  if (Curl_ssl->get_channel_binding)
    return Curl_ssl->get_channel_binding(data, binding);
  return CURLE_OK;
}

c_fn void Curl_ssl_close_all(struct Curl_easy * data) {
  if (Curl_ssl->close_all)
    Curl_ssl->close_all(data);
}

c_fn CURLcode Curl_ssl_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  struct ssl_connect_data * connssl = cf->ctx;
  if (connssl->io_need) {
    curl_socket_t sock = cf->chain->sock;
    CURLcode result = CURLE_OK;
    if (sock != (-1)) {
      if (connssl->io_need & (1 << 1)) {
        result = Curl_pollset_change(data, ps, sock, 2, 1);
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "adjust_pollset, POLLOUT fd=%d", sock);
        } while (0);
      } else {
        result = Curl_pollset_change(data, ps, sock, 1, 2);
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "adjust_pollset, POLLIN fd=%d", sock);
        } while (0);
      }
    }
    return result;
  }
  return CURLE_OK;
}

c_fn struct curl_slist * Curl_ssl_engines_list(struct Curl_easy * data) {
  if (Curl_ssl->engines_list)
    return Curl_ssl->engines_list(data);
  return ((void *)0);
}

c_proto static size_t multissl_version(char * buffer, size_t size);

c_fn void Curl_ssl_version(char * buffer, size_t size) {
  (void)Curl_ssl->version(buffer, size);
}

c_fn void Curl_ssl_free_certinfo(struct Curl_easy * data) {
  struct curl_certinfo * ci = &data->info.certs;
  if (ci->num_of_certs) {
    int i;
    for (i = 0; i < ci->num_of_certs; i++) {
      curl_slist_free_all(ci->certinfo[i]);
      ci->certinfo[i] = ((void *)0);
    }
    do {
      Curl_cfree(ci->certinfo);
      (ci->certinfo) = ((void *)0);
    } while (0);
    ci->num_of_certs = 0;
  }
}

c_fn CURLcode Curl_ssl_init_certinfo(struct Curl_easy * data, int num) {
  struct curl_certinfo * ci = &data->info.certs;
  struct curl_slist * * table;
  Curl_ssl_free_certinfo(data);
  table = Curl_ccalloc((size_t)num, (sizeof(struct curl_slist *)));
  if (!table)
    return CURLE_OUT_OF_MEMORY;
  ci->num_of_certs = num;
  ci->certinfo = table;
  return CURLE_OK;
}

c_fn CURLcode Curl_ssl_push_certinfo_len(struct Curl_easy * data, int certnum, const char * label, const char * value, size_t valuelen) {
  struct curl_certinfo * ci = &data->info.certs;
  struct curl_slist * nl;
  CURLcode result = CURLE_OK;
  struct dynbuf build;
  do {
  } while (0);
  curlx_dyn_init(&build, 100000);
  if (curlx_dyn_add(&build, label) || curlx_dyn_addn(&build, ":", 1) || curlx_dyn_addn(&build, value, valuelen))
    return CURLE_OUT_OF_MEMORY;
  nl = Curl_slist_append_nodup(ci->certinfo[certnum], curlx_dyn_ptr(&build));
  if (!nl) {
    curlx_dyn_free(&build);
    curl_slist_free_all(ci->certinfo[certnum]);
    result = CURLE_OUT_OF_MEMORY;
  }
  ci->certinfo[certnum] = nl;
  return result;
}

c_fn CURLcode Curl_ssl_random(struct Curl_easy * data, unsigned char * buffer, size_t length) {
  if (Curl_ssl->random)
    return Curl_ssl->random(data, buffer, length);
  else
    return CURLE_NOT_BUILT_IN;
}

c_fn static CURLcode pubkey_pem_to_der(const char * pem, unsigned char * * der, size_t * der_len) {
  const char * begin_pos;
  const char * end_pos;
  size_t pem_count;
  size_t pem_len;
  CURLcode result;
  struct dynbuf pbuf;
  if (!pem)
    return CURLE_BAD_CONTENT_ENCODING;
  curlx_dyn_init(&pbuf, (1024 * 1024));
  begin_pos = (const char *)(strstr(pem, "-----BEGIN PUBLIC KEY-----"));
  if (!begin_pos)
    return CURLE_BAD_CONTENT_ENCODING;
  pem_count = begin_pos - pem;
  if (pem_count && '\x0a' != pem[pem_count - 1])
    return CURLE_BAD_CONTENT_ENCODING;
  pem_count += 26;
  end_pos = (const char *)(strstr(pem + pem_count, "\x0a-----END PUBLIC KEY-----"));
  if (!end_pos)
    return CURLE_BAD_CONTENT_ENCODING;
  pem_len = end_pos - pem;
  while (pem_count < pem_len) {
    if ('\x0a' != pem[pem_count] && '\x0d' != pem[pem_count]) {
      result = curlx_dyn_addn(&pbuf, &pem[pem_count], 1);
      if (result)
        return result;
    }
    ++pem_count;
  }
  if (curlx_dyn_len(&pbuf)) {
    result = curlx_base64_decode(curlx_dyn_ptr(&pbuf), der, der_len);
    curlx_dyn_free(&pbuf);
  } else
    result = CURLE_BAD_CONTENT_ENCODING;
  return result;
}

c_fn CURLcode Curl_pin_peer_pubkey(struct Curl_easy * data, const char * pinnedpubkey, const unsigned char * pubkey, size_t pubkeylen) {
  CURLcode result = CURLE_SSL_PINNEDPUBKEYNOTMATCH;
  if (!pinnedpubkey)
    return CURLE_OK;
  if (!pubkey || !pubkeylen)
    return result;
  if (!strncmp(pinnedpubkey, "sha256//", 8)) {
    CURLcode encode;
    char * cert_hash = ((void *)0);
    const char * pinned_hash;
    const char * end_pos;
    size_t cert_hash_len = 0;
    size_t pinned_hash_len;
    uint8_t * sha256_digest;
    sha256_digest = Curl_cmalloc(32);
    if (!sha256_digest)
      return CURLE_OUT_OF_MEMORY;
    encode = Curl_sha256it(sha256_digest, pubkey, pubkeylen);
    if (!encode)
      encode = curlx_base64_encode(sha256_digest, 32, &cert_hash, &cert_hash_len);
    do {
      Curl_cfree(sha256_digest);
      (sha256_digest) = ((void *)0);
    } while (0);
    if (encode)
      return encode;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, " public key hash: sha256//%s", cert_hash);
    } while (0);
    pinned_hash = pinnedpubkey;
    while (pinned_hash && !strncmp(pinned_hash, "sha256//", ((sizeof(("sha256//"))) - 1))) {
      pinned_hash = pinned_hash + ((sizeof(("sha256//"))) - 1);
      end_pos = (const char *)(strchr(pinned_hash, ';'));
      pinned_hash_len = end_pos ? (size_t)(end_pos - pinned_hash) : strlen(pinned_hash);
      if (cert_hash_len == pinned_hash_len && !memcmp(cert_hash, pinned_hash, cert_hash_len)) {
        do {
        } while (0);
        result = CURLE_OK;
        break;
      }
      do {
      } while (0);
      pinned_hash = end_pos ? (end_pos + 1) : ((void *)0);
    }
    do {
      Curl_cfree(cert_hash);
      (cert_hash) = ((void *)0);
    } while (0);
  } else {
    long filesize;
    size_t size;
    size_t pem_len;
    CURLcode pem_read;
    struct dynbuf buf;
    unsigned char * pem_ptr = ((void *)0);
    size_t left;
    FILE * fp = fopen(pinnedpubkey, "rb");
    if (!fp)
      return result;
    curlx_dyn_init(&buf, (1024 * 1024));
    if (fseek(fp, 0, 2))
      goto end;
    filesize = ftell(fp);
    if (fseek(fp, 0, 0))
      goto end;
    if (filesize < 0 || filesize > (1024 * 1024))
      goto end;
    size = curlx_sotouz((curl_off_t)filesize);
    if (pubkeylen > size)
      goto end;
    left = size;
    do {
      char buffer[1024];
      size_t want = left > (sizeof((buffer))) ? (sizeof((buffer))) : left;
      if (fread(buffer, 1, want, fp) != want)
        goto end;
      if (curlx_dyn_addn(&buf, buffer, want))
        goto end;
      left -= want;
    } while (left);
    if (pubkeylen == size) {
      if (!memcmp(pubkey, curlx_dyn_ptr(&buf), pubkeylen))
        result = CURLE_OK;
      goto end;
    }
    pem_read = pubkey_pem_to_der(curlx_dyn_ptr(&buf), &pem_ptr, &pem_len);
    if (pem_read)
      goto end;
    if (pubkeylen == pem_len && !memcmp(pubkey, pem_ptr, pubkeylen))
      result = CURLE_OK;
    end:
    curlx_dyn_free(&buf);
    do {
      Curl_cfree(pem_ptr);
      (pem_ptr) = ((void *)0);
    } while (0);
    fclose(fp);
  }
  return result;
}

c_fn _Bool Curl_ssl_cert_status_request(void) {
  if (Curl_ssl->cert_status_request)
    return Curl_ssl->cert_status_request();
  return 0;
}

c_fn static int multissl_init(void) {
  if (multissl_setup(((void *)0)))
    return 1;
  if (Curl_ssl->init)
    return Curl_ssl->init();
  return 1;
}

c_fn static CURLcode multissl_random(struct Curl_easy * data, unsigned char * entropy, size_t length) {
  if (multissl_setup(((void *)0)))
    return CURLE_FAILED_INIT;
  return Curl_ssl->random(data, entropy, length);
}

c_fn static CURLcode multissl_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  if (multissl_setup(((void *)0)))
    return CURLE_FAILED_INIT;
  return Curl_ssl->do_connect(cf, data, done);
}

c_fn static CURLcode multissl_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  if (multissl_setup(((void *)0)))
    return CURLE_OK;
  return Curl_ssl->adjust_pollset(cf, data, ps);
}

c_fn static void * multissl_get_internals(struct ssl_connect_data * connssl, CURLINFO info) {
  if (multissl_setup(((void *)0)))
    return ((void *)0);
  return Curl_ssl->get_internals(connssl, info);
}

c_fn static void multissl_close(struct Curl_cfilter * cf, struct Curl_easy * data) {
  if (multissl_setup(((void *)0)))
    return;
  Curl_ssl->close(cf, data);
}

c_fn static CURLcode multissl_recv_plain(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  if (multissl_setup(((void *)0)))
    return CURLE_FAILED_INIT;
  return Curl_ssl->recv_plain(cf, data, buf, len, pnread);
}

c_fn static CURLcode multissl_send_plain(struct Curl_cfilter * cf, struct Curl_easy * data, const void * mem, size_t len, size_t * pnwritten) {
  if (multissl_setup(((void *)0)))
    return CURLE_FAILED_INIT;
  return Curl_ssl->send_plain(cf, data, mem, len, pnwritten);
}

c_global static const struct Curl_ssl Curl_ssl_multi = {
  { CURLSSLBACKEND_NONE, "multi" }, 0, (size_t)-1, multissl_init, ((void *)0), multissl_version, ((void *)0), ((void *)0),
  multissl_random, ((void *)0), multissl_connect, multissl_adjust_pollset, multissl_get_internals, multissl_close, ((void *)0), ((void *)0),
  multissl_recv_plain, multissl_send_plain, ((void *)0)
};

c_global const struct Curl_ssl * Curl_ssl = &Curl_ssl_openssl;

c_global static const struct Curl_ssl * available_backends[2] = { &Curl_ssl_openssl, ((void *)0) };

c_fn void Curl_ssl_cleanup(void) {
  if (init_ssl) {
    if (Curl_ssl->cleanup)
      Curl_ssl->cleanup();
    init_ssl = 0;
  }
}

c_fn static size_t multissl_version(char * buffer, size_t size) {
  static const struct Curl_ssl * selected;
  static char backends[200];
  static size_t backends_len;
  const struct Curl_ssl * current;
  current = Curl_ssl == &Curl_ssl_multi ? available_backends[0] : Curl_ssl;
  if (current != selected) {
    char * p = backends;
    const char * end = backends + (sizeof((backends)));
    int i;
    selected = current;
    backends[0] = '\x00';
    for (i = 0; available_backends[i]; ++i) {
      char vb[200];
      _Bool paren = (selected != available_backends[i]);
      if (available_backends[i]->version(vb, (sizeof((vb))))) {
        p += curl_msnprintf(p, end - p, "%s%s%s%s", (p != backends ? " " : ""), (paren ? "(" : ""), vb, (paren ? ")" : ""));
      }
    }
    backends_len = p - backends;
  }
  if (size) {
    curlx_strcopy(buffer, size, backends, backends_len);
  }
  return 0;
}

c_fn static int multissl_setup(const struct Curl_ssl * backend) {
  int i;
  char * env;
  if (Curl_ssl != &Curl_ssl_multi)
    return 1;
  if (backend) {
    Curl_ssl = backend;
    return 0;
  }
  if (!available_backends[0])
    return 1;
  env = curl_getenv("CURL_SSL_BACKEND");
  if (env) {
    for (i = 0; available_backends[i]; i++) {
      if (curl_strequal(env, available_backends[i]->info.name)) {
        Curl_ssl = available_backends[i];
        Curl_cfree(env);
        return 0;
      }
    }
  }
  Curl_ssl = available_backends[0];
  Curl_cfree(env);
  return 0;
}

c_fn CURLsslset Curl_init_sslset_nolock(curl_sslbackend id, const char * name, const curl_ssl_backend * * * avail) {
  int i;
  if (avail)
    *avail = (const curl_ssl_backend * *)&available_backends;
  if (Curl_ssl != &Curl_ssl_multi)
    return id == Curl_ssl->info.id || (name && curl_strequal(name, Curl_ssl->info.name)) ? CURLSSLSET_OK : CURLSSLSET_UNKNOWN_BACKEND;
  for (i = 0; available_backends[i]; i++) {
    if (available_backends[i]->info.id == id || (name && curl_strequal(available_backends[i]->info.name, name))) {
      multissl_setup(available_backends[i]);
      return CURLSSLSET_OK;
    }
  }
  return CURLSSLSET_UNKNOWN_BACKEND;
}

c_fn void Curl_ssl_peer_cleanup(struct ssl_peer * peer) {
  Curl_peer_unlink(&peer->origin);
  Curl_peer_unlink(&peer->peer);
  do {
    Curl_cfree(peer->sni);
    (peer->sni) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(peer->scache_key);
    (peer->scache_key) = ((void *)0);
  } while (0);
  peer->transport = 0;
  peer->type = CURL_SSL_PEER_DNS;
}

c_fn static ssl_peer_type get_peer_type(const char * hostname) {
  if (hostname && hostname[0]) {
    struct in6_addr addr;
    if (curlx_inet_pton(2, hostname, &addr))
      return CURL_SSL_PEER_IPV4;
    else
      if (curlx_inet_pton(10, hostname, &addr)) {
        return CURL_SSL_PEER_IPV6;
      }
  }
  return CURL_SSL_PEER_DNS;
}

c_fn CURLcode Curl_ssl_peer_init(struct ssl_peer * ssl_peer, struct Curl_peer * origin, struct Curl_peer * peer, struct ssl_filter_config * sslc, const char * tls_id, uint8_t transport) {
  CURLcode result = CURLE_OUT_OF_MEMORY;
  if (!ssl_peer || !origin) {
    do {
    } while (0);
    return CURLE_FAILED_INIT;
  }
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  ssl_peer->transport = transport;
  Curl_peer_link(&ssl_peer->origin, origin);
  Curl_peer_link(&ssl_peer->peer, peer);
  ssl_peer->type = get_peer_type(origin->hostname);
  if (ssl_peer->type == CURL_SSL_PEER_DNS) {
    size_t len = strlen(origin->hostname);
    if (len && (origin->hostname[len - 1] == '.'))
      len.-;
    if (len < (32767 * 2 + 1)) {
      ssl_peer->sni = Curl_ccalloc(1, len + 1);
      if (!ssl_peer->sni)
        goto out;
      Curl_strntolower(ssl_peer->sni, origin->hostname, len);
      ssl_peer->sni[len] = 0;
    }
  }
  result = Curl_ssl_peer_key_make(ssl_peer, sslc, tls_id, &ssl_peer->scache_key);
  out:
  if (result)
    Curl_ssl_peer_cleanup(ssl_peer);
  return result;
}

c_fn static void ssl_cf_destroy(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  if (connssl) {
    connssl->ssl_impl->close(cf, data);
    connssl->state = ssl_connection_none;
    connssl->connecting_state = ssl_connect_1;
    connssl->prefs_checked = 0;
    Curl_ssl_peer_cleanup(&connssl->peer);
    Curl_ssl_session_destroy(connssl->session);
    cf_ctx_free(connssl);
    cf->ctx = ((void *)0);
  }
  cf->connected = 0;
}

c_fn static CURLcode ssl_cf_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  CURLcode result;
  if (cf->connected && (connssl->state != ssl_connection_deferred)) {
    *done = 1;
    return CURLE_OK;
  }
  if (!cf->next || !connssl->peer.origin) {
    *done = 0;
    return CURLE_FAILED_INIT;
  }
  if (!cf->next->connected) {
    result = cf->next->cft->do_connect(cf->next, data, done);
    if (result || !*done)
      return result;
  }
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "cf_connect()");
  } while (0);
  do {
  } while (0);
  *done = 0;
  if (!connssl->prefs_checked) {
    if (!ssl_prefs_check(cf, data)) {
      result = CURLE_SSL_CONNECT_ERROR;
      goto out;
    }
    connssl->prefs_checked = 1;
  }
  result = connssl->ssl_impl->do_connect(cf, data, done);
  if (!result && *done) {
    cf->connected = 1;
    if (connssl->state == ssl_connection_complete) {
      connssl->handshake_done = *Curl_pgrs_now(data);
    }
    if (Curl_tls_keylog_enabled()) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "SSLKEYLOGFILE set, all TLS secrets are logged to '%s'", Curl_tls_keylog_file_name());
      } while (0);
    }
    do {
    } while (0);
    do {
    } while (0);
  }
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "cf_connect() -> %d, done=%d", (int)result, *done);
  } while (0);
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  return result;
}

c_fn static CURLcode ssl_cf_set_earlydata(struct Curl_cfilter * cf, struct Curl_easy * data, const void * buf, size_t blen) {
  struct ssl_connect_data * connssl = cf->ctx;
  size_t nwritten = 0;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  do {
  } while (0);
  if (blen) {
    if (blen > connssl->earlydata_max)
      blen = connssl->earlydata_max;
    result = Curl_bufq_write(&connssl->earlydata, buf, blen, &nwritten);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "ssl_cf_set_earlydata(len=%zu) -> %zu", blen, nwritten);
    } while (0);
    if (result)
      return result;
  }
  return CURLE_OK;
}

c_fn static CURLcode ssl_cf_connect_deferred(struct Curl_cfilter * cf, struct Curl_easy * data, const void * buf, size_t blen, _Bool * done) {
  struct ssl_connect_data * connssl = cf->ctx;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  *done = 0;
  if (connssl->earlydata_state == ssl_earlydata_await) {
    result = ssl_cf_set_earlydata(cf, data, buf, blen);
    if (result)
      return result;
    connssl->earlydata_state = ssl_earlydata_sending;
    connssl->earlydata_skip = Curl_bufq_len(&connssl->earlydata);
  }
  result = ssl_cf_connect(cf, data, done);
  if (result) {
    Curl_conncontrol(((cf)->chain->conn), 1);
  } else
    if (*done) {
      if (!connssl->stats_reported && (cf->cft == &Curl_cft_ssl)) {
        Curl_pgrsTimeWas(data, TIMER_APPCONNECT, connssl->handshake_done);
        connssl->stats_reported = 1;
      }
      switch (connssl->earlydata_state) {
      case ssl_earlydata_none:
        break;
      case ssl_earlydata_accepted:
        if (!Curl_ssl_cf_is_proxy(cf))
          Curl_pgrsEarlyData(data, (curl_off_t)connssl->earlydata_skip);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Server accepted %zu bytes of TLS early data.", connssl->earlydata_skip);
      } while (0);
      break;
      case ssl_earlydata_rejected:
        if (!Curl_ssl_cf_is_proxy(cf))
          Curl_pgrsEarlyData(data, -(curl_off_t)connssl->earlydata_skip);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Server rejected TLS early data.");
      } while (0);
      connssl->earlydata_skip = 0;
      break;
      default:
        do {
        } while (0);
      break;
      }
    }
  return result;
}

c_fn static _Bool ssl_cf_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  _Bool pending;
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  if (connssl->ssl_impl->data_pending && connssl->ssl_impl->data_pending(cf, data))
    pending = 1;
  else
    pending = cf->next->cft->has_data_pending(cf->next, data);
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  return pending;
}

c_fn static CURLcode ssl_cf_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t blen, _Bool eos, size_t * pnwritten) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  CURLcode result = CURLE_OK;
  (void)eos;
  *pnwritten = 0;
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  if (connssl->state == ssl_connection_deferred) {
    _Bool done = 0;
    result = ssl_cf_connect_deferred(cf, data, buf, blen, &done);
    if (result)
      goto out;
    else
      if (!done) {
        result = CURLE_AGAIN;
        goto out;
      }
    do {
    } while (0);
  }
  if (connssl->earlydata_skip) {
    *pnwritten = ((connssl->earlydata_skip) < (blen) ? (connssl->earlydata_skip) : (blen));
    connssl->earlydata_skip -= *pnwritten;
    result = CURLE_OK;
    goto out;
  }
  if (blen > 0) {
    size_t nwritten;
    result = connssl->ssl_impl->send_plain(cf, data, buf, blen, &nwritten);
    if (!result)
      *pnwritten += nwritten;
  }
  out:
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  return result;
}

c_fn static CURLcode ssl_cf_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  CURLcode result = CURLE_OK;
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  *pnread = 0;
  if (connssl->state == ssl_connection_deferred) {
    _Bool done = 0;
    result = ssl_cf_connect_deferred(cf, data, ((void *)0), 0, &done);
    if (result)
      goto out;
    else
      if (!done) {
        result = CURLE_AGAIN;
        goto out;
      }
    do {
    } while (0);
  }
  result = connssl->ssl_impl->recv_plain(cf, data, buf, len, pnread);
  out:
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  return result;
}

c_fn static CURLcode ssl_cf_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct ssl_connect_data * connssl = cf->ctx;
  CURLcode result = CURLE_OK;
  *done = 1;
  if (cf->connected && (connssl->state == ssl_connection_complete) && !cf->shutdown && Curl_ssl->shut_down) {
    struct cf_call_data save;
    do {
      (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
      ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
    } while (0);
    result = connssl->ssl_impl->shut_down(cf, data, 1, done);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "cf_shutdown -> %d, done=%d", (int)result, *done);
    } while (0);
    do {
      ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
    } while (0);
    cf->shutdown = (result || *done);
  }
  return result;
}

c_fn static CURLcode ssl_cf_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  CURLcode result;
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  result = connssl->ssl_impl->adjust_pollset(cf, data, ps);
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  return result;
}

c_fn static CURLcode ssl_cf_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2) {
  struct ssl_connect_data * connssl = cf->ctx;
  switch (query) {
  case 12:
  case 13:
    if (!Curl_ssl_cf_is_proxy(cf)) {
      struct curl_tlssessioninfo * info = pres2;
      struct cf_call_data save;
      do {
        (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
        ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
      } while (0);
      info->backend = Curl_ssl_backend();
      info->internals = connssl->ssl_impl->get_internals(cf->ctx, (query == 12) ? CURLINFO_TLS_SSL_PTR : CURLINFO_TLS_SESSION);
      do {
        ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
      } while (0);
      return CURLE_OK;
    }
  break;
  case 15:
    {
      const char * * palpn = pres2;
      do {
      } while (0);
      *palpn = connssl->negotiated.alpn;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "query ALPN: returning '%s'", *palpn);
      } while (0);
      return CURLE_OK;
    }
  default:
    break;
  }
  return cf->next ? cf->next->cft->query(cf->next, data, query, pres1, pres2) : CURLE_UNKNOWN_OPTION;
}

c_fn static CURLcode ssl_cf_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2) {
  struct ssl_connect_data * connssl = cf->ctx;
  (void)arg1;
  (void)arg2;
  (void)data;
  switch (event) {
  case (256 + 0):
    if (connssl->negotiated.alpn && (_Bool)(cf)->chain->primary) {
      if (!strcmp("http/1.1", connssl->negotiated.alpn))
        (cf)->chain->conn->httpversion_seen = 11;
      else
        if (!strcmp("h2", connssl->negotiated.alpn))
          (cf)->chain->conn->httpversion_seen = 20;
        else
          if (!strcmp("h3", connssl->negotiated.alpn))
            (cf)->chain->conn->httpversion_seen = 30;
    }
  break;
  case (256 + 3):
    if (cf->connected && !connssl->stats_reported && (cf->cft == &Curl_cft_ssl) && (connssl->handshake_done.tv_sec || connssl->handshake_done.tv_usec)) {
      Curl_pgrsTimeWas(data, TIMER_APPCONNECT, connssl->handshake_done);
      connssl->stats_reported = 1;
    }
  break;
  }
  return CURLE_OK;
}

c_global struct Curl_cftype Curl_cft_ssl = {
  "SSL", (1 << 1), 0, ssl_cf_destroy, ssl_cf_connect, ssl_cf_shutdown, ssl_cf_adjust_pollset, ssl_cf_data_pending,
  ssl_cf_send, ssl_cf_recv, ssl_cf_cntrl, Curl_cf_def_conn_is_alive, Curl_cf_def_conn_keep_alive, ssl_cf_query
};

c_global struct Curl_cftype Curl_cft_ssl_proxy = {
  "SSL-PROXY", (1 << 1) | (1 << 3), 0, ssl_cf_destroy, ssl_cf_connect, ssl_cf_shutdown, ssl_cf_adjust_pollset, ssl_cf_data_pending,
  ssl_cf_send, ssl_cf_recv, Curl_cf_def_cntrl, Curl_cf_def_conn_is_alive, Curl_cf_def_conn_keep_alive, ssl_cf_query
};

c_fn static CURLcode cf_ssl_create(struct Curl_cfilter * * pcf, struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf = ((void *)0);
  struct ssl_connect_data * ctx;
  CURLcode result;
  do {
  } while (0);
  ctx = cf_ctx_new(data, alpn_get_spec(data->state.http_neg.wanted, data->state.http_neg.preferred, (_Bool)data->state.http_neg.only_10, (_Bool)conn->bits.tls_enable_alpn));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = Curl_cf_create(&cf, &Curl_cft_ssl, ctx);
  out:
  if (result)
    cf_ctx_free(ctx);
  *pcf = result ? ((void *)0) : cf;
  return result;
}

c_fn static CURLcode cf_ssl_peer_init(struct Curl_cfilter * cf, struct Curl_peer * origin, struct Curl_peer * peer, struct ssl_filter_config * sslc) {
  struct ssl_connect_data * connssl = cf->ctx;
  char tls_id[80];
  connssl->ssl_impl->version(tls_id, (sizeof((tls_id))) - 1);
  return Curl_ssl_peer_init(&connssl->peer, origin, peer, sslc, tls_id, 3);
}

c_fn CURLcode Curl_ssl_cfilter_add(struct Curl_easy * data, struct Curl_peer * origin, struct Curl_cfchain * chain) {
  struct connectdata * conn = chain->conn;
  struct Curl_cfilter * cf;
  struct Curl_peer * peer = Curl_cfchain_get_via_peer(chain);
  CURLcode result;
  result = cf_ssl_create(&cf, data, conn);
  if (!result)
    result = cf_ssl_peer_init(cf, origin, peer, &conn->ssl_config);
  if (!result)
    Curl_cfchain_add(chain, cf);
  else
    if (cf)
      Curl_conn_cf_discard_chain(&cf, data);
  return result;
}

c_fn CURLcode Curl_ssl_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer) {
  struct Curl_cfilter * cf;
  CURLcode result;
  result = cf_ssl_create(&cf, data, (cf_at)->chain->conn);
  if (!result)
    result = cf_ssl_peer_init(cf, origin, peer, &(cf_at)->chain->conn->ssl_config);
  if (!result) {
    Curl_conn_cf_insert_after(cf_at, cf);
  } else
    if (cf)
      Curl_conn_cf_discard_chain(&cf, data);
  return result;
}

c_fn static CURLcode cf_ssl_proxy_create(struct Curl_cfilter * * pcf, struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf = ((void *)0);
  struct ssl_connect_data * ctx;
  CURLcode result;
  _Bool use_alpn = (_Bool)data->set.ssl_enable_alpn;
  http_majors wanted = (1 << 0);
  (void)conn;
  ctx = cf_ctx_new(data, alpn_get_spec(wanted, 0, 0, use_alpn));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = Curl_cf_create(&cf, &Curl_cft_ssl_proxy, ctx);
  out:
  if (result)
    cf_ctx_free(ctx);
  *pcf = result ? ((void *)0) : cf;
  return result;
}

c_fn CURLcode Curl_cf_ssl_proxy_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * peer) {
  struct Curl_cfilter * cf;
  CURLcode result;
  result = cf_ssl_proxy_create(&cf, data, (cf_at)->chain->conn);
  if (!result)
    result = cf_ssl_peer_init(cf, peer, ((void *)0), &(cf_at)->chain->conn->proxy_ssl_config);
  if (!result)
    Curl_conn_cf_insert_after(cf_at, cf);
  else
    if (cf)
      Curl_conn_cf_discard_chain(&cf, data);
  return result;
}

c_fn _Bool Curl_ssl_supports(struct Curl_easy * data, unsigned int ssl_option) {
  (void)data;
  return (Curl_ssl->supports & ssl_option);
}

c_fn static CURLcode vtls_shutdown_blocking(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool send_shutdown, _Bool * done) {
  struct ssl_connect_data * connssl = cf->ctx;
  struct cf_call_data save;
  CURLcode result = CURLE_OK;
  timediff_t timeout_ms;
  int what;
  int loop = 10;
  if (cf->shutdown) {
    *done = 1;
    return CURLE_OK;
  }
  do {
    (save) = ((struct ssl_connect_data *)(cf)->ctx)->call_data;
    ((struct ssl_connect_data *)(cf)->ctx)->call_data.data = (struct Curl_easy *)((void *)(uintptr_t)(const void *)(data));
  } while (0);
  *done = 0;
  while (!result && !*done && loop.-) {
    timeout_ms = Curl_cshutdn_timeleft_ms(data, cf->chain);
    if (timeout_ms < 0) {
      Curl_failf(data, "SSL shutdown timeout");
      result = CURLE_OPERATION_TIMEDOUT;
      goto out;
    }
    result = connssl->ssl_impl->shut_down(cf, data, send_shutdown, done);
    if (result || *done)
      goto out;
    if (connssl->io_need) {
      what = Curl_conn_cf_poll(cf, data, timeout_ms);
      if (what < 0) {
        Curl_failf(data, "select/poll on SSL socket, errno: %d", (*__errno_location()));
        result = CURLE_RECV_ERROR;
        goto out;
      } else
        if (what == 0) {
          Curl_failf(data, "SSL shutdown timeout");
          result = CURLE_OPERATION_TIMEDOUT;
          goto out;
        }
    }
  }
  out:
  do {
    ((struct ssl_connect_data *)(cf)->ctx)->call_data = (save);
  } while (0);
  cf->shutdown = (result || *done);
  return result;
}

c_fn CURLcode Curl_ssl_cfilter_remove(struct Curl_easy * data, _Bool send_shutdown) {
  struct Curl_cfilter * cf;
  struct Curl_cfilter * head;
  CURLcode result = CURLE_OK;
  head = data->conn ? data->conn->chain.cf : ((void *)0);
  for (cf = head; cf; cf = cf->next) {
    if (cf->cft == &Curl_cft_ssl) {
      _Bool done;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "shutdown and remove SSL, start");
      } while (0);
      Curl_cshutdn_start_timer(data, cf->chain, 0);
      result = vtls_shutdown_blocking(cf, data, send_shutdown, &done);
      Curl_cshutdn_clear_timer(cf->chain);
      if (!result && !done)
        result = CURLE_SSL_SHUTDOWN_FAILED;
      Curl_conn_cf_discard(&cf, data);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "shutdown and remove SSL, done -> %d", (int)result);
      } while (0);
      break;
    }
  }
  return result;
}

c_fn _Bool Curl_ssl_cf_is_proxy(struct Curl_cfilter * cf) {
  return (cf->cft->flags & (1 << 1)) && (cf->cft->flags & (1 << 3));
}

c_fn struct ssl_easy_config * Curl_ssl_cf_get_easy_config(struct Curl_cfilter * cf, struct Curl_easy * data) {
  return Curl_ssl_cf_is_proxy(cf) ? &data->set.proxy_ssl : &data->set.ssl;
}

c_fn struct ssl_filter_config * Curl_ssl_cf_get_filter_config(struct Curl_cfilter * cf) {
  return Curl_ssl_cf_is_proxy(cf) ? &(cf)->chain->conn->proxy_ssl_config : &(cf)->chain->conn->ssl_config;
}

c_fn CURLcode Curl_alpn_to_proto_buf(struct alpn_proto_buf * buf, const struct alpn_spec * spec) {
  size_t i;
  size_t len;
  int off = 0;
  unsigned char blen;
  memset(buf, 0, (sizeof((*buf))));
  for (i = 0; spec && i < spec->count; ++i) {
    len = strlen(spec->entries[i]);
    if (len >= 10)
      return CURLE_FAILED_INIT;
    blen = (unsigned char)len;
    if (off + blen + 1 >= (int)(sizeof((buf->data))))
      return CURLE_FAILED_INIT;
    buf->data[off++] = blen;
    memcpy(buf->data + off, spec->entries[i], blen);
    off += blen;
  }
  buf->len = off;
  return CURLE_OK;
}

c_fn CURLcode Curl_alpn_to_proto_str(struct alpn_proto_buf * buf, const struct alpn_spec * spec) {
  size_t i;
  size_t len;
  size_t off = 0;
  memset(buf, 0, (sizeof((*buf))));
  for (i = 0; spec && i < spec->count; ++i) {
    len = strlen(spec->entries[i]);
    if (len >= 10)
      return CURLE_FAILED_INIT;
    if (off + len + 2 >= (sizeof((buf->data))))
      return CURLE_FAILED_INIT;
    if (off)
      buf->data[off++] = ',';
    memcpy(buf->data + off, spec->entries[i], len);
    off += len;
  }
  buf->data[off] = '\x00';
  buf->len = (int)off;
  return CURLE_OK;
}

c_fn _Bool Curl_alpn_contains_proto(const struct alpn_spec * spec, const char * proto) {
  size_t i;
  size_t plen = proto ? strlen(proto) : 0;
  for (i = 0; spec && plen && i < spec->count; ++i) {
    size_t slen = strlen(spec->entries[i]);
    if ((slen == plen) && !memcmp(proto, spec->entries[i], plen))
      return 1;
  }
  return 0;
}

c_fn void Curl_alpn_restrict_to(struct alpn_spec * spec, const char * proto) {
  size_t plen = strlen(proto);
  do {
  } while (0);
  if (plen < (sizeof((spec->entries[0])))) {
    memcpy(spec->entries[0], proto, plen + 1);
    spec->count = 1;
  }
}

c_fn void Curl_alpn_copy(struct alpn_spec * dest, const struct alpn_spec * src) {
  if (src)
    memcpy(dest, src, (sizeof((*dest))));
  else
    memset(dest, 0, (sizeof((*dest))));
}

c_fn CURLcode Curl_alpn_set_negotiated(struct Curl_cfilter * cf, struct Curl_easy * data, struct ssl_connect_data * connssl, const unsigned char * proto, size_t proto_len) {
  CURLcode result = CURLE_OK;
  (void)cf;
  if (connssl->negotiated.alpn) {
    if (!proto_len) {
      Curl_failf(data, "ALPN: asked for '%s' from previous session, but server did not confirm it. Refusing to continue.", connssl->negotiated.alpn);
      result = CURLE_SSL_CONNECT_ERROR;
      goto out;
    } else
      if (!proto) {
        do {
        } while (0);
        result = CURLE_SSL_CONNECT_ERROR;
        goto out;
      } else
        if ((strlen(connssl->negotiated.alpn) != proto_len) || memcmp(connssl->negotiated.alpn, proto, proto_len)) {
          Curl_failf(data, "ALPN: asked for '%s' from previous session, but server selected '%.*s'. Refusing to continue.", connssl->negotiated.alpn, (int)proto_len, proto);
          result = CURLE_SSL_CONNECT_ERROR;
          goto out;
        }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "ALPN: server confirmed to use '%s'", connssl->negotiated.alpn);
    } while (0);
    goto out;
  }
  if (proto && proto_len) {
    if ((const void *)(memchr(proto, '\x00', proto_len))) {
      Curl_failf(data, "ALPN: server selected protocol contains NUL. Refusing to continue.");
      result = CURLE_SSL_CONNECT_ERROR;
      goto out;
    }
    connssl->negotiated.alpn = curlx_memdup0((const char *)proto, proto_len);
    if (!connssl->negotiated.alpn)
      return CURLE_OUT_OF_MEMORY;
  }
  if (proto && proto_len) {
    if (connssl->state == ssl_connection_deferred)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "ALPN: deferred handshake for early data using '%.*s'.", (int)proto_len, proto);
      } while (0);
    else
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "ALPN: server accepted %.*s", (int)proto_len, proto);
      } while (0);
  } else {
    if (connssl->state == ssl_connection_deferred)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "ALPN: deferred handshake for early data without specific protocol.");
      } while (0);
    else
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "ALPN: server did not agree on a protocol. Uses default.");
      } while (0);
  }
  out:
  return result;
}

c_fn CURLcode Curl_on_session_reuse(struct Curl_cfilter * cf, struct Curl_easy * data, struct alpn_spec * alpns, struct Curl_ssl_session * scs, _Bool * do_early_data, _Bool early_data_allowed) {
  struct ssl_connect_data * connssl = cf->ctx;
  CURLcode result = CURLE_OK;
  *do_early_data = 0;
  if (!early_data_allowed) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SSL session does not allow earlydata");
    } while (0);
  } else
    if (!Curl_alpn_contains_proto(alpns, scs->alpn)) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SSL session has different ALPN, no early data");
      } while (0);
    } else {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "SSL session allows %zu bytes of early data, reusing ALPN '%s'", connssl->earlydata_max, scs->alpn);
      } while (0);
      connssl->earlydata_state = ssl_earlydata_await;
      connssl->state = ssl_connection_deferred;
      result = Curl_alpn_set_negotiated(cf, data, connssl, (const unsigned char *)scs->alpn, scs->alpn ? strlen(scs->alpn) : 0);
      *do_early_data = !result;
    }
  return result;
}

c_fn struct Curl_ssl_session * Curl_ssl_get_primary_session(struct Curl_easy * data, const struct Curl_cftype * cft) {
  if (data->conn && ((cft == &Curl_cft_ssl) || (cft == &Curl_cft_ssl_proxy))) {
    struct Curl_cfilter * cf1 = data->conn->chain.cf;
    for (; cf1; cf1 = cf1->next) {
      if (cf1->cft == cft)
        break;
    }
    if (cf1) {
      struct ssl_connect_data * connssl = cf1->ctx;
      if (connssl)
        return connssl->session;
    }
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Curl.LibVtls.Vtls
