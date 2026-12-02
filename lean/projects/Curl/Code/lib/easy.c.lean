import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Easy

open C99

c_tu_begin sourceTU "lib/easy.c"

c_include "stdarg.h"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __clock_t;

c_typedef long __time_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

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

c_fwd struct __va_list_tag;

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz(curl_off_t sonum);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_realloc_callback)(void *, size_t);

c_typedef char * (*curl_strdup_callback)(const char *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_malloc_callback Curl_cmalloc;

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_realloc_callback Curl_crealloc;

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

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "void curl_free(void *) __attribute__((visibility(\"default\")));"
c_proto void curl_free(void * p);

c_pp "CURLcode curl_global_init(long) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_global_init(long flags);

c_pp "CURLcode curl_global_init_mem(long, curl_malloc_callback, curl_free_callback, curl_realloc_callback, curl_strdup_callback, curl_calloc_callback) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_global_init_mem(long flags, curl_malloc_callback m, curl_free_callback f, curl_realloc_callback r, curl_strdup_callback s, curl_calloc_callback c);

c_pp "void curl_global_cleanup(void) __attribute__((visibility(\"default\")));"
c_proto void curl_global_cleanup(void);

c_pp "CURLcode curl_global_trace(const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_global_trace(const char * config);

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

c_pp "CURLsslset curl_global_sslset(curl_sslbackend, const char *, const curl_ssl_backend ***) __attribute__((visibility(\"default\")));"
c_proto CURLsslset curl_global_sslset(curl_sslbackend id, const char * name, const curl_ssl_backend * * * avail);

c_struct curl_certinfo {
  int num_of_certs;
  struct curl_slist * * certinfo;
};

c_struct curl_tlssessioninfo {
  curl_sslbackend backend;
  void * internals;
};

c_typedef enum { CURLINFO_NONE, CURLINFO_EFFECTIVE_URL = 1048576 + 1, CURLINFO_RESPONSE_CODE = 2097152 + 2, CURLINFO_TOTAL_TIME = 3145728 + 3, CURLINFO_NAMELOOKUP_TIME = 3145728 + 4, CURLINFO_CONNECT_TIME = 3145728 + 5, CURLINFO_PRETRANSFER_TIME = 3145728 + 6, CURLINFO_SIZE_UPLOAD = 3145728 + 7, CURLINFO_SIZE_UPLOAD_T = 6291456 + 7, CURLINFO_SIZE_DOWNLOAD = 3145728 + 8, CURLINFO_SIZE_DOWNLOAD_T = 6291456 + 8, CURLINFO_SPEED_DOWNLOAD = 3145728 + 9, CURLINFO_SPEED_DOWNLOAD_T = 6291456 + 9, CURLINFO_SPEED_UPLOAD = 3145728 + 10, CURLINFO_SPEED_UPLOAD_T = 6291456 + 10, CURLINFO_HEADER_SIZE = 2097152 + 11, CURLINFO_REQUEST_SIZE = 2097152 + 12, CURLINFO_SSL_VERIFYRESULT = 2097152 + 13, CURLINFO_FILETIME = 2097152 + 14, CURLINFO_FILETIME_T = 6291456 + 14, CURLINFO_CONTENT_LENGTH_DOWNLOAD = 3145728 + 15, CURLINFO_CONTENT_LENGTH_DOWNLOAD_T = 6291456 + 15, CURLINFO_CONTENT_LENGTH_UPLOAD = 3145728 + 16, CURLINFO_CONTENT_LENGTH_UPLOAD_T = 6291456 + 16, CURLINFO_STARTTRANSFER_TIME = 3145728 + 17, CURLINFO_CONTENT_TYPE = 1048576 + 18, CURLINFO_REDIRECT_TIME = 3145728 + 19, CURLINFO_REDIRECT_COUNT = 2097152 + 20, CURLINFO_PRIVATE = 1048576 + 21, CURLINFO_HTTP_CONNECTCODE = 2097152 + 22, CURLINFO_HTTPAUTH_AVAIL = 2097152 + 23, CURLINFO_PROXYAUTH_AVAIL = 2097152 + 24, CURLINFO_OS_ERRNO = 2097152 + 25, CURLINFO_NUM_CONNECTS = 2097152 + 26, CURLINFO_SSL_ENGINES = 4194304 + 27, CURLINFO_COOKIELIST = 4194304 + 28, CURLINFO_LASTSOCKET = 2097152 + 29, CURLINFO_FTP_ENTRY_PATH = 1048576 + 30, CURLINFO_REDIRECT_URL = 1048576 + 31, CURLINFO_PRIMARY_IP = 1048576 + 32, CURLINFO_APPCONNECT_TIME = 3145728 + 33, CURLINFO_CERTINFO = 4194304 + 34, CURLINFO_CONDITION_UNMET = 2097152 + 35, CURLINFO_RTSP_SESSION_ID = 1048576 + 36, CURLINFO_RTSP_CLIENT_CSEQ = 2097152 + 37, CURLINFO_RTSP_SERVER_CSEQ = 2097152 + 38, CURLINFO_RTSP_CSEQ_RECV = 2097152 + 39, CURLINFO_PRIMARY_PORT = 2097152 + 40, CURLINFO_LOCAL_IP = 1048576 + 41, CURLINFO_LOCAL_PORT = 2097152 + 42, CURLINFO_TLS_SESSION = 4194304 + 43, CURLINFO_ACTIVESOCKET = 5242880 + 44, CURLINFO_TLS_SSL_PTR = 4194304 + 45, CURLINFO_HTTP_VERSION = 2097152 + 46, CURLINFO_PROXY_SSL_VERIFYRESULT = 2097152 + 47, CURLINFO_PROTOCOL = 2097152 + 48, CURLINFO_SCHEME = 1048576 + 49, CURLINFO_TOTAL_TIME_T = 6291456 + 50, CURLINFO_NAMELOOKUP_TIME_T = 6291456 + 51, CURLINFO_CONNECT_TIME_T = 6291456 + 52, CURLINFO_PRETRANSFER_TIME_T = 6291456 + 53, CURLINFO_STARTTRANSFER_TIME_T = 6291456 + 54, CURLINFO_REDIRECT_TIME_T = 6291456 + 55, CURLINFO_APPCONNECT_TIME_T = 6291456 + 56, CURLINFO_RETRY_AFTER = 6291456 + 57, CURLINFO_EFFECTIVE_METHOD = 1048576 + 58, CURLINFO_PROXY_ERROR = 2097152 + 59, CURLINFO_REFERER = 1048576 + 60, CURLINFO_CAINFO = 1048576 + 61, CURLINFO_CAPATH = 1048576 + 62, CURLINFO_XFER_ID = 6291456 + 63, CURLINFO_CONN_ID = 6291456 + 64, CURLINFO_QUEUE_TIME_T = 6291456 + 65, CURLINFO_USED_PROXY = 2097152 + 66, CURLINFO_POSTTRANSFER_TIME_T = 6291456 + 67, CURLINFO_EARLYDATA_SENT_T = 6291456 + 68, CURLINFO_HTTPAUTH_USED = 2097152 + 69, CURLINFO_PROXYAUTH_USED = 2097152 + 70, CURLINFO_SIZE_DELIVERED = 6291456 + 71, CURLINFO_LASTONE = 71 } CURLINFO;

c_pp "CURLcode curl_easy_pause(CURL *, int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_pause(CURL * curl, int action);

c_pp "CURLcode curl_easy_ssls_import(CURL *, const char *, const unsigned char *, size_t, const unsigned char *, size_t) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_ssls_import(CURL * curl, const char * session_key, const unsigned char * shmac, size_t shmac_len, const unsigned char * sdata, size_t sdata_len);

c_typedef_fn CURLcode curl_ssls_export_cb(CURL *, void *, const char *, const unsigned char *, size_t, const unsigned char *, size_t, curl_off_t, int, const char *, size_t);

c_pp "CURLcode curl_easy_ssls_export(CURL *, curl_ssls_export_cb *, void *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_ssls_export(CURL * curl, curl_ssls_export_cb * export_fn, void * userptr);

c_struct curl_blob {
  void * data;
  size_t len;
  unsigned int flags;
};

c_pp "CURL * curl_easy_init(void) __attribute__((visibility(\"default\")));"
c_proto CURL * curl_easy_init(void);

c_pp "CURLcode curl_easy_perform(CURL *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_perform(CURL * curl);

c_pp "void curl_easy_cleanup(CURL *) __attribute__((visibility(\"default\")));"
c_proto void curl_easy_cleanup(CURL * curl);

c_pp "CURLcode curl_easy_getinfo(CURL *, CURLINFO, ...) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_getinfo(CURL * curl, CURLINFO info, ...);

c_pp "CURL * curl_easy_duphandle(CURL *) __attribute__((visibility(\"default\")));"
c_proto CURL * curl_easy_duphandle(CURL * curl);

c_pp "void curl_easy_reset(CURL *) __attribute__((visibility(\"default\")));"
c_proto void curl_easy_reset(CURL * curl);

c_pp "CURLcode curl_easy_recv(CURL *, void *, size_t, size_t *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_recv(CURL * curl, void * buffer, size_t buflen, size_t * n);

c_pp "CURLcode curl_easy_send(CURL *, const void *, size_t, size_t *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_send(CURL * curl, const void * buffer, size_t buflen, size_t * n);

c_pp "CURLcode curl_easy_upkeep(CURL *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_upkeep(CURL * curl);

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

c_typedef struct CURLMsg CURLMsg;

c_struct curl_waitfd {
  curl_socket_t fd;
  short events;
  short revents;
};

c_pp "CURLMcode curl_multi_poll(CURLM *, struct curl_waitfd *, unsigned int, int, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_poll(CURLM * m, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret);

c_pp "CURLMcode curl_multi_perform(CURLM *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_perform(CURLM * m, int * running_handles);

c_pp "CURLMcode curl_multi_cleanup(CURLM *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_cleanup(CURLM * m);

c_pp "CURLMsg * curl_multi_info_read(CURLM *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMsg * curl_multi_info_read(CURLM * m, int * msgs_in_queue);

c_typedef int (*curl_socket_callback)(CURL *, curl_socket_t, int, void *, void *);

c_typedef int (*curl_multi_timer_callback)(CURLM *, long, void *);

c_typedef enum { CURLMOPT_SOCKETFUNCTION = ((20000) + (1)), CURLMOPT_SOCKETDATA = ((10000) + (2)), CURLMOPT_PIPELINING = ((0) + (3)), CURLMOPT_TIMERFUNCTION = ((20000) + (4)), CURLMOPT_TIMERDATA = ((10000) + (5)), CURLMOPT_MAXCONNECTS = ((0) + (6)), CURLMOPT_MAX_HOST_CONNECTIONS = ((0) + (7)), CURLMOPT_MAX_PIPELINE_LENGTH = ((0) + (8)), CURLMOPT_CONTENT_LENGTH_PENALTY_SIZE = ((30000) + (9)), CURLMOPT_CHUNK_LENGTH_PENALTY_SIZE = ((30000) + (10)), CURLMOPT_PIPELINING_SITE_BL = ((10000) + (11)), CURLMOPT_PIPELINING_SERVER_BL = ((10000) + (12)), CURLMOPT_MAX_TOTAL_CONNECTIONS = ((0) + (13)), CURLMOPT_PUSHFUNCTION = ((20000) + (14)), CURLMOPT_PUSHDATA = ((10000) + (15)), CURLMOPT_MAX_CONCURRENT_STREAMS = ((0) + (16)), CURLMOPT_NETWORK_CHANGED = ((0) + (17)), CURLMOPT_NOTIFYFUNCTION = ((20000) + (18)), CURLMOPT_NOTIFYDATA = ((10000) + (19)), CURLMOPT_RESOLVE_THREADS_MAX = ((0) + (20)), CURLMOPT_QUICK_EXIT = ((0) + (21)), CURLMOPT_LASTENTRY } CURLMoption;

c_pp "CURLMcode curl_multi_setopt(CURLM *, CURLMoption, ...) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_setopt(CURLM * m, CURLMoption option, ...);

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

c_union sigval {
  int sival_int;
  void * sival_ptr;
};

c_typedef union sigval __sigval_t;

c_typedef struct {
  int si_signo;
  int si_errno;
  int si_code;
  int __pad0;
  union {
    int _pad[28];
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
    } _kill;
    struct {
      int si_tid;
      int si_overrun;
      __sigval_t si_sigval;
    } _timer;
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
      __sigval_t si_sigval;
    } _rt;
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
      int si_status;
      __clock_t si_utime;
      __clock_t si_stime;
    } _sigchld;
    struct {
      void * si_addr;
      short si_addr_lsb;
      union {
        struct {
          void * _lower;
          void * _upper;
        } _addr_bnd;
        __uint32_t _pkey;
      } _bounds;
    } _sigfault;
    struct {
      long si_band;
      int si_fd;
    } _sigpoll;
    struct {
      void * _call_addr;
      int _syscall;
      unsigned int _arch;
    } _sigsys;
  } _sifields;
} siginfo_t;

c_typedef void (*__sighandler_t)(int);

c_struct sigaction {
  union {
    __sighandler_t sa_handler;
    void (*sa_sigaction)(int, siginfo_t *, void *);
  } __sigaction_handler;
  __sigset_t sa_mask;
  int sa_flags;
  void (*sa_restorer)(void);
};

c_pp "extern int sigaction(int, const struct sigaction *restrict, struct sigaction *restrict) __attribute__((nothrow));"
c_proto extern int sigaction(int __sig, const struct sigaction * __act, struct sigaction * __oact);

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_typedef enum { CURL_EAPI_FN_easy_cleanup, CURL_EAPI_FN_easy_duphandle, CURL_EAPI_FN_easy_getinfo, CURL_EAPI_FN_easy_header, CURL_EAPI_FN_easy_nextheader, CURL_EAPI_FN_easy_pause, CURL_EAPI_FN_easy_perform_ev, CURL_EAPI_FN_easy_perform, CURL_EAPI_FN_easy_recv, CURL_EAPI_FN_easy_reset, CURL_EAPI_FN_easy_send, CURL_EAPI_FN_easy_setopt, CURL_EAPI_FN_easy_ssls_export, CURL_EAPI_FN_easy_ssls_import, CURL_EAPI_FN_easy_upkeep, CURL_EAPI_FN_ws_recv, CURL_EAPI_FN_ws_send, CURL_EAPI_FN_ws_start_frame, CURL_EAPI_FN_LAST } Curl_eapi_fn;

c_struct Curl_eapi_stack {
  uint16_t count;
  uint16_t calls[7];
};

c_fwd struct Curl_easy;

c_struct Curl_eapi_guard {
  struct Curl_easy * data;
  uint16_t depth;
};

c_proto _Bool Curl_eapi_enter(struct Curl_eapi_guard * guard, CURL * curl, Curl_eapi_fn fn, CURLcode * presult);

c_proto void Curl_eapi_leave(struct Curl_eapi_guard * guard);

c_struct Curl_mapi_stack {
  uint8_t count;
  uint8_t calls[15];
};

c_proto _Bool Curl_api_is_in_callback(struct Curl_easy * data);

c_fwd struct Curl_multi;

c_proto _Bool Curl_api_multi_is_in_callback(struct Curl_multi * multi);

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

c_proto void Curl_llist_init(struct Curl_llist * l, Curl_llist_dtor dtor);

c_struct CookieInfo {
  struct Curl_llist cookielist[63];
  curl_off_t next_expiration;
  unsigned int numcookies;
  unsigned int lastct;
  curl_bit running : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_proto struct CookieInfo * Curl_cookie_init(void);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef _Atomic(int) atomic_int;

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

c_proto CURLcode Curl_conn_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_conn_send(struct Curl_easy * data, const void * buf, size_t len, _Bool eos, size_t * pnwritten);

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto void Curl_bufref_init(struct bufref * br);

c_proto void Curl_bufref_set(struct bufref * br, const void * ptr, size_t len, void (*dtor)(void *));

c_proto const char * Curl_bufref_ptr(const struct bufref * br);

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

c_proto void curlx_dyn_init(struct dynbuf * s, size_t toobig);

c_proto void curlx_dyn_free(struct dynbuf * s);

c_fwd struct connectdata;

c_fwd struct Curl_cwtype;

c_fwd struct Curl_crtype;

c_typedef void (*Curl_hash_dtor)(void *);

c_typedef void (*Curl_hash_elem_dtor)(const void *, size_t, void *);

c_typedef enum { CURL_HASH_TYPE_BYTES, CURL_HASH_TYPE_SOCKET, CURL_HASH_TYPE_LAST } Curl_hash_type;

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

c_proto CURLcode Curl_hash_global_init(void);

c_proto void Curl_hash_init(struct Curl_hash * h, size_t slots, Curl_hash_type type, Curl_hash_dtor dtor);

c_proto void * Curl_hash_add2(struct Curl_hash * h, const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor);

c_proto int Curl_hash_delete(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void Curl_hash_clean(struct Curl_hash * h);

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_struct Curl_frzn_strs {
  struct Curl_str * strs;
  size_t n;
  struct Curl_str s;
};

c_proto struct Curl_frzn_strs * Curl_frzn_strs_dup(struct Curl_frzn_strs * src);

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

c_proto void Curl_req_hard_reset(struct SingleRequest * req, struct Curl_easy * data);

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

c_proto void Curl_rlimit_change(struct Curl_rlimit * r, int64_t rate_per_sec, int64_t burst_per_sec);

c_fwd struct Curl_easy;

c_struct store_netrc {
  struct dynbuf filebuf;
  char * filename;
  curl_bit loaded : 1;
};

c_proto void Curl_netrc_init(struct store_netrc * store);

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

c_proto void Curl_u8_strset_init(struct u8_strset * set);

c_proto const char * Curl_u8_strset_get(struct u8_strset * set, uint8_t id);

c_proto CURLcode Curl_u8_strset_copy(struct u8_strset * dest, struct u8_strset * src);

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

c_proto int Curl_async_global_init(void);

c_proto void Curl_async_global_cleanup(void);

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

c_proto void Curl_mime_initpart(struct curl_mimepart * part);

c_proto CURLcode Curl_mime_duppart(struct Curl_easy * data, struct curl_mimepart * dst, const curl_mimepart * src);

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

c_proto void Curl_conn_close(struct Curl_easy * data, struct connectdata * conn, _Bool aborted);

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

c_proto CURLcode Curl_cpool_upkeep(struct Curl_easy * data);

c_struct ptrarray {
  void * * data;
  uint32_t n;
  uint32_t capacity;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct Curl_sigpipe_ctx;

c_struct cshutdn {
  struct ptrarray conns;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct easy_pollset;

c_struct curl_multi_ev {
  struct Curl_hash sh_entries;
};

c_proto CURLMcode Curl_multi_ev_assess_xfer(struct Curl_multi * multi, struct Curl_easy * data);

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

c_enum dupblob {
  BLOB_CERT,
  BLOB_KEY,
  BLOB_SSL_ISSUERCERT,
  BLOB_CAINFO,
  BLOB_CERT_PROXY,
  BLOB_KEY_PROXY,
  BLOB_SSL_ISSUERCERT_PROXY,
  BLOB_CAINFO_PROXY,
  BLOB_LAST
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

c_proto _Bool Curl_xfer_is_blocked(struct Curl_easy * data);

c_proto _Bool Curl_xfer_send_is_paused(struct Curl_easy * data);

c_proto _Bool Curl_xfer_recv_is_paused(struct Curl_easy * data);

c_proto CURLcode Curl_xfer_pause_send(struct Curl_easy * data, _Bool enable);

c_proto CURLcode Curl_xfer_pause_recv(struct Curl_easy * data, _Bool enable, _Bool flush);

c_proto CURLcode Curl_easy_recv(struct Curl_easy * data, void * buffer, size_t buflen, size_t * n);

c_proto CURLsslset Curl_init_sslset_nolock(curl_sslbackend id, const char * name, const curl_ssl_backend * * * avail);

c_proto int Curl_ssl_init(void);

c_proto void Curl_ssl_cleanup(void);

c_fwd struct Curl_ssl_scache;

c_proto CURLcode Curl_open(struct Curl_easy * * curl);

c_proto void Curl_init_userdefined(struct Curl_easy * data);

c_proto void Curl_freeset(struct Curl_easy * data);

c_proto CURLcode Curl_close(struct Curl_easy * * datap);

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void Curl_meta_remove(struct Curl_easy * data, const char * key);

c_proto void * Curl_meta_get(struct Curl_easy * data, const char * key);

c_proto void Curl_meta_reset(struct Curl_easy * data);

c_proto CURLcode Curl_1st_fatal(CURLcode r1, CURLcode r2);

c_proto CURLcode Curl_getinfo(struct Curl_easy * data, CURLINFO info, ...);

c_proto void Curl_initinfo(struct Curl_easy * data);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto CURLcode Curl_senddata(struct Curl_easy * data, const void * buffer, size_t buflen, size_t * n);

c_proto CURLcode Curl_connect_only_attach(struct Curl_easy * data);

c_proto CURLMcode Curl_update_timer(struct Curl_multi * multi);

c_proto void Curl_attach_connection(struct Curl_easy * data, struct connectdata * conn, _Bool matched);

c_proto void Curl_detach_connection(struct Curl_easy * data);

c_proto CURLMcode Curl_multi_add_handle(struct Curl_multi * multi, struct Curl_easy * data);

c_proto CURLMcode Curl_multi_remove_handle(struct Curl_multi * multi, struct Curl_easy * data);

c_proto struct Curl_multi * Curl_multi_handle(uint32_t xfer_table_size, size_t ev_hashsize, size_t chashsize, size_t dnssize, size_t sesssize);

c_proto void Curl_multi_mark_dirty(struct Curl_easy * data);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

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

c_proto _Bool Curl_creader_is_paused(struct Curl_easy * data);

c_proto CURLcode Curl_trc_init(void);

c_proto CURLcode Curl_trc_opt(const char * config);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto curl_socket_t Curl_getconnectinfo(struct Curl_easy * data, struct connectdata * * connp);

c_proto struct curl_slist * Curl_slist_duplicate(struct curl_slist * inlist);

c_struct Curl_sigpipe_ctx {
  struct sigaction old_pipe_act;
  curl_bit no_signal : 1;
};

c_fn static inline void sigpipe_init(struct Curl_sigpipe_ctx * ig) {
  memset(ig, 0, (sizeof((*ig))));
  ig->no_signal = 1;
}

c_fn static inline void sigpipe_ignore(struct Curl_easy * data, struct Curl_sigpipe_ctx * ig) {
  ig->no_signal = data->set.no_signal;
  if (!data->set.no_signal) {
    struct sigaction action;
    sigaction(13, ((void *)0), &ig->old_pipe_act);
    action = ig->old_pipe_act;
    action.__sigaction_handler.sa_handler = ((__sighandler_t)1);
    action.sa_flags &= ~4;
    sigaction(13, &action, ((void *)0));
  }
}

c_fn static inline void sigpipe_restore(struct Curl_sigpipe_ctx * ig) {
  if (!ig->no_signal)
    sigaction(13, &ig->old_pipe_act, ((void *)0));
}

c_fn static inline void sigpipe_apply(struct Curl_easy * data, struct Curl_sigpipe_ctx * ig) {
  if (data && (data->set.no_signal != ig->no_signal)) {
    sigpipe_restore(ig);
    sigpipe_ignore(data, ig);
  }
}

c_proto CURLcode Curl_setblobopt(struct curl_blob * * blobp, const struct curl_blob * blob);

c_proto void Curl_http_auth_cleanup_digest(struct Curl_easy * data);

c_struct altsvcinfo {
  char * filename;
  struct Curl_llist list;
  long flags;
};

c_proto struct altsvcinfo * Curl_altsvc_init(void);

c_proto CURLcode Curl_altsvc_load(struct altsvcinfo * asi, const char * file);

c_proto void Curl_altsvc_cleanup(struct altsvcinfo * * asi);

c_fwd struct hsts;

c_struct hsts {
  struct Curl_llist list;
  char * filename;
  unsigned int flags;
};

c_proto struct hsts * Curl_hsts_init(void);

c_proto void Curl_hsts_cleanup(struct hsts * * hp);

c_proto CURLcode Curl_hsts_copy(struct hsts * dst, struct hsts * src);

c_proto CURLcode Curl_hsts_loadfile(struct Curl_easy * data, struct hsts * h, const char * file);

c_proto CURLcode Curl_hsts_loadcb(struct Curl_easy * data, struct hsts * h);

c_fn static inline void curl_simple_lock_lock(atomic_int * lock) {
  for (; ; ) {
    if (!__c11_atomic_exchange(lock, 1, memory_order_acquire))
      break;
    while (__c11_atomic_load(lock, memory_order_relaxed)) {
      __builtin_ia32_pause();
    }
  }
}

c_fn static inline void curl_simple_lock_unlock(atomic_int * lock) {
  __c11_atomic_store(lock, 0, memory_order_release);
}

c_global static unsigned int initialized;

c_global static atomic_int s_lock = 0;

c_global curl_malloc_callback Curl_cmalloc = (curl_malloc_callback)malloc;

c_global curl_free_callback Curl_cfree = (curl_free_callback)free;

c_global curl_realloc_callback Curl_crealloc = (curl_realloc_callback)realloc;

c_global curl_strdup_callback Curl_cstrdup = (curl_strdup_callback)strdup;

c_global curl_calloc_callback Curl_ccalloc = (curl_calloc_callback)calloc;

c_fn static CURLcode global_init(long flags, _Bool memoryfuncs) {
  (void)flags;
  if (initialized++)
    return CURLE_OK;
  if (memoryfuncs) {
    Curl_cmalloc = (curl_malloc_callback)malloc;
    Curl_cfree = (curl_free_callback)free;
    Curl_crealloc = (curl_realloc_callback)realloc;
    Curl_cstrdup = (curl_strdup_callback)strdup;
    Curl_ccalloc = (curl_calloc_callback)calloc;
  }
  if (Curl_trc_init()) {
    do {
    } while (0);
    goto fail;
  }
  if (!Curl_ssl_init()) {
    do {
    } while (0);
    goto fail;
  }
  if (Curl_hash_global_init()) {
    do {
    } while (0);
    goto fail;
  }
  if (!1) {
    do {
    } while (0);
    goto fail;
  }
  if (CURLE_OK) {
    do {
    } while (0);
    goto fail;
  }
  if (CURLE_OK) {
    do {
    } while (0);
    goto fail;
  }
  if (Curl_async_global_init()) {
    do {
    } while (0);
    goto fail;
  }
  if (0) {
    do {
    } while (0);
    goto fail;
  }
  return CURLE_OK;
  fail:
  initialized.-;
  return CURLE_FAILED_INIT;
}

c_fn CURLcode curl_global_init(long flags) {
  CURLcode result;
  curl_simple_lock_lock(&s_lock);
  result = global_init(flags, 1);
  curl_simple_lock_unlock(&s_lock);
  return result;
}

c_fn CURLcode curl_global_init_mem(long flags, curl_malloc_callback m, curl_free_callback f, curl_realloc_callback r, curl_strdup_callback s, curl_calloc_callback c) {
  CURLcode result;
  if (!m || !f || !r || !s || !c)
    return CURLE_FAILED_INIT;
  curl_simple_lock_lock(&s_lock);
  if (initialized) {
    initialized++;
    curl_simple_lock_unlock(&s_lock);
    return CURLE_OK;
  }
  Curl_cmalloc = m;
  Curl_cfree = f;
  Curl_cstrdup = s;
  Curl_crealloc = r;
  Curl_ccalloc = c;
  result = global_init(flags, 0);
  curl_simple_lock_unlock(&s_lock);
  return result;
}

c_fn void curl_global_cleanup(void) {
  curl_simple_lock_lock(&s_lock);
  if (!initialized) {
    curl_simple_lock_unlock(&s_lock);
    return;
  }
  if (.-initialized) {
    curl_simple_lock_unlock(&s_lock);
    return;
  }
  ;
  Curl_ssl_cleanup();
  ;
  Curl_async_global_cleanup();
  do {
  } while (0);
  curl_simple_lock_unlock(&s_lock);
}

c_fn CURLcode curl_global_trace(const char * config) {
  CURLcode result;
  curl_simple_lock_lock(&s_lock);
  result = Curl_trc_opt(config);
  curl_simple_lock_unlock(&s_lock);
  return result;
}

c_fn CURLsslset curl_global_sslset(curl_sslbackend id, const char * name, const curl_ssl_backend * * * avail) {
  CURLsslset rc;
  curl_simple_lock_lock(&s_lock);
  rc = Curl_init_sslset_nolock(id, name, avail);
  curl_simple_lock_unlock(&s_lock);
  return rc;
}

c_fn CURL * curl_easy_init(void) {
  CURLcode result;
  struct Curl_easy * data;
  curl_simple_lock_lock(&s_lock);
  if (!initialized) {
    result = global_init(((1 << 0) | (1 << 1)), 1);
    if (result) {
      do {
      } while (0);
      curl_simple_lock_unlock(&s_lock);
      return ((void *)0);
    }
  }
  curl_simple_lock_unlock(&s_lock);
  result = Curl_open(&data);
  if (result) {
    do {
    } while (0);
    return ((void *)0);
  }
  return data;
}

c_fn static CURLcode easy_transfer(struct Curl_multi * multi) {
  _Bool done = 0;
  CURLMcode mresult = CURLM_OK;
  CURLcode result = CURLE_OK;
  while (!done && !mresult) {
    int still_running = 0;
    mresult = curl_multi_poll(multi, ((void *)0), 0, 1000, ((void *)0));
    if (!mresult)
      mresult = curl_multi_perform(multi, &still_running);
    if (!mresult && !still_running) {
      int rc;
      CURLMsg * msg = curl_multi_info_read(multi, &rc);
      if (msg) {
        result = msg->data.result;
        done = 1;
      }
    }
  }
  if (mresult) {
    result = (mresult == CURLM_OUT_OF_MEMORY) ? CURLE_OUT_OF_MEMORY : CURLE_BAD_FUNCTION_ARGUMENT;
  }
  return result;
}

c_fn static CURLcode easy_perform(struct Curl_easy * data, _Bool events) {
  struct Curl_multi * multi;
  CURLMcode mresult;
  CURLcode result = CURLE_OK;
  struct Curl_sigpipe_ctx sigpipe_ctx;
  if (!data)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (data->set.errorbuffer)
    data->set.errorbuffer[0] = 0;
  data->state.os_errno = 0;
  if (data->multi) {
    Curl_failf(data, "easy handle already used in multi handle");
    return CURLE_FAILED_INIT;
  }
  if (data->conn) {
    struct connectdata * conn = data->conn;
    Curl_detach_connection(data);
    Curl_conn_close(data, conn, 1);
    do {
    } while (0);
  }
  if (data->multi_easy)
    multi = data->multi_easy;
  else {
    multi = Curl_multi_handle(16, 1, 3, 7, 3);
    if (!multi)
      return CURLE_OUT_OF_MEMORY;
  }
  if (Curl_api_multi_is_in_callback(multi))
    return CURLE_RECURSIVE_API_CALL;
  __c_stmt_expr({ if (__builtin_constant_p(CURLMOPT_MAXCONNECTS)) { if ((0 < (CURLMOPT_MAXCONNECTS) && (CURLMOPT_MAXCONNECTS) < 10000)) if (!((((sizeof(long)) != (sizeof(int))) && (__builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, unsigned long))) || (((sizeof(long)) == (sizeof(int))) && (__builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, unsigned long) || __builtin_types_compatible_p(long, int) || __builtin_types_compatible_p(long, int) || __builtin_types_compatible_p(long, unsigned int) || __builtin_types_compatible_p(long, short) || __builtin_types_compatible_p(long, short) || __builtin_types_compatible_p(long, unsigned short) || __builtin_types_compatible_p(long, char) || __builtin_types_compatible_p(long, signed char) || __builtin_types_compatible_p(long, unsigned char))))) Wcurl_multi_setopt_err_long(); if ((((CURLMOPT_MAXCONNECTS) > 30000) && ((CURLMOPT_MAXCONNECTS) < 40000))) if (!(__builtin_types_compatible_p(long, curl_off_t))) Wcurl_multi_setopt_err_curl_off_t(); if (((CURLMOPT_MAXCONNECTS) == CURLMOPT_NOTIFYDATA || (CURLMOPT_MAXCONNECTS) == CURLMOPT_PUSHDATA || (CURLMOPT_MAXCONNECTS) == CURLMOPT_SOCKETDATA || (CURLMOPT_MAXCONNECTS) == CURLMOPT_TIMERDATA || 0)) if (!((sizeof(((long)data->set.maxconnects))) == (sizeof(void *)) || __builtin_types_compatible_p(long, char []))) Wcurl_multi_setopt_err_cb_data(); if (((CURLMOPT_MAXCONNECTS) == CURLMOPT_PIPELINING_SERVER_BL || (CURLMOPT_MAXCONNECTS) == CURLMOPT_PIPELINING_SITE_BL || 0)) if (!((__builtin_types_compatible_p(long, void *)) || __builtin_types_compatible_p(long, char * *) || __builtin_types_compatible_p(long, char * []) || __builtin_types_compatible_p(long, const char * []) || __builtin_types_compatible_p(long, const char * *))) Wcurl_multi_setopt_err_charpp(); if ((CURLMOPT_MAXCONNECTS) == CURLMOPT_NOTIFYFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_notify_callback) || __builtin_types_compatible_p(long *, curl_notify_callback)))) Wcurl_multi_setopt_err_notifycb(); if ((CURLMOPT_MAXCONNECTS) == CURLMOPT_PUSHFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_push_callback) || __builtin_types_compatible_p(long *, curl_push_callback)))) Wcurl_multi_setopt_err_pushcb(); if ((CURLMOPT_MAXCONNECTS) == CURLMOPT_SOCKETFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_socket_callback) || __builtin_types_compatible_p(long *, curl_socket_callback)))) Wcurl_multi_setopt_err_socketcb(); if ((CURLMOPT_MAXCONNECTS) == CURLMOPT_TIMERFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_multi_timer_callback) || __builtin_types_compatible_p(long *, curl_multi_timer_callback)))) Wcurl_multi_setopt_err_timercb(); } (curl_multi_setopt)(multi, CURLMOPT_MAXCONNECTS, (long)data->set.maxconnects); });
  __c_stmt_expr({ if (__builtin_constant_p(CURLMOPT_QUICK_EXIT)) { if ((0 < (CURLMOPT_QUICK_EXIT) && (CURLMOPT_QUICK_EXIT) < 10000)) if (!((((sizeof(long)) != (sizeof(int))) && (__builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, unsigned long))) || (((sizeof(long)) == (sizeof(int))) && (__builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, long) || __builtin_types_compatible_p(long, unsigned long) || __builtin_types_compatible_p(long, int) || __builtin_types_compatible_p(long, int) || __builtin_types_compatible_p(long, unsigned int) || __builtin_types_compatible_p(long, short) || __builtin_types_compatible_p(long, short) || __builtin_types_compatible_p(long, unsigned short) || __builtin_types_compatible_p(long, char) || __builtin_types_compatible_p(long, signed char) || __builtin_types_compatible_p(long, unsigned char))))) Wcurl_multi_setopt_err_long(); if ((((CURLMOPT_QUICK_EXIT) > 30000) && ((CURLMOPT_QUICK_EXIT) < 40000))) if (!(__builtin_types_compatible_p(long, curl_off_t))) Wcurl_multi_setopt_err_curl_off_t(); if (((CURLMOPT_QUICK_EXIT) == CURLMOPT_NOTIFYDATA || (CURLMOPT_QUICK_EXIT) == CURLMOPT_PUSHDATA || (CURLMOPT_QUICK_EXIT) == CURLMOPT_SOCKETDATA || (CURLMOPT_QUICK_EXIT) == CURLMOPT_TIMERDATA || 0)) if (!((sizeof(((long)data->set.quick_exit))) == (sizeof(void *)) || __builtin_types_compatible_p(long, char []))) Wcurl_multi_setopt_err_cb_data(); if (((CURLMOPT_QUICK_EXIT) == CURLMOPT_PIPELINING_SERVER_BL || (CURLMOPT_QUICK_EXIT) == CURLMOPT_PIPELINING_SITE_BL || 0)) if (!((__builtin_types_compatible_p(long, void *)) || __builtin_types_compatible_p(long, char * *) || __builtin_types_compatible_p(long, char * []) || __builtin_types_compatible_p(long, const char * []) || __builtin_types_compatible_p(long, const char * *))) Wcurl_multi_setopt_err_charpp(); if ((CURLMOPT_QUICK_EXIT) == CURLMOPT_NOTIFYFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_notify_callback) || __builtin_types_compatible_p(long *, curl_notify_callback)))) Wcurl_multi_setopt_err_notifycb(); if ((CURLMOPT_QUICK_EXIT) == CURLMOPT_PUSHFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_push_callback) || __builtin_types_compatible_p(long *, curl_push_callback)))) Wcurl_multi_setopt_err_pushcb(); if ((CURLMOPT_QUICK_EXIT) == CURLMOPT_SOCKETFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_socket_callback) || __builtin_types_compatible_p(long *, curl_socket_callback)))) Wcurl_multi_setopt_err_socketcb(); if ((CURLMOPT_QUICK_EXIT) == CURLMOPT_TIMERFUNCTION) if (!((__builtin_types_compatible_p(long, void *)) || (__builtin_types_compatible_p(long, curl_multi_timer_callback) || __builtin_types_compatible_p(long *, curl_multi_timer_callback)))) Wcurl_multi_setopt_err_timercb(); } (curl_multi_setopt)(multi, CURLMOPT_QUICK_EXIT, (long)data->set.quick_exit); });
  data->multi_easy = ((void *)0);
  mresult = Curl_multi_add_handle(multi, data);
  if (mresult) {
    curl_multi_cleanup(multi);
    if (mresult == CURLM_OUT_OF_MEMORY)
      return CURLE_OUT_OF_MEMORY;
    return CURLE_FAILED_INIT;
  }
  data->multi_easy = multi;
  sigpipe_init(&sigpipe_ctx);
  sigpipe_apply(data, &sigpipe_ctx);
  result = events ? CURLE_NOT_BUILT_IN : easy_transfer(multi);
  (void)Curl_multi_remove_handle(multi, data);
  sigpipe_restore(&sigpipe_ctx);
  return result;
}

c_fn CURLcode curl_easy_perform(CURL * curl) {
  struct Curl_eapi_guard guard = { 0, 0 };
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_perform, &result) && (curl)) {
    result = easy_perform(curl, 0);
  }
  Curl_eapi_leave(&guard);
  return result;
}

c_fn void curl_easy_cleanup(CURL * curl) {
  struct Curl_eapi_guard guard;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_cleanup, ((void *)0)) && (curl)) {
    struct Curl_easy * data = curl;
    struct Curl_sigpipe_ctx sigpipe_ctx;
    sigpipe_ignore(data, &sigpipe_ctx);
    Curl_close(&data);
    sigpipe_restore(&sigpipe_ctx);
  }
  Curl_eapi_leave(&guard);
}

c_fn CURLcode curl_easy_getinfo(CURL * curl, CURLINFO info, ...) {
  struct Curl_eapi_guard guard;
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_getinfo, &result) && (curl)) {
    struct Curl_easy * data = curl;
    va_list arg;
    void * paramp;
    __builtin_va_start(arg, info);
    paramp = va_arg(arg, void *);
    result = Curl_getinfo(data, info, paramp);
    __builtin_va_end(arg);
  }
  Curl_eapi_leave(&guard);
  return result;
}

c_fn static CURLcode dup_frzn_strs(struct Curl_frzn_strs * * pdest, struct Curl_frzn_strs * src) {
  if (src) {
    *pdest = Curl_frzn_strs_dup(src);
    if (!*pdest)
      return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn static CURLcode dupset(struct Curl_easy * dst, struct Curl_easy * src) {
  CURLcode result = CURLE_OK;
  enum dupblob j;
  dst->set = src->set;
  Curl_u8_strset_init(&dst->set.strings);
  memset(&dst->set.a, 0, (sizeof((dst->set.a))));
  if (dup_frzn_strs(&dst->set.a.resolve, src->set.a.resolve) || dup_frzn_strs(&dst->set.a.hsts_files, src->set.a.hsts_files) || dup_frzn_strs(&dst->set.a.telnet_options, src->set.a.telnet_options) || dup_frzn_strs(&dst->set.a.http200aliases, src->set.a.http200aliases) || dup_frzn_strs(&dst->set.a.quote, src->set.a.quote) || dup_frzn_strs(&dst->set.a.postquote, src->set.a.postquote) || dup_frzn_strs(&dst->set.a.prequote, src->set.a.prequote) || dup_frzn_strs(&dst->set.a.mail_rcpt, src->set.a.mail_rcpt) || dup_frzn_strs(&dst->set.a.connect_to, src->set.a.connect_to))
    return CURLE_OUT_OF_MEMORY;
  result = Curl_u8_strset_copy(&dst->set.strings, &src->set.strings);
  if (result)
    return result;
  for (j = (enum dupblob)0; j < BLOB_LAST; j++) {
    result = Curl_setblobopt(&dst->set.a.blobs[j], src->set.a.blobs[j]);
    if (result)
      return result;
  }
  if (src->set.a.str_copypostfields) {
    if (src->set.postfieldsize == -1)
      dst->set.a.str_copypostfields = Curl_cstrdup(src->set.a.str_copypostfields);
    else
      dst->set.a.str_copypostfields = curlx_memdup0(src->set.a.str_copypostfields, curlx_sotouz(src->set.postfieldsize));
    if (!dst->set.a.str_copypostfields)
      return CURLE_OUT_OF_MEMORY;
    dst->set.postfields = dst->set.a.str_copypostfields;
  }
  if (src->set.a.mimepostp) {
    dst->set.a.mimepostp = Curl_cmalloc((sizeof((*dst->set.a.mimepostp))));
    if (!dst->set.a.mimepostp)
      return CURLE_OUT_OF_MEMORY;
    Curl_mime_initpart(dst->set.a.mimepostp);
    result = Curl_mime_duppart(dst, dst->set.a.mimepostp, src->set.a.mimepostp);
    if (result)
      return result;
  }
  return result;
}

c_fn static void dupeasy_meta_freeentry(void * p) {
  (void)p;
  do {
  } while (0);
}

c_fn CURL * curl_easy_duphandle(CURL * curl) {
  struct Curl_eapi_guard guard;
  struct Curl_easy * outcurl = ((void *)0);
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_duphandle, ((void *)0)) && (curl)) {
    struct Curl_easy * data = curl;
    outcurl = Curl_ccalloc(1, (sizeof(struct Curl_easy)));
    if (!outcurl)
      goto fail;
    outcurl->set.buffer_size = data->set.buffer_size;
    Curl_hash_init(&outcurl->meta_hash, 23, CURL_HASH_TYPE_BYTES, dupeasy_meta_freeentry);
    curlx_dyn_init(&outcurl->state.headerb, (100 * 1024));
    Curl_bufref_init(&outcurl->state.url);
    Curl_bufref_init(&outcurl->state.referer);
    Curl_netrc_init(&outcurl->state.netrc);
    outcurl->state.last_conn_id = -1;
    outcurl->state.last_cpid = (4294967295U);
    outcurl->id = -1;
    outcurl->mid = (4294967295U);
    outcurl->master_mid = (4294967295U);
    Curl_llist_init(&outcurl->state.httphdrs, ((void *)0));
    Curl_initinfo(outcurl);
    if (dupset(outcurl, data))
      goto fail;
    outcurl->state.resolve_loaded = 0;
    outcurl->progress.hide = data->progress.hide;
    outcurl->progress.callback = data->progress.callback;
    Curl_rlimit_change(&outcurl->progress.ul.rlimit, data->progress.ul.rlimit.rate_per_sec, data->progress.ul.rlimit.burst_per_sec);
    Curl_rlimit_change(&outcurl->progress.dl.rlimit, data->progress.dl.rlimit.rate_per_sec, data->progress.dl.rlimit.burst_per_sec);
    outcurl->state.cookielist = ((void *)0);
    if (data->cookies && data->state.cookie_engine) {
      outcurl->cookies = Curl_cookie_init();
      if (!outcurl->cookies)
        goto fail;
      outcurl->state.cookie_engine = 1;
    }
    if (data->state.cookielist) {
      outcurl->state.cookielist = Curl_slist_duplicate(data->state.cookielist);
      if (!outcurl->state.cookielist)
        goto fail;
    }
    if (Curl_bufref_ptr(&data->state.url)) {
      Curl_bufref_set(&outcurl->state.url, Curl_cstrdup(Curl_bufref_ptr(&data->state.url)), 0, curl_free);
      if (!Curl_bufref_ptr(&outcurl->state.url))
        goto fail;
    }
    if (Curl_bufref_ptr(&data->state.referer)) {
      Curl_bufref_set(&outcurl->state.referer, Curl_cstrdup(Curl_bufref_ptr(&data->state.referer)), 0, curl_free);
      if (!Curl_bufref_ptr(&outcurl->state.referer))
        goto fail;
    }
    if (data->asi) {
      const char * str;
      outcurl->asi = Curl_altsvc_init();
      if (!outcurl->asi)
        goto fail;
      outcurl->asi->flags = data->asi->flags;
      str = Curl_u8_strset_get(&(outcurl)->set.strings, (uint8_t)(STRING_ALTSVC));
      if (str)
        (void)Curl_altsvc_load(outcurl->asi, str);
    }
    if (data->hsts) {
      const char * str;
      outcurl->hsts = Curl_hsts_init();
      if (!outcurl->hsts)
        goto fail;
      outcurl->hsts->flags = data->hsts->flags;
      str = Curl_u8_strset_get(&(outcurl)->set.strings, (uint8_t)(STRING_HSTS));
      if (str)
        (void)Curl_hsts_loadfile(outcurl, outcurl->hsts, str);
      (void)Curl_hsts_loadcb(outcurl, outcurl->hsts);
      if (Curl_hsts_copy(outcurl->hsts, data->hsts))
        goto fail;
    }
    outcurl->magic = 3235830701U;
  }
  Curl_eapi_leave(&guard);
  return outcurl;
  fail:
  if (outcurl) {
    Curl_cfree(outcurl->cookies);
    curlx_dyn_free(&outcurl->state.headerb);
    Curl_altsvc_cleanup(&outcurl->asi);
    Curl_hsts_cleanup(&outcurl->hsts);
    Curl_freeset(outcurl);
    Curl_cfree(outcurl);
  }
  Curl_eapi_leave(&guard);
  return ((void *)0);
}

c_fn void curl_easy_reset(CURL * curl) {
  struct Curl_eapi_guard guard;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_reset, ((void *)0)) && (curl)) {
    struct Curl_easy * data = curl;
    if (data->multi)
      goto out;
    data->state.last_conn_id = -1;
    data->state.last_cpid = (4294967295U);
    Curl_req_hard_reset(&data->req, data);
    Curl_hash_clean(&data->meta_hash);
    Curl_meta_reset(data);
    Curl_freeset(data);
    memset(&data->set, 0, (sizeof(struct UserDefined)));
    Curl_init_userdefined(data);
    data->state.resolve_loaded = 0;
    data->state.still_connecting = 0;
    memset(&data->progress, 0, (sizeof(struct Progress)));
    Curl_initinfo(data);
    data->progress.hide = 1;
    memset(&data->state.authhost, 0, (sizeof(struct auth)));
    memset(&data->state.authproxy, 0, (sizeof(struct auth)));
    Curl_http_auth_cleanup_digest(data);
    do {
      Curl_cfree(data->state.session_id);
      (data->state.session_id) = ((void *)0);
    } while (0);
    data->master_mid = (4294967295U);
  }
  out:
  Curl_eapi_leave(&guard);
}

c_fn CURLcode curl_easy_pause(CURL * curl, int action) {
  struct Curl_eapi_guard guard;
  CURLcode result = CURLE_OK;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_pause, &result) && (curl)) {
    _Bool changed = 0;
    struct Curl_easy * data = curl;
    _Bool recv_paused;
    _Bool recv_paused_new;
    _Bool send_paused;
    _Bool send_paused_new;
    if (!data->conn) {
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    recv_paused = Curl_xfer_recv_is_paused(data);
    recv_paused_new = (action & (1 << 0));
    send_paused = Curl_xfer_send_is_paused(data);
    send_paused_new = (action & (1 << 2));
    if ((send_paused != send_paused_new) || (send_paused_new != Curl_creader_is_paused(data))) {
      changed = 1;
      result = Curl_1st_fatal(result, Curl_xfer_pause_send(data, send_paused_new));
    }
    if (recv_paused != recv_paused_new) {
      changed = 1;
      result = Curl_1st_fatal(result, Curl_xfer_pause_recv(data, recv_paused_new, !Curl_api_is_in_callback(data)));
    }
    if (!Curl_xfer_is_blocked(data)) {
      data->state.keeps_speed.tv_sec = 0;
      if (data->multi) {
        Curl_multi_mark_dirty(data);
        if (changed && Curl_update_timer(data->multi) && !result)
          result = CURLE_ABORTED_BY_CALLBACK;
      }
    }
    if (!result && changed && !data->state.done && data->multi && Curl_multi_ev_assess_xfer(data->multi, data))
      result = CURLE_ABORTED_BY_CALLBACK;
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_fn static CURLcode easy_connection(struct Curl_easy * data, struct connectdata * * connp) {
  curl_socket_t sfd;
  if (!data)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (!data->set.connect_only) {
    Curl_failf(data, "CONNECT_ONLY is required");
    return CURLE_UNSUPPORTED_PROTOCOL;
  }
  sfd = Curl_getconnectinfo(data, connp);
  if (sfd == (-1)) {
    Curl_failf(data, "Failed to get last socket used for connection #%ld", data->state.last_conn_id);
    return CURLE_UNSUPPORTED_PROTOCOL;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_easy_recv(struct Curl_easy * data, void * buffer, size_t buflen, size_t * n) {
  CURLcode result;
  struct connectdata * c;
  result = easy_connection(data, &c);
  if (result)
    return result;
  if (!data->conn)
    Curl_attach_connection(data, c, 1);
  *n = 0;
  return Curl_conn_recv(data, buffer, buflen, n);
}

c_fn CURLcode curl_easy_recv(CURL * curl, void * buffer, size_t buflen, size_t * n) {
  struct Curl_eapi_guard guard;
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_recv, &result) && (curl)) {
    if (!n || (buflen && !buffer)) {
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    result = Curl_easy_recv(curl, buffer, buflen, n);
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_fn CURLcode Curl_connect_only_attach(struct Curl_easy * data) {
  CURLcode result;
  struct connectdata * c = ((void *)0);
  result = easy_connection(data, &c);
  if (result)
    return result;
  if (!data->conn)
    Curl_attach_connection(data, c, 1);
  return CURLE_OK;
}

c_fn CURLcode Curl_senddata(struct Curl_easy * data, const void * buffer, size_t buflen, size_t * n) {
  CURLcode result;
  struct connectdata * c = ((void *)0);
  struct Curl_sigpipe_ctx sigpipe_ctx;
  *n = 0;
  result = easy_connection(data, &c);
  if (result)
    return result;
  if (!data->conn)
    Curl_attach_connection(data, c, 1);
  sigpipe_ignore(data, &sigpipe_ctx);
  result = Curl_conn_send(data, buffer, buflen, 0, n);
  sigpipe_restore(&sigpipe_ctx);
  if (result && result != CURLE_AGAIN)
    return CURLE_SEND_ERROR;
  return result;
}

c_fn CURLcode curl_easy_send(CURL * curl, const void * buffer, size_t buflen, size_t * n) {
  struct Curl_eapi_guard guard;
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_send, &result) && (curl)) {
    struct Curl_easy * data = curl;
    size_t written = 0;
    if (!n || (buflen && !buffer)) {
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    result = Curl_senddata(data, buffer, buflen, &written);
    *n = written;
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_fn CURLcode curl_easy_upkeep(CURL * curl) {
  struct Curl_eapi_guard guard;
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_upkeep, &result) && (curl)) {
    result = Curl_cpool_upkeep((struct Curl_easy *)curl);
  }
  Curl_eapi_leave(&guard);
  return result;
}

c_fn CURLcode curl_easy_ssls_import(CURL * curl, const char * session_key, const unsigned char * shmac, size_t shmac_len, const unsigned char * sdata, size_t sdata_len) {
  (void)curl;
  (void)session_key;
  (void)shmac;
  (void)shmac_len;
  (void)sdata;
  (void)sdata_len;
  return CURLE_NOT_BUILT_IN;
}

c_fn CURLcode curl_easy_ssls_export(CURL * curl, curl_ssls_export_cb * export_fn, void * userptr) {
  (void)curl;
  (void)export_fn;
  (void)userptr;
  return CURLE_NOT_BUILT_IN;
}

c_fn CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor) {
  do {
  } while (0);
  if (!Curl_hash_add2(&data->meta_hash, key, strlen(key) + 1, meta_data, meta_dtor)) {
    meta_dtor(key, strlen(key) + 1, meta_data);
    return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn void Curl_meta_remove(struct Curl_easy * data, const char * key) {
  Curl_hash_delete(&data->meta_hash, key, strlen(key) + 1);
}

c_fn void * Curl_meta_get(struct Curl_easy * data, const char * key) {
  return Curl_hash_pick(&data->meta_hash, key, strlen(key) + 1);
}

c_fn void Curl_meta_reset(struct Curl_easy * data) {
  Curl_hash_clean(&data->meta_hash);
}

c_tu_end sourceTU

end Curl.Lib.Easy
