import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Multi

open C99

c_tu_begin sourceTU "lib/multi.c"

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

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __int64_t int64_t;

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int curl_bit;

c_proto int curlx_uztosi(size_t uznum);

c_proto size_t curlx_uitouz(unsigned int uinum);

c_proto _Bool curlx_sltouz(long slnum, size_t * puznum);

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

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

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

c_struct curl_blob {
  void * data;
  size_t len;
  unsigned int flags;
};

c_pp "CURL * curl_easy_init(void) __attribute__((visibility(\"default\")));"
c_proto CURL * curl_easy_init(void);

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

c_pp "CURLM * curl_multi_init(void) __attribute__((visibility(\"default\")));"
c_proto CURLM * curl_multi_init(void);

c_pp "CURLMcode curl_multi_add_handle(CURLM *, CURL *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_add_handle(CURLM * m, CURL * curl);

c_pp "CURLMcode curl_multi_remove_handle(CURLM *, CURL *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_remove_handle(CURLM * m, CURL * curl);

c_pp "CURLMcode curl_multi_fdset(CURLM *, fd_set *, fd_set *, fd_set *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_fdset(CURLM * m, fd_set * read_fd_set, fd_set * write_fd_set, fd_set * exc_fd_set, int * max_fd);

c_pp "CURLMcode curl_multi_wait(CURLM *, struct curl_waitfd *, unsigned int, int, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_wait(CURLM * m, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret);

c_pp "CURLMcode curl_multi_poll(CURLM *, struct curl_waitfd *, unsigned int, int, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_poll(CURLM * m, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret);

c_pp "CURLMcode curl_multi_wakeup(CURLM *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_wakeup(CURLM * m);

c_pp "CURLMcode curl_multi_perform(CURLM *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_perform(CURLM * m, int * running_handles);

c_pp "CURLMcode curl_multi_cleanup(CURLM *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_cleanup(CURLM * m);

c_pp "CURLMsg * curl_multi_info_read(CURLM *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMsg * curl_multi_info_read(CURLM * m, int * msgs_in_queue);

c_typedef int (*curl_socket_callback)(CURL *, curl_socket_t, int, void *, void *);

c_typedef int (*curl_multi_timer_callback)(CURLM *, long, void *);

c_pp "CURLMcode curl_multi_socket(CURLM *, curl_socket_t, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_socket(CURLM * m, curl_socket_t s, int * running_handles);

c_pp "CURLMcode curl_multi_socket_action(CURLM *, curl_socket_t, int, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_socket_action(CURLM * m, curl_socket_t s, int ev_bitmask, int * running_handles);

c_pp "CURLMcode curl_multi_socket_all(CURLM *, int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_socket_all(CURLM * m, int * running_handles);

c_pp "CURLMcode curl_multi_timeout(CURLM *, long *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_timeout(CURLM * m, long * timeout_ms);

c_typedef enum { CURLMOPT_SOCKETFUNCTION = ((20000) + (1)), CURLMOPT_SOCKETDATA = ((10000) + (2)), CURLMOPT_PIPELINING = ((0) + (3)), CURLMOPT_TIMERFUNCTION = ((20000) + (4)), CURLMOPT_TIMERDATA = ((10000) + (5)), CURLMOPT_MAXCONNECTS = ((0) + (6)), CURLMOPT_MAX_HOST_CONNECTIONS = ((0) + (7)), CURLMOPT_MAX_PIPELINE_LENGTH = ((0) + (8)), CURLMOPT_CONTENT_LENGTH_PENALTY_SIZE = ((30000) + (9)), CURLMOPT_CHUNK_LENGTH_PENALTY_SIZE = ((30000) + (10)), CURLMOPT_PIPELINING_SITE_BL = ((10000) + (11)), CURLMOPT_PIPELINING_SERVER_BL = ((10000) + (12)), CURLMOPT_MAX_TOTAL_CONNECTIONS = ((0) + (13)), CURLMOPT_PUSHFUNCTION = ((20000) + (14)), CURLMOPT_PUSHDATA = ((10000) + (15)), CURLMOPT_MAX_CONCURRENT_STREAMS = ((0) + (16)), CURLMOPT_NETWORK_CHANGED = ((0) + (17)), CURLMOPT_NOTIFYFUNCTION = ((20000) + (18)), CURLMOPT_NOTIFYDATA = ((10000) + (19)), CURLMOPT_RESOLVE_THREADS_MAX = ((0) + (20)), CURLMOPT_QUICK_EXIT = ((0) + (21)), CURLMOPT_LASTENTRY } CURLMoption;

c_pp "CURLMcode curl_multi_setopt(CURLM *, CURLMoption, ...) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_setopt(CURLM * m, CURLMoption option, ...);

c_pp "CURLMcode curl_multi_assign(CURLM *, curl_socket_t, void *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_assign(CURLM * m, curl_socket_t sockfd, void * sockp);

c_pp "CURL ** curl_multi_get_handles(CURLM *) __attribute__((visibility(\"default\")));"
c_proto CURL * * curl_multi_get_handles(CURLM * m);

c_typedef enum { CURLMINFO_NONE, CURLMINFO_XFERS_CURRENT = 1, CURLMINFO_XFERS_RUNNING = 2, CURLMINFO_XFERS_PENDING = 3, CURLMINFO_XFERS_DONE = 4, CURLMINFO_XFERS_ADDED = 5, CURLMINFO_LASTENTRY } CURLMinfo_offt;

c_pp "CURLMcode curl_multi_get_offt(CURLM *, CURLMinfo_offt, curl_off_t *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_get_offt(CURLM * m, CURLMinfo_offt info, curl_off_t * pvalue);

c_fwd struct curl_pushheaders;

c_typedef int (*curl_push_callback)(CURL *, CURL *, size_t, struct curl_pushheaders *, void *);

c_pp "CURLMcode curl_multi_waitfds(CURLM *, struct curl_waitfd *, unsigned int, unsigned int *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_waitfds(CURLM * m, struct curl_waitfd * ufds, unsigned int size, unsigned int * fd_count);

c_typedef void (*curl_notify_callback)(CURLM *, unsigned int, CURL *, void *);

c_pp "CURLMcode curl_multi_notify_disable(CURLM *, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_notify_disable(CURLM * m, unsigned int notification);

c_pp "CURLMcode curl_multi_notify_enable(CURLM *, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_notify_enable(CURLM * m, unsigned int notification);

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

c_proto void curlx_memzero(void * buf, size_t size);

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto void curlx_pnow(struct curltime * pnow);

c_proto timediff_t curlx_ptimediff_us(const struct curltime * newer, const struct curltime * older);

c_typedef enum { CURL_MAPI_FN_multi_add_handle, CURL_MAPI_FN_multi_assign, CURL_MAPI_FN_multi_cleanup, CURL_MAPI_FN_multi_fdset, CURL_MAPI_FN_multi_get_handles, CURL_MAPI_FN_multi_get_offt, CURL_MAPI_FN_multi_info_read, CURL_MAPI_FN_multi_notify_disable, CURL_MAPI_FN_multi_notify_enable, CURL_MAPI_FN_multi_perform, CURL_MAPI_FN_multi_poll, CURL_MAPI_FN_multi_remove_handle, CURL_MAPI_FN_multi_setopt, CURL_MAPI_FN_multi_socket_action, CURL_MAPI_FN_multi_socket_all, CURL_MAPI_FN_multi_socket, CURL_MAPI_FN_multi_timeout, CURL_MAPI_FN_multi_wait, CURL_MAPI_FN_multi_waitfds, CURL_MAPI_FN_LAST } Curl_mapi_fn;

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

c_proto _Bool Curl_mapi_enter(struct Curl_mapi_guard * guard, CURLM * m, Curl_mapi_fn fn, CURLMcode * pmresult);

c_proto void Curl_mapi_leave(struct Curl_mapi_guard * guard);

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

c_proto _Bool Curl_conn_is_connected(struct connectdata * conn);

c_proto _Bool Curl_conn_is_multiplex(struct connectdata * conn);

c_proto _Bool Curl_cfchain_wants_maintenance(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_data_pending(struct Curl_easy * data);

c_proto CURLcode Curl_conn_do_maintenance(struct Curl_easy * data);

c_proto CURLcode Curl_conn_adjust_pollset(struct Curl_easy * data, struct connectdata * conn, struct easy_pollset * ps);

c_proto void Curl_conn_ev_data_done(struct Curl_easy * data, _Bool premature);

c_proto size_t Curl_conn_get_max_concurrent(struct Curl_easy * data, struct connectdata * conn);

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto const char * Curl_bufref_ptr(const struct bufref * br);

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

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

c_proto void Curl_hash_init(struct Curl_hash * h, size_t slots, Curl_hash_type type, Curl_hash_dtor dtor);

c_proto void Curl_hash_destroy(struct Curl_hash * h);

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

c_proto void Curl_timeouts_init(struct Curl_timeouts * timeouts, const struct curltime * ptime_base);

c_proto _Bool Curl_timeouts_has(struct Curl_easy * data);

c_proto timediff_t Curl_timeouts_offset_us(struct Curl_timeouts * timeouts, const struct curltime * pts);

c_proto int Curl_timeouts_next_ms(struct Curl_timeouts * timeouts, const struct curltime * pnow, timediff_t * pexpire_offset_us, uint32_t * pmid);

c_proto _Bool Curl_timeouts_remove_expired(struct Curl_timeouts * timeouts, const struct curltime * ts, uint32_t * pmid);

c_proto void Curl_timeouts_add(struct Curl_timeouts * timeouts, struct Curl_easy * data, timediff_t offset_us);

c_proto _Bool Curl_timeouts_remove(struct Curl_timeouts * timeouts, struct Curl_easy * data);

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

c_proto CURLcode Curl_req_done(struct SingleRequest * req, struct Curl_easy * data, _Bool aborted);

c_proto _Bool Curl_req_want_send(struct Curl_easy * data);

c_proto _Bool Curl_req_want_recv(struct Curl_easy * data);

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

c_proto timediff_t Curl_rlimit_wait_ms(struct Curl_rlimit * r, const struct curltime * pts);

c_proto timediff_t Curl_rlimit_next_step_ms(struct Curl_rlimit * r, const struct curltime * pts);

c_proto _Bool Curl_rlimit_active(struct Curl_rlimit * r);

c_proto int64_t Curl_rlimit_avail(struct Curl_rlimit * r, const struct curltime * pts);

c_fwd struct Curl_easy;

c_struct store_netrc {
  struct dynbuf filebuf;
  char * filename;
  curl_bit loaded : 1;
};

c_proto void Curl_netrc_cleanup(struct store_netrc * store);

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

c_union sigval {
  int sival_int;
  void * sival_ptr;
};

c_typedef union sigval __sigval_t;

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

c_proto CURLcode Curl_async_thrdd_multi_init(struct Curl_multi * multi, uint32_t min_threads, uint32_t max_threads, uint32_t idle_time_ms);

c_proto void Curl_async_thrdd_multi_destroy(struct Curl_multi * multi, _Bool join);

c_proto void Curl_async_thrdd_multi_process(struct Curl_multi * multi);

c_proto CURLcode Curl_async_thrdd_multi_set_props(struct Curl_multi * multi, uint32_t min_threads, uint32_t max_threads, uint32_t idle_time_ms);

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

c_proto CURLcode Curl_probeipv6(struct Curl_multi * multi);

c_proto void Curl_resolv_shutdown_all(struct Curl_easy * data);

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

c_enum {
  CURLWC_CLEAR = 0,
  CURLWC_INIT = 1,
  CURLWC_MATCHING,
  CURLWC_DOWNLOADING,
  CURLWC_CLEAN,
  CURLWC_SKIP,
  CURLWC_ERROR,
  CURLWC_DONE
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

c_proto void Curl_wildcard_dtor(struct WildcardData * * wcp);

c_fwd struct Curl_easy;

c_struct uint32_bset {
  uint64_t * slots;
  uint32_t nslots;
  uint32_t first_slot_used;
};

c_proto void Curl_uint32_bset_init(struct uint32_bset * bset);

c_proto CURLcode Curl_uint32_bset_resize(struct uint32_bset * bset, uint32_t nmax);

c_proto void Curl_uint32_bset_destroy(struct uint32_bset * bset);

c_proto uint32_t Curl_uint32_bset_count(struct uint32_bset * bset);

c_proto _Bool Curl_uint32_bset_empty(struct uint32_bset * bset);

c_proto void Curl_uint32_bset_clear(struct uint32_bset * bset);

c_proto _Bool Curl_uint32_bset_add(struct uint32_bset * bset, uint32_t i);

c_proto void Curl_uint32_bset_remove(struct uint32_bset * bset, uint32_t i);

c_proto _Bool Curl_uint32_bset_contains(struct uint32_bset * bset, uint32_t i);

c_proto _Bool Curl_uint32_bset_first(struct uint32_bset * bset, uint32_t * pfirst);

c_proto _Bool Curl_uint32_bset_next(struct uint32_bset * bset, uint32_t last, uint32_t * pnext);

c_struct uint32_tbl {
  void * * rows;
  uint32_t nrows;
  uint32_t nentries;
  uint32_t last_key_added;
};

c_proto void Curl_uint32_tbl_init(struct uint32_tbl * tbl);

c_proto CURLcode Curl_uint32_tbl_resize(struct uint32_tbl * tbl, uint32_t nrows);

c_proto void Curl_uint32_tbl_destroy(struct uint32_tbl * tbl);

c_proto uint32_t Curl_uint32_tbl_capacity(struct uint32_tbl * tbl);

c_proto uint32_t Curl_uint32_tbl_count(struct uint32_tbl * tbl);

c_proto void * Curl_uint32_tbl_get(struct uint32_tbl * tbl, uint32_t key);

c_proto _Bool Curl_uint32_tbl_add(struct uint32_tbl * tbl, void * entry, uint32_t * pkey);

c_proto void Curl_uint32_tbl_remove(struct uint32_tbl * tbl, uint32_t key);

c_proto _Bool Curl_uint32_tbl_contains(struct uint32_tbl * tbl, uint32_t key);

c_proto _Bool Curl_uint32_tbl_first(struct uint32_tbl * tbl, uint32_t * pkey, void * * pentry);

c_proto _Bool Curl_uint32_tbl_next(struct uint32_tbl * tbl, uint32_t last_key, uint32_t * pkey, void * * pentry);

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct curl_pollfds;

c_fwd struct Curl_waitfds;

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

c_proto void Curl_cpool_init(struct cpool * cpool, struct Curl_share * share, size_t size);

c_proto void Curl_cpool_destroy(struct cpool * cpool, struct Curl_easy * admin);

c_proto void Curl_cpool_xfer_init(struct Curl_easy * data);

c_typedef enum { CPOOL_DO_KEEP, CPOOL_DO_IDLE, CPOOL_DO_CLOSE, CPOOL_DO_TERMINATE } cpool_do_result;

c_typedef_fn cpool_do_result Curl_cpool_return_cb(struct Curl_easy *, struct connectdata *, void *, const struct curltime *);

c_proto void Curl_cpool_return(struct Curl_easy * data, struct connectdata * conn, Curl_cpool_return_cb * cb, void * cbdata, const struct curltime * pnow);

c_proto void Curl_cpool_nw_changed(struct cpool * cpool, struct Curl_easy * admin);

c_struct ptrarray {
  void * * data;
  uint32_t n;
  uint32_t capacity;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct curl_pollfds;

c_fwd struct Curl_waitfds;

c_fwd struct Curl_multi;

c_fwd struct Curl_share;

c_fwd struct Curl_sigpipe_ctx;

c_struct cshutdn {
  struct ptrarray conns;
};

c_proto void Curl_cshutdn_init(struct cshutdn * cshutdn);

c_proto void Curl_cshutdn_destroy(struct cshutdn * cshutdn, struct Curl_easy * admin);

c_proto CURLcode Curl_cshutdn_add_pollfds(struct cshutdn * cshutdn, struct Curl_easy * admin, struct curl_pollfds * cpfds);

c_proto unsigned int Curl_cshutdn_add_waitfds(struct cshutdn * cshutdn, struct Curl_easy * admin, struct Curl_waitfds * cwfds);

c_proto void Curl_cshutdn_setfds(struct cshutdn * cshutdn, struct Curl_easy * admin, fd_set * read_fd_set, fd_set * write_fd_set, int * maxfd);

c_proto void Curl_cshutdn_perform(struct cshutdn * cshutdn, struct Curl_easy * admin, struct Curl_sigpipe_ctx * sigpipe_ctx);

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct easy_pollset;

c_struct curl_multi_ev {
  struct Curl_hash sh_entries;
};

c_proto void Curl_multi_ev_init(struct Curl_multi * multi, size_t hashsize);

c_proto void Curl_multi_ev_cleanup(struct Curl_multi * multi);

c_proto CURLMcode Curl_multi_ev_assign(struct Curl_multi * multi, curl_socket_t s, void * user_data);

c_proto CURLMcode Curl_multi_ev_assess_xfer(struct Curl_multi * multi, struct Curl_easy * data);

c_proto CURLMcode Curl_multi_ev_assess_xfer_bset(struct Curl_multi * multi, struct uint32_bset * set);

c_proto void Curl_multi_ev_dirty_xfers(struct Curl_multi * multi, curl_socket_t s);

c_proto void Curl_multi_ev_socket_done(struct Curl_multi * multi, struct Curl_easy * data, curl_socket_t s);

c_proto void Curl_multi_ev_xfer_done(struct Curl_multi * multi, struct Curl_easy * data);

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

c_proto void Curl_mntfy_init(struct Curl_multi * multi);

c_proto void Curl_mntfy_cleanup(struct Curl_multi * multi);

c_proto CURLMcode Curl_mntfy_enable(struct Curl_multi * multi, unsigned int type);

c_proto CURLMcode Curl_mntfy_disable(struct Curl_multi * multi, unsigned int type);

c_proto void Curl_mntfy_add(struct Curl_easy * data, unsigned int type);

c_proto void Curl_mntfy_remove(struct Curl_easy * data);

c_proto CURLMcode Curl_mntfy_dispatch_all(struct Curl_multi * multi);

c_proto int Curl_wakeup_init(curl_socket_t * socks, _Bool nonblocking);

c_proto void Curl_wakeup_destroy(curl_socket_t * socks);

c_proto int Curl_wakeup_signal(curl_socket_t * socks);

c_proto CURLcode Curl_wakeup_consume(curl_socket_t * socks, _Bool all);

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct easy_pollset;

c_fwd struct Curl_multi;

c_struct Curl_dnscache {
  struct Curl_hash entries;
};

c_proto void Curl_dnscache_init(struct Curl_dnscache * dns, size_t size);

c_proto void Curl_dnscache_destroy(struct Curl_dnscache * dns);

c_proto void Curl_dnscache_prune(struct Curl_easy * data, const struct curltime * pnow);

c_proto void Curl_dnscache_clear(struct Curl_easy * data);

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_typedef enum { MSTATE_INIT, MSTATE_PENDING, MSTATE_SETUP, MSTATE_CONNECT, MSTATE_CONNECTING, MSTATE_PROTOCONNECT, MSTATE_PROTOCONNECTING, MSTATE_DO, MSTATE_DOING, MSTATE_DOING_MORE, MSTATE_DID, MSTATE_PERFORMING, MSTATE_RATELIMITING, MSTATE_DONE, MSTATE_COMPLETED, MSTATE_MSGSENT, MSTATE_LAST } CURLMstate;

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
  int nc;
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

c_proto void Curl_init_CONNECT(struct Curl_easy * data);

c_proto CURLcode Curl_pretransfer(struct Curl_easy * data);

c_proto CURLcode Curl_sendrecv(struct Curl_easy * data);

c_proto CURLcode Curl_retry_request(struct Curl_easy * data, char * * url);

c_proto CURLcode Curl_xfer_write_done(struct Curl_easy * data, _Bool premature);

c_proto _Bool Curl_xfer_send_is_paused(struct Curl_easy * data);

c_proto _Bool Curl_xfer_recv_is_paused(struct Curl_easy * data);

c_proto CURLcode Curl_init_transfer(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_close(struct Curl_easy * * datap);

c_proto CURLcode Curl_connect(struct Curl_easy * data, _Bool * pconnected);

c_proto CURLcode Curl_1st_fatal(CURLcode r1, CURLcode r2);

c_proto timediff_t Curl_timeleft_now_ms(struct Curl_easy * data, const struct curltime * pnow);

c_proto timediff_t Curl_timeleft_total_now_ms(struct Curl_easy * data, const struct curltime * pnow);

c_proto curl_socket_t Curl_getconnectinfo(struct Curl_easy * data, struct connectdata * * connp);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_proto CURLcode Curl_conn_connect(struct Curl_easy * data, _Bool blocking, _Bool * done);

c_proto void Curl_cfchain_report_failed(struct Curl_easy * data, struct Curl_cfchain * chain);

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto int Curl_pgrsDone(struct Curl_easy * data, const struct curltime * pnow);

c_proto CURLcode Curl_pgrsUpdateX(struct Curl_easy * data, const struct curltime * pnow);

c_proto void Curl_pgrsUpdate_nometer(struct Curl_easy * data);

c_proto CURLcode Curl_pgrsCheck(struct Curl_easy * data);

c_proto void Curl_pgrsTime(struct Curl_easy * data, timerid timer);

c_proto void Curl_pgrsTimeWas(struct Curl_easy * data, timerid timer, struct curltime timestamp);

c_proto void Curl_pgrsCompleted(struct Curl_easy * data);

c_proto timediff_t Curl_pgrs_since_ms(struct Curl_easy * data, const struct curltime * pnow, timerid timer);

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

c_proto void Curl_expire(struct Curl_easy * data, timediff_t milli, expire_id eid);

c_proto void Curl_expire_set(struct Curl_easy * data, expire_id eid, timediff_t ms, const struct curltime * pnow);

c_proto void Curl_expire_latest(struct Curl_easy * data, expire_id eid, timediff_t ms, const struct curltime * pnow);

c_proto void Curl_expire_clear(struct Curl_easy * data, expire_id eid);

c_proto void Curl_expire_clear_all(struct Curl_easy * data);

c_proto CURLMcode Curl_update_timer(struct Curl_multi * multi);

c_proto void Curl_attach_connection(struct Curl_easy * data, struct connectdata * conn, _Bool matched);

c_proto void Curl_detach_connection(struct Curl_easy * data);

c_proto _Bool Curl_multiplex_wanted(const struct Curl_multi * multi);

c_proto _Bool Curl_is_connecting(struct Curl_easy * data);

c_proto void Curl_multi_connchanged(struct Curl_multi * multi);

c_proto CURLMcode Curl_multi_add_handle(struct Curl_multi * multi, struct Curl_easy * data);

c_proto CURLMcode Curl_multi_remove_handle(struct Curl_multi * multi, struct Curl_easy * data);

c_proto struct Curl_multi * Curl_multi_handle(uint32_t xfer_table_size, size_t ev_hashsize, size_t chashsize, size_t dnssize, size_t sesssize);

c_proto void Curl_multi_will_close(struct Curl_easy * data, curl_socket_t s);

c_proto CURLMcode Curl_multi_add_perform(struct Curl_multi * multi, struct Curl_easy * data, struct connectdata * conn);

c_proto uint32_t Curl_multi_max_concurrent_streams(struct Curl_multi * multi);

c_proto CURLMcode Curl_multi_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_multi_xfer_buf_borrow(struct Curl_easy * data, char * * pbuf, size_t * pbuflen);

c_proto void Curl_multi_xfer_buf_release(struct Curl_easy * data, char * buf);

c_proto CURLcode Curl_multi_xfer_ulbuf_borrow(struct Curl_easy * data, char * * pbuf, size_t * pbuflen);

c_proto void Curl_multi_xfer_ulbuf_release(struct Curl_easy * data, char * buf);

c_proto CURLcode Curl_multi_xfer_sockbuf_borrow(struct Curl_easy * data, size_t blen, char * * pbuf);

c_proto void Curl_multi_xfer_sockbuf_release(struct Curl_easy * data, char * buf);

c_proto struct Curl_easy * Curl_multi_get_easy(struct Curl_multi * multi, uint32_t mid);

c_proto _Bool Curl_multi_knows_easy(struct Curl_multi * multi, struct Curl_easy * data);

c_proto uint32_t Curl_multi_xfers_attached(struct Curl_multi * multi);

c_proto void Curl_multi_mark_dirty(struct Curl_easy * data);

c_proto void Curl_multi_clear_dirty(struct Curl_easy * data);

c_proto void Curl_multi_wakeup_internal(struct Curl_multi * multi);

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

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_proto const char * Curl_trc_mstate_name(int state);

c_proto void Curl_trc_easy_timers(struct Curl_easy * data);

c_proto void Curl_trc_timer(struct Curl_easy * data, int tid, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

c_global extern struct curl_trc_feat Curl_trc_feat_timer;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto int Curl_poll(struct pollfd * ufds, unsigned int nfds, timediff_t timeout_ms);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto void Curl_pollset_init(struct easy_pollset * ps);

c_proto void Curl_pollset_cleanup(struct easy_pollset * ps);

c_proto void Curl_pollset_reset(struct easy_pollset * ps);

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_proto _Bool Curl_pollset_want_recv(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock);

c_proto _Bool Curl_pollset_want_send(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock);

c_struct curl_pollfds {
  struct pollfd * pfds;
  unsigned int n;
  unsigned int count;
  curl_bit allocated_pfds : 1;
};

c_proto void Curl_pollfds_init(struct curl_pollfds * cpfds, struct pollfd * static_pfds, unsigned int static_count);

c_proto void Curl_pollfds_cleanup(struct curl_pollfds * cpfds);

c_proto CURLcode Curl_pollfds_add_ps(struct curl_pollfds * cpfds, struct easy_pollset * ps);

c_proto CURLcode Curl_pollfds_add_sock(struct curl_pollfds * cpfds, curl_socket_t sock, short events);

c_struct Curl_waitfds {
  struct curl_waitfd * wfds;
  unsigned int n;
  unsigned int count;
};

c_proto void Curl_waitfds_init(struct Curl_waitfds * cwfds, struct curl_waitfd * static_wfds, unsigned int static_count);

c_proto unsigned int Curl_waitfds_add_ps(struct Curl_waitfds * cwfds, struct easy_pollset * ps);

c_proto int curlx_wait_ms(timediff_t timeout_ms);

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

c_proto CURLcode Curl_ssl_scache_create(size_t max_peers, size_t max_sessions_per_peer, struct Curl_ssl_scache * * pscache);

c_proto void Curl_ssl_scache_destroy(struct Curl_ssl_scache * scache);

c_proto static void move_pending_to_connect(struct Curl_multi * multi, struct Curl_easy * data);

c_proto static CURLMcode add_next_timeout(const struct curltime * pnow, struct Curl_multi * multi, struct Curl_easy * data);

c_proto static void multi_timeout(struct Curl_multi * multi, timediff_t * pexire_offset_us, int * timeout_ms);

c_proto static void multi_schedule_pending(struct Curl_multi * multi);

c_proto static void multi_xfer_bufs_free(struct Curl_multi * multi);

c_proto static uint32_t multi_xfers_running(struct Curl_multi * multi);

c_typedef void (*mstate_enter_func)(struct Curl_easy *, CURLMstate);

c_fn static void mstate_enter_connect(struct Curl_easy * data, CURLMstate from_state) {
  (void)from_state;
  Curl_init_CONNECT(data);
}

c_fn static void mstate_enter_did(struct Curl_easy * data, CURLMstate from_state) {
  (void)from_state;
  data->req.chunk = 0;
  Curl_pgrsTime(data, TIMER_PRETRANSFER);
  if (!((data)->req.io_flags & (1 << 1)))
    Curl_pgrsTime(data, TIMER_POSTRANSFER);
}

c_fn static void mstate_enter_done(struct Curl_easy * data, CURLMstate from_state) {
  (void)from_state;
  do {
    if ((data) && (data)->multi && (data)->multi->ntfy.ntfy_cb)
      Curl_mntfy_add((data), (1));
  } while (0);
}

c_fn static void mstate_enter_completed(struct Curl_easy * data, CURLMstate from_state) {
  if ((from_state >= MSTATE_DO) && (from_state < MSTATE_DID)) {
    Curl_pgrsTime(data, TIMER_PRETRANSFER);
    Curl_pgrsTime(data, TIMER_POSTRANSFER);
    Curl_pgrsTime(data, TIMER_STARTTRANSFER);
  }
  do {
  } while (0);
  Curl_pgrsCompleted(data);
  if (from_state < MSTATE_DONE)
    do {
      if ((data) && (data)->multi && (data)->multi->ntfy.ntfy_cb)
        Curl_mntfy_add((data), (1));
    } while (0);
  do {
  } while (0);
  Curl_uint32_bset_remove(&data->multi->process, data->mid);
  Curl_uint32_bset_remove(&data->multi->pending, data->mid);
  if (Curl_uint32_bset_empty(&data->multi->process)) {
    multi_xfer_bufs_free(data->multi);
  }
  Curl_detach_connection(data);
  Curl_expire_clear_all(data);
}

c_fn static void mstate(struct Curl_easy * data, uint8_t state) {
  uint8_t oldstate = data->mstate;
  static const mstate_enter_func state_enter[16] = {
    ((void *)0), ((void *)0), ((void *)0), mstate_enter_connect, ((void *)0), ((void *)0), ((void *)0), ((void *)0),
    ((void *)0), ((void *)0), mstate_enter_did, ((void *)0), ((void *)0), mstate_enter_done, mstate_enter_completed, ((void *)0)
  };
  if (oldstate == state)
    return;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "-> [%s]", Curl_trc_mstate_name((int)(state)));
  } while (0);
  data->mstate = (uint8_t)state;
  if (state_enter[state])
    state_enter[state](data, (CURLMstate)oldstate);
}

c_fn static void ph_freeentry(void * p) {
  (void)p;
  do {
  } while (0);
}

c_fn static void multi_addmsg(struct Curl_multi * multi, struct Curl_easy * data) {
  if (Curl_uint32_bset_empty(&multi->msgsent))
    do {
      if ((multi->admin) && (multi->admin)->multi && (multi->admin)->multi->ntfy.ntfy_cb)
        Curl_mntfy_add((multi->admin), (0));
    } while (0);
  Curl_uint32_bset_add(&multi->msgsent, data->mid);
}

c_proto static void multi_timeouts_init(struct Curl_easy * data);

c_fn struct Curl_multi * Curl_multi_handle(uint32_t xfer_table_size, size_t ev_hashsize, size_t chashsize, size_t dnssize, size_t sesssize) {
  struct curltime created;
  struct Curl_multi * multi = Curl_ccalloc(1, (sizeof(struct Curl_multi)));
  if (!multi)
    return ((void *)0);
  multi->magic = 764702;
  multi->admin = curl_easy_init();
  if (!multi->admin) {
    Curl_cfree(multi);
    return ((void *)0);
  }
  multi->admin->multi = multi;
  multi->admin->state.internal = 1;
  curlx_pnow(&created);
  Curl_timeouts_init(&multi->timeouts, &created);
  multi_timeouts_init(multi->admin);
  Curl_dnscache_init(&multi->dnscache, dnssize);
  Curl_mntfy_init(multi);
  Curl_multi_ev_init(multi, ev_hashsize);
  Curl_uint32_tbl_init(&multi->xfers);
  Curl_uint32_bset_init(&multi->process);
  Curl_uint32_bset_init(&multi->dirty);
  Curl_uint32_bset_init(&multi->pending);
  Curl_uint32_bset_init(&multi->msgsent);
  Curl_hash_init(&multi->proto_hash, 23, CURL_HASH_TYPE_BYTES, ph_freeentry);
  Curl_cshutdn_init(&multi->cshutdn);
  multi->multiplexing = 1;
  multi->max_concurrent_streams = 100;
  multi->wakeup_pair[0] = (-1);
  multi->wakeup_pair[1] = (-1);
  multi->wakeup_internal[0] = (-1);
  multi->wakeup_internal[1] = (-1);
  if (Curl_uint32_bset_resize(&multi->process, xfer_table_size) || Curl_uint32_bset_resize(&multi->pending, xfer_table_size) || Curl_uint32_bset_resize(&multi->dirty, xfer_table_size) || Curl_uint32_bset_resize(&multi->msgsent, xfer_table_size) || Curl_uint32_tbl_resize(&multi->xfers, xfer_table_size))
    goto error;
  Curl_uint32_tbl_add(&multi->xfers, multi->admin, &multi->admin->mid);
  Curl_uint32_bset_add(&multi->process, multi->admin->mid);
  Curl_cpool_init(&multi->cpool, ((void *)0), chashsize);
  if (Curl_ssl_scache_create(sesssize, 2, &multi->ssl_scache))
    goto error;
  if (Curl_wakeup_init(multi->wakeup_pair, 1) < 0)
    goto error;
  if (Curl_wakeup_init(multi->wakeup_internal, 1) < 0)
    goto error;
  if (Curl_probeipv6(multi))
    goto error;
  if (xfer_table_size < 128) {
    if (Curl_async_thrdd_multi_init(multi, 0, 2, 10))
      goto error;
  } else {
    if (Curl_async_thrdd_multi_init(multi, 0, 20, 2000))
      goto error;
  }
  return multi;
  error:
  Curl_async_thrdd_multi_destroy(multi, 1);
  Curl_multi_ev_cleanup(multi);
  Curl_hash_destroy(&multi->proto_hash);
  Curl_dnscache_destroy(&multi->dnscache);
  Curl_cpool_destroy(&multi->cpool, multi->admin);
  Curl_cshutdn_destroy(&multi->cshutdn, multi->admin);
  Curl_ssl_scache_destroy(multi->ssl_scache);
  if (multi->admin) {
    Curl_multi_ev_xfer_done(multi, multi->admin);
    multi->admin->multi = ((void *)0);
    Curl_close(&multi->admin);
  }
  Curl_mntfy_cleanup(multi);
  Curl_uint32_bset_destroy(&multi->process);
  Curl_uint32_bset_destroy(&multi->dirty);
  Curl_uint32_bset_destroy(&multi->pending);
  Curl_uint32_bset_destroy(&multi->msgsent);
  Curl_uint32_tbl_destroy(&multi->xfers);
  Curl_wakeup_destroy(multi->wakeup_pair);
  Curl_wakeup_destroy(multi->wakeup_internal);
  Curl_cfree(multi);
  return ((void *)0);
}

c_fn CURLM * curl_multi_init(void) {
  return Curl_multi_handle(128, 911, 97, 71, 25);
}

c_fn _Bool Curl_is_connecting(struct Curl_easy * data) {
  return (data->mstate < MSTATE_DO) || data->state.still_connecting;
}

c_fn static CURLMcode multi_assess_wakeup(struct Curl_multi * multi) {
  if (multi->socket_cb)
    return Curl_multi_ev_assess_xfer(multi, multi->admin);
  return CURLM_OK;
}

c_fn static CURLMcode multi_xfers_add(struct Curl_multi * multi, struct Curl_easy * data) {
  uint32_t capacity = Curl_uint32_tbl_capacity(&multi->xfers);
  uint32_t new_size = 0;
  const uint32_t max_capacity = (2147483647 * 2U + 1U) - 1;
  if (capacity < max_capacity) {
    uint32_t used = Curl_uint32_tbl_count(&multi->xfers);
    uint32_t unused = capacity - used;
    uint32_t min_unused = ((capacity >> 3) > (4) ? (capacity >> 3) : (4));
    if (unused < min_unused) {
      uint32_t growth = ((((capacity >> 1) > (128) ? (capacity >> 1) : (128))) < (2048) ? (((capacity >> 1) > (128) ? (capacity >> 1) : (128))) : (2048));
      if ((max_capacity - growth) <= capacity)
        new_size = max_capacity;
      else
        new_size = capacity + growth;
    }
  }
  if (new_size > capacity) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "increasing xfer table size to %u", new_size);
    } while (0);
    if (Curl_uint32_bset_resize(&multi->process, new_size) || Curl_uint32_bset_resize(&multi->dirty, new_size) || Curl_uint32_bset_resize(&multi->pending, new_size) || Curl_uint32_bset_resize(&multi->msgsent, new_size) || Curl_uint32_tbl_resize(&multi->xfers, new_size))
      return CURLM_OUT_OF_MEMORY;
  }
  if (!Curl_uint32_tbl_add(&multi->xfers, data, &data->mid)) {
    do {
    } while (0);
    return CURLM_OUT_OF_MEMORY;
  }
  return CURLM_OK;
}

c_fn CURLMcode Curl_multi_add_handle(struct Curl_multi * multi, struct Curl_easy * data) {
  CURLMcode mresult;
  if (data->multi)
    return CURLM_ADDED_ALREADY;
  if (multi->dead) {
    if ((Curl_uint32_tbl_count(&multi->xfers) != 1) || !Curl_uint32_tbl_contains(&multi->xfers, 0))
      return CURLM_ABORTED_BY_CALLBACK;
    multi->dead = 0;
    Curl_uint32_bset_clear(&multi->process);
    Curl_uint32_bset_clear(&multi->dirty);
    Curl_uint32_bset_clear(&multi->pending);
    Curl_uint32_bset_clear(&multi->msgsent);
  }
  if (data->conn) {
    struct connectdata * conn = data->conn;
    Curl_detach_connection(data);
    Curl_conn_close(data, conn, 1);
  }
  if (data->multi_easy) {
    curl_multi_cleanup(data->multi_easy);
    data->multi_easy = ((void *)0);
  }
  if (multi_xfers_add(multi, data))
    return CURLM_OUT_OF_MEMORY;
  multi_timeouts_init(data);
  if (data->set.errorbuffer)
    data->set.errorbuffer[0] = 0;
  data->state.os_errno = 0;
  data->multi = multi;
  mstate(data, MSTATE_INIT);
  data->state.really_alive = 0;
  Curl_uint32_bset_add(&multi->process, data->mid);
  ++multi->xfers_alive;
  ++multi->xfers_total_ever;
  Curl_cpool_xfer_init(data);
  do {
  } while (0);
  Curl_multi_mark_dirty(data);
  mresult = Curl_update_timer(multi);
  if (mresult) {
    Curl_uint32_bset_remove(&multi->process, data->mid);
    Curl_uint32_bset_remove(&multi->dirty, data->mid);
    .-multi->xfers_alive;
    data->multi = ((void *)0);
    Curl_uint32_tbl_remove(&multi->xfers, data->mid);
    data->mid = (4294967295U);
    return mresult;
  }
  multi->admin->set.timeout = data->set.timeout;
  multi->admin->set.server_response_timeout = data->set.server_response_timeout;
  multi->admin->set.no_signal = data->set.no_signal;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "added to multi, mid=%u, running=%u, total=%u", data->mid, multi_xfers_running(multi), Curl_uint32_tbl_count(&multi->xfers));
  } while (0);
  return CURLM_OK;
}

c_fn CURLMcode curl_multi_add_handle(CURLM * m, CURL * curl) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_add_handle, &mresult) && (m)) {
    struct Curl_easy * data = curl;
    if (!((data) && ((data)->magic == 3235830701U)) || data->state.internal)
      mresult = CURLM_BAD_EASY_HANDLE;
    else
      mresult = Curl_multi_add_handle(m, data);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_struct multi_done_ctx {
  curl_bit premature : 1;
};

c_fn static _Bool multi_conn_should_close(struct connectdata * conn, struct Curl_easy * data, _Bool premature) {
  if (conn->bits.close)
    return 1;
  if (data->set.reuse_forbid)
    return 1;
  if (!data->set.connect_only && conn->scheme && !(conn->scheme->flags & (1 << 16)))
    return 1;
  if (premature && !Curl_conn_is_multiplex(conn))
    return 1;
  return 0;
}

c_fn static cpool_do_result multi_done_locked(struct Curl_easy * data, struct connectdata * conn, void * userdata, const struct curltime * pnow) {
  struct multi_done_ctx * mdctx = userdata;
  (void)pnow;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "multi_done_locked, in use=%u", conn->attached_xfers);
  } while (0);
  if ((!!(conn)->attached_xfers)) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "Connection still in use %u, no more multi_done now!", conn->attached_xfers);
    } while (0);
    return CPOOL_DO_KEEP;
  }
  if (multi_conn_should_close(conn, data, (_Bool)mdctx->premature)) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "multi_done, terminating conn #%ld to %s:%u, forbid=%d, close=%d, premature=%d, conn_multiplex=%d", conn->connection_id, conn->origin->user_hostname, conn->origin->port, data->set.reuse_forbid, conn->bits.close, mdctx->premature, Curl_conn_is_multiplex(conn));
    } while (0);
    Curl_conncontrol((conn), 1);
    return mdctx->premature ? CPOOL_DO_TERMINATE : CPOOL_DO_CLOSE;
  } else
    if (!Curl_conn_get_max_concurrent(data, conn)) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "multi_done, conn #%ld to %s:%u was shutdown by server, not reusing", conn->connection_id, conn->origin->user_hostname, conn->origin->port);
      } while (0);
      Curl_conncontrol((conn), 1);
      return mdctx->premature ? CPOOL_DO_TERMINATE : CPOOL_DO_CLOSE;
    } else {
      return CPOOL_DO_IDLE;
    }
}

c_fn static CURLcode multi_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  CURLcode result;
  struct connectdata * conn = data->conn;
  const struct curltime * pnow = Curl_pgrs_now(data);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "multi_done: status: %d prem: %d done: %d", (int)status, (int)premature, data->state.done);
  } while (0);
  if (data->state.done) {
    return CURLE_OK;
  }
  data->state.done = 1;
  Curl_resolv_shutdown_all(data);
  do {
    Curl_cfree(data->req.newurl);
    (data->req.newurl) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->req.location);
    (data->req.location) = ((void *)0);
  } while (0);
  switch (status) {
  case CURLE_ABORTED_BY_CALLBACK:
  case CURLE_READ_ERROR:
  case CURLE_WRITE_ERROR:
    premature = 1;
  __c_fallthrough;
  default:
    break;
  }
  if (conn && conn->scheme->run->done && (data->mstate >= MSTATE_PROTOCONNECT))
    result = conn->scheme->run->done(data, status, premature);
  else
    result = status;
  if (data->mstate > MSTATE_CONNECTING && (result != CURLE_ABORTED_BY_CALLBACK)) {
    int rc = Curl_pgrsDone(data, pnow);
    if (!result && rc)
      result = CURLE_ABORTED_BY_CALLBACK;
  }
  result = Curl_1st_fatal(result, Curl_xfer_write_done(data, premature));
  if (!result)
    result = Curl_req_done(&data->req, data, premature);
  if (conn) {
    struct multi_done_ctx mdctx;
    Curl_conn_ev_data_done(data, premature);
    Curl_detach_connection(data);
    Curl_dnscache_prune(data, pnow);
    memset(&mdctx, 0, (sizeof((mdctx))));
    mdctx.premature = premature;
    Curl_cpool_return(data, conn, multi_done_locked, &mdctx, pnow);
    if (data->multi)
      multi_schedule_pending(data->multi);
  }
  Curl_netrc_cleanup(&data->state.netrc);
  return result;
}

c_fn CURLMcode Curl_multi_remove_handle(struct Curl_multi * multi, struct Curl_easy * data) {
  CURLMcode mresult;
  uint32_t mid;
  if (!data->multi)
    return CURLM_OK;
  if (data->multi != multi)
    return CURLM_BAD_EASY_HANDLE;
  if (data->mid == (4294967295U)) {
    do {
    } while (0);
    return CURLM_INTERNAL_ERROR;
  }
  if (Curl_uint32_tbl_get(&multi->xfers, data->mid) != data) {
    do {
    } while (0);
    return CURLM_INTERNAL_ERROR;
  }
  if (data->conn) {
    _Bool premature = (data->mstate < MSTATE_COMPLETED);
    if (premature && (data->mstate > MSTATE_DO))
      Curl_conncontrol((data->conn), 2);
    (void)multi_done(data, (CURLcode)data->done, premature);
  }
  Curl_expire_clear_all(data);
  if (data->mstate != MSTATE_MSGSENT)
    .-multi->xfers_alive;
  if (data->state.really_alive) {
    data->state.really_alive = 0;
    .-multi->xfers_really_alive;
    if (!multi->xfers_really_alive)
      (void)multi_assess_wakeup(multi);
  }
  Curl_wildcard_dtor(&data->wildcard);
  data->mstate = MSTATE_COMPLETED;
  Curl_detach_connection(data);
  Curl_multi_ev_xfer_done(multi, data);
  Curl_mntfy_remove(data);
  if (data->set.connect_only) {
    if (data->multi_easy) {
      if (data->state.last_conn_id != -1) {
        struct connectdata * conn;
        (void)Curl_getconnectinfo(data, &conn);
        if (conn && conn->bits.connect_only)
          Curl_conncontrol((conn), 1);
      }
    } else {
      struct connectdata * conn;
      (void)Curl_getconnectinfo(data, &conn);
      if (conn)
        Curl_conn_close(data, conn, 1);
    }
  }
  mid = data->mid;
  do {
  } while (0);
  Curl_uint32_tbl_remove(&multi->xfers, mid);
  Curl_uint32_bset_remove(&multi->process, mid);
  Curl_uint32_bset_remove(&multi->dirty, mid);
  Curl_uint32_bset_remove(&multi->pending, mid);
  Curl_uint32_bset_remove(&multi->msgsent, mid);
  data->multi = ((void *)0);
  data->mid = (4294967295U);
  data->master_mid = (4294967295U);
  multi_schedule_pending(multi);
  mresult = Curl_update_timer(multi);
  if (mresult)
    return mresult;
  mresult = multi_assess_wakeup(multi);
  if (mresult) {
    Curl_failf(data, "error enabling wakeup listening: %d", mresult);
    return mresult;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "removed from multi, mid=%u, running=%u, total=%u", mid, multi_xfers_running(multi), Curl_uint32_tbl_count(&multi->xfers));
  } while (0);
  return CURLM_OK;
}

c_fn CURLMcode curl_multi_remove_handle(CURLM * m, CURL * curl) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_remove_handle, &mresult) && (m)) {
    struct Curl_easy * data = curl;
    if (!((data) && ((data)->magic == 3235830701U)) || data->state.internal)
      mresult = CURLM_BAD_EASY_HANDLE;
    else
      mresult = Curl_multi_remove_handle(m, data);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn _Bool Curl_multiplex_wanted(const struct Curl_multi * multi) {
  return multi && multi->multiplexing;
}

c_fn void Curl_detach_connection(struct Curl_easy * data) {
  struct connectdata * conn = data->conn;
  if (conn) {
    do {
    } while (0);
    if (conn->attached_xfers) {
      conn->attached_xfers.-;
      if (!conn->attached_xfers)
        conn->attached_multi = ((void *)0);
    }
  }
  data->conn = ((void *)0);
}

c_fn void Curl_attach_connection(struct Curl_easy * data, struct connectdata * conn, _Bool matched) {
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  data->conn = conn;
  if (matched) {
    data->state.last_conn_id = conn->connection_id;
    data->state.last_cpid = conn->cpid;
  } else
    do {
    } while (0);
  conn->attached_xfers++;
  if (!conn->attached_multi)
    conn->attached_multi = data->multi;
  do {
  } while (0);
  if (conn->scheme && conn->scheme->run->attach)
    conn->scheme->run->attach(data, conn);
}

c_fn static CURLcode multi_cfchain_adjust_ps(struct Curl_easy * data, struct Curl_cfchain * chain, _Bool recv_blocked, _Bool send_blocked, struct easy_pollset * ps) {
  CURLcode result;
  if (chain->sock != (-1)) {
    if (recv_blocked && Curl_pollset_want_recv(data, ps, chain->sock) && !Curl_cfchain_wants_maintenance(chain)) {
      result = Curl_pollset_change(data, ps, chain->sock, 0, 1);
      if (result)
        return result;
    }
    if (send_blocked && Curl_pollset_want_send(data, ps, chain->sock)) {
      result = Curl_pollset_change(data, ps, chain->sock, 0, 2);
      if (result)
        return result;
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode multi_adjust_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  _Bool send_blocked;
  _Bool recv_blocked;
  CURLcode result = CURLE_OK;
  if (!ps->n)
    return CURLE_OK;
  recv_blocked = (Curl_rlimit_avail(&data->progress.dl.rlimit, ((void *)0)) <= 0);
  send_blocked = (Curl_rlimit_avail(&data->progress.ul.rlimit, ((void *)0)) <= 0);
  if (send_blocked || recv_blocked) {
    result = multi_cfchain_adjust_ps(data, &conn->chain, recv_blocked, send_blocked, ps);
  }
  if (!recv_blocked && (data->mstate != MSTATE_RATELIMITING) && Curl_pollset_want_recv(data, ps, conn->chain.sock) && Curl_conn_data_pending(data)) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "pollset[] has POLLIN, but there is still buffered input -> mark as dirty");
    } while (0);
    Curl_multi_mark_dirty(data);
  }
  return result;
}

c_fn static CURLcode mstate_connecting_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (Curl_xfer_recv_is_paused(data))
    return CURLE_OK;
  if (conn->chain.sock != (-1)) {
    result = Curl_pollset_change(data, ps, conn->chain.sock, 1, 0);
    if (!result)
      result = multi_adjust_pollset(data, ps);
  }
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static CURLcode mstate_protocol_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (conn->scheme->run->proto_pollset)
    result = conn->scheme->run->proto_pollset(data, ps);
  else {
    curl_socket_t sockfd = conn->chain.sock;
    if (sockfd != (-1)) {
      result = Curl_pollset_change(data, ps, sockfd, 1, 0);
    }
  }
  if (!result)
    result = multi_adjust_pollset(data, ps);
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static CURLcode mstate_do_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (conn->scheme->run->doing_pollset)
    result = conn->scheme->run->doing_pollset(data, ps);
  else
    if (conn->bits.want_send) {
      result = Curl_pollset_change(data, ps, conn->chain.sock, 2, 0);
    }
  if (!result)
    result = multi_adjust_pollset(data, ps);
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static CURLcode mstate_domore_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (conn->scheme->run->domore_pollset)
    result = conn->scheme->run->domore_pollset(data, ps);
  else
    if (conn->bits.want_send) {
      result = Curl_pollset_change(data, ps, conn->chain.sock, 2, 0);
    }
  if (!result)
    result = multi_adjust_pollset(data, ps);
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static CURLcode mstate_perform_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (conn->scheme->run->perform_pollset)
    result = conn->scheme->run->perform_pollset(data, ps);
  else {
    if (Curl_req_want_recv(data) && conn->bits.want_recv) {
      result = Curl_pollset_change(data, ps, conn->chain.sock, 1, 0);
    }
    if (!result && Curl_req_want_send(data) && conn->bits.want_send) {
      result = Curl_pollset_change(data, ps, conn->chain.sock, 2, 0);
    }
  }
  if (!result)
    result = multi_adjust_pollset(data, ps);
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static CURLcode mstate_ratelimit_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  if (conn && Curl_cfchain_wants_maintenance(&conn->chain)) {
    if (conn->chain.sock != (-1))
      result = Curl_pollset_change(data, ps, conn->chain.sock, 1, 0);
  }
  if (!result)
    result = multi_adjust_pollset(data, ps);
  if (!result)
    result = Curl_conn_adjust_pollset(data, conn, ps);
  return result;
}

c_fn static size_t multi_timeouts_count(struct expire_timers * timeouts) {
  size_t n = 0;
  uint8_t eid = timeouts->first;
  for (; eid < EXPIRE_LAST; eid = timeouts->next[eid])
    ++n;
  return n;
}

c_fn CURLMcode Curl_multi_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  CURLcode result = CURLE_OK;
  Curl_pollset_reset(ps);
  if (data->multi && (data == data->multi->admin) && data->multi->xfers_really_alive) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "adding wakeup, %u xfers really alive", data->multi->xfers_really_alive);
    } while (0);
    result = Curl_pollset_change(data, ps, data->multi->wakeup_internal[0], 1, 0);
  }
  if (!result && data->conn) {
    switch (data->mstate) {
    case MSTATE_INIT:
    case MSTATE_PENDING:
    case MSTATE_SETUP:
    case MSTATE_CONNECT:
      break;
    case MSTATE_CONNECTING:
      result = mstate_connecting_pollset(data, ps);
    break;
    case MSTATE_PROTOCONNECT:
    case MSTATE_PROTOCONNECTING:
      result = mstate_protocol_pollset(data, ps);
    break;
    case MSTATE_DO:
    case MSTATE_DOING:
      result = mstate_do_pollset(data, ps);
    break;
    case MSTATE_DOING_MORE:
      result = mstate_domore_pollset(data, ps);
    break;
    case MSTATE_DID:
    case MSTATE_PERFORMING:
      result = mstate_perform_pollset(data, ps);
    break;
    case MSTATE_RATELIMITING:
      result = mstate_ratelimit_pollset(data, ps);
    break;
    case MSTATE_DONE:
    case MSTATE_COMPLETED:
    case MSTATE_MSGSENT:
      break;
    default:
      Curl_failf(data, "multi_getsock: unexpected multi state %d", (int)data->mstate);
    do {
    } while (0);
    break;
    }
  }
  if (result) {
    if (result == CURLE_OUT_OF_MEMORY)
      return CURLM_OUT_OF_MEMORY;
    Curl_failf(data, "error determining pollset: %d", (int)result);
    return CURLM_INTERNAL_ERROR;
  }
  if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1)) {
    size_t timeout_count = multi_timeouts_count(&data->state.timeouts);
    switch (ps->n) {
    case 0:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "pollset[], timeouts=%zu, paused %d/%d (r/w)", timeout_count, Curl_xfer_send_is_paused(data), Curl_xfer_recv_is_paused(data));
      } while (0);
    break;
    case 1:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "pollset[fd=%d %s%s], timeouts=%zu", ps->sockets[0], (ps->actions[0] & 1) ? "IN" : "", (ps->actions[0] & 2) ? "OUT" : "", timeout_count);
      } while (0);
    break;
    case 2:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "pollset[fd=%d %s%s, fd=%d %s%s], timeouts=%zu", ps->sockets[0], (ps->actions[0] & 1) ? "IN" : "", (ps->actions[0] & 2) ? "OUT" : "", ps->sockets[1], (ps->actions[1] & 1) ? "IN" : "", (ps->actions[1] & 2) ? "OUT" : "", timeout_count);
      } while (0);
    break;
    default:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "pollset[fds=%u], timeouts=%zu", ps->n, timeout_count);
      } while (0);
    break;
    }
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1))
        Curl_trc_easy_timers(data);
    } while (0);
  }
  return CURLM_OK;
}

c_fn CURLMcode curl_multi_fdset(CURLM * m, fd_set * read_fd_set, fd_set * write_fd_set, fd_set * exc_fd_set, int * max_fd) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_fdset, &mresult) && (m)) {
    struct Curl_multi * multi = m;
    struct easy_pollset ps;
    int this_max_fd = -1;
    unsigned int i;
    uint32_t mid;
    (void)exc_fd_set;
    Curl_pollset_init(&ps);
    if (Curl_uint32_bset_first(&multi->process, &mid)) {
      do {
        struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
        if (!data) {
          do {
          } while (0);
          continue;
        }
        Curl_multi_pollset(data, &ps);
        for (i = 0; i < ps.n; i++) {
          if (!((ps.sockets[i]) < 1024))
            continue;
          if (ps.actions[i] & 1)
            ((void)(((read_fd_set)->fds_bits)[((ps.sockets[i]) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((ps.sockets[i]) % (8 * (int)(sizeof(__fd_mask))))))));
          if (ps.actions[i] & 2)
            ((void)(((write_fd_set)->fds_bits)[((ps.sockets[i]) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((ps.sockets[i]) % (8 * (int)(sizeof(__fd_mask))))))));
          if ((int)ps.sockets[i] > this_max_fd)
            this_max_fd = (int)ps.sockets[i];
        }
      } while (Curl_uint32_bset_next(&multi->process, mid, &mid));
    }
    Curl_cshutdn_setfds(&multi->cshutdn, multi->admin, read_fd_set, write_fd_set, &this_max_fd);
    *max_fd = this_max_fd;
    Curl_pollset_cleanup(&ps);
    mresult = CURLM_OK;
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_waitfds(CURLM * m, struct curl_waitfd * ufds, unsigned int size, unsigned int * fd_count) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_waitfds, &mresult) && (m)) {
    struct Curl_waitfds cwfds;
    struct Curl_multi * multi = m;
    struct easy_pollset ps;
    unsigned int need = 0;
    uint32_t mid;
    if (!ufds && (size || !fd_count)) {
      mresult = CURLM_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    Curl_pollset_init(&ps);
    Curl_waitfds_init(&cwfds, ufds, size);
    mresult = CURLM_OK;
    if (Curl_uint32_bset_first(&multi->process, &mid)) {
      do {
        struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
        if (!data) {
          do {
          } while (0);
          Curl_uint32_bset_remove(&multi->process, mid);
          Curl_uint32_bset_remove(&multi->dirty, mid);
          continue;
        }
        Curl_multi_pollset(data, &ps);
        need += Curl_waitfds_add_ps(&cwfds, &ps);
      } while (Curl_uint32_bset_next(&multi->process, mid, &mid));
    }
    need += Curl_cshutdn_add_waitfds(&multi->cshutdn, multi->admin, &cwfds);
    if (need != cwfds.n && ufds)
      mresult = CURLM_OUT_OF_MEMORY;
    if (fd_count)
      *fd_count = need;
    Curl_pollset_cleanup(&ps);
  }
  out:
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn static CURLMcode multi_posix_poll(struct Curl_multi * multi, struct curl_pollfds * cpfds, unsigned int curl_nfds, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, _Bool extrawait, int * pnevents) {
  CURLMcode mresult = CURLM_OK;
  int nevents = 0;
  size_t i;
  (void)multi;
  if (cpfds->n) {
    int pollrc = Curl_poll(cpfds->pfds, cpfds->n, timeout_ms);
    if (pollrc < 0) {
      mresult = CURLM_UNRECOVERABLE_POLL;
      goto out;
    }
    nevents = pollrc;
    for (i = 0; i < extra_nfds; i++) {
      unsigned int r = (unsigned int)cpfds->pfds[curl_nfds + i].revents;
      unsigned short mask = 0;
      if (r & 1)
        mask |= 1;
      if (r & 4)
        mask |= 4;
      if (r & 2)
        mask |= 2;
      extra_fds[i].revents = (short)mask;
    }
  } else
    if (extrawait) {
      curlx_wait_ms(timeout_ms);
    }
  out:
  *pnevents = nevents;
  return mresult;
}

c_fn static CURLMcode multi_wait(struct Curl_multi * multi, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret, _Bool extrawait) {
  size_t i;
  int timeout_internal;
  int nevents = 0;
  struct easy_pollset ps;
  struct pollfd a_few_on_stack[10];
  struct curl_pollfds cpfds;
  unsigned int curl_nfds = 0;
  struct Curl_easy * data = ((void *)0);
  CURLMcode mresult = CURLM_OK;
  uint32_t mid;
  int wakeup_idx = -1;
  if (timeout_ms < 0)
    return CURLM_BAD_FUNCTION_ARGUMENT;
  Curl_pollset_init(&ps);
  Curl_pollfds_init(&cpfds, a_few_on_stack, 10);
  if (Curl_uint32_bset_first(&multi->process, &mid)) {
    do {
      data = Curl_multi_get_easy(multi, mid);
      if (!data) {
        do {
        } while (0);
        Curl_uint32_bset_remove(&multi->process, mid);
        Curl_uint32_bset_remove(&multi->dirty, mid);
        continue;
      }
      Curl_multi_pollset(data, &ps);
      if (Curl_pollfds_add_ps(&cpfds, &ps)) {
        mresult = CURLM_OUT_OF_MEMORY;
        goto out;
      }
    } while (Curl_uint32_bset_next(&multi->process, mid, &mid));
  }
  if (Curl_cshutdn_add_pollfds(&multi->cshutdn, multi->admin, &cpfds)) {
    mresult = CURLM_OUT_OF_MEMORY;
    goto out;
  }
  if (extrawait || cpfds.n || extra_nfds) {
    wakeup_idx = cpfds.n;
    if (Curl_pollfds_add_sock(&cpfds, multi->wakeup_pair[0], 1)) {
      mresult = CURLM_OUT_OF_MEMORY;
      goto out;
    }
  }
  curl_nfds = cpfds.n;
  for (i = 0; i < extra_nfds; i++) {
    unsigned short events = 0;
    if (extra_fds[i].events & 1)
      events |= 1;
    if (extra_fds[i].events & 2)
      events |= 2;
    if (extra_fds[i].events & 4)
      events |= 4;
    if (Curl_pollfds_add_sock(&cpfds, extra_fds[i].fd, events)) {
      mresult = CURLM_OUT_OF_MEMORY;
      goto out;
    }
  }
  multi_timeout(multi, ((void *)0), &timeout_internal);
  if ((timeout_internal >= 0) && (timeout_internal < timeout_ms))
    timeout_ms = timeout_internal;
  if (data)
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "multi_wait(fds=%u, timeout=%d) tinternal=%d", cpfds.n, timeout_ms, timeout_internal);
    } while (0);
  mresult = multi_posix_poll(multi, &cpfds, curl_nfds, extra_fds, extra_nfds, timeout_ms, extrawait, &nevents);
  if (nevents && (wakeup_idx >= 0)) {
    if (cpfds.pfds[wakeup_idx].revents & 1) {
      (void)Curl_wakeup_consume(multi->wakeup_pair, 1);
      nevents.-;
    }
  }
  out:
  Curl_pollset_cleanup(&ps);
  Curl_pollfds_cleanup(&cpfds);
  if (ret)
    *ret = nevents;
  return mresult;
}

c_fn CURLMcode curl_multi_wait(CURLM * m, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_wait, &mresult) && (m)) {
    mresult = multi_wait(m, extra_fds, extra_nfds, timeout_ms, ret, 0);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_poll(CURLM * m, struct curl_waitfd * extra_fds, unsigned int extra_nfds, int timeout_ms, int * ret) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_poll, &mresult) && (m)) {
    mresult = multi_wait(m, extra_fds, extra_nfds, timeout_ms, ret, 1);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_wakeup(CURLM * m) {
  struct Curl_multi * multi = m;
  CURLMcode mresult = CURLM_WAKEUP_FAILURE;
  if (!((multi) && (multi)->magic == 764702))
    return CURLM_BAD_HANDLE;
  if (!Curl_wakeup_signal(multi->wakeup_pair))
    mresult = CURLM_OK;
  return mresult;
}

c_fn void Curl_multi_wakeup_internal(struct Curl_multi * multi) {
  if (((multi) && (multi)->magic == 764702))
    Curl_wakeup_signal(multi->wakeup_internal);
  else
    do {
    } while (0);
}

c_fn static _Bool multi_ischanged(struct Curl_multi * multi, _Bool clear) {
  _Bool retval = 0;
  do {
  } while (0);
  if (multi) {
    retval = (_Bool)multi->recheckstate;
    if (clear)
      multi->recheckstate = 0;
  }
  return retval;
}

c_fn void Curl_multi_connchanged(struct Curl_multi * multi) {
  if (multi)
    multi->recheckstate = 1;
}

c_fn CURLMcode Curl_multi_add_perform(struct Curl_multi * multi, struct Curl_easy * data, struct connectdata * conn) {
  CURLMcode mresult;
  mresult = Curl_multi_add_handle(multi, data);
  if (!mresult) {
    CURLcode result;
    result = Curl_init_transfer(data, ((void *)0));
    if (result) {
      Curl_multi_remove_handle(multi, data);
      return CURLM_INTERNAL_ERROR;
    }
    mstate(data, MSTATE_PERFORMING);
    Curl_attach_connection(data, conn, 1);
    ((data)->req.io_flags |= (1 << 0));
  }
  return mresult;
}

c_fn static CURLcode multi_do(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  do {
  } while (0);
  do {
  } while (0);
  if (conn->scheme->run->do_it)
    result = conn->scheme->run->do_it(data, done);
  return result;
}

c_fn static CURLcode multi_do_more(struct Curl_easy * data, domore * complete) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  *complete = DOMORE_INCOMPLETE;
  if (conn->scheme->run->do_more)
    result = conn->scheme->run->do_more(data, complete);
  return result;
}

c_fn static _Bool multi_handle_timeout(struct Curl_easy * data, const struct curltime * pnow, _Bool * stream_error, CURLcode * result, _Bool connect_timeout) {
  timediff_t timeout_ms;
  timeout_ms = connect_timeout ? Curl_timeleft_now_ms(data, pnow) : Curl_timeleft_total_now_ms(data, pnow);
  if (timeout_ms < 0) {
    timerid base_timer = Curl_is_connecting(data) ? TIMER_STARTSINGLE : TIMER_STARTOP;
    timediff_t elapsed_ms = Curl_pgrs_since_ms(data, ((void *)0), base_timer);
    if (data->mstate == MSTATE_CONNECTING) {
      Curl_failf(data, "%s timed out after %ld milliseconds", data->conn->bits.dns_resolved ? "Connection" : "Resolving", elapsed_ms);
      Curl_cfchain_report_failed(data, &data->conn->chain);
    } else {
      struct SingleRequest * k = &data->req;
      if (k->size != -1) {
        Curl_failf(data, "Operation timed out after %ld milliseconds with %ld out of %ld bytes received", elapsed_ms, k->bytecount, k->size);
      } else {
        Curl_failf(data, "Operation timed out after %ld milliseconds with %ld bytes received", elapsed_ms, k->bytecount);
      }
    }
    *result = CURLE_OPERATION_TIMEDOUT;
    if (data->conn) {
      if (data->mstate > MSTATE_DO) {
        Curl_conncontrol((data->conn), 2);
        *stream_error = 1;
      }
      (void)multi_done(data, *result, 1);
    }
    return 1;
  }
  return 0;
}

c_fn static CURLcode protocol_connecting(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  if (conn && conn->scheme->run->connecting) {
    *done = 0;
    result = conn->scheme->run->connecting(data, done);
  } else
    *done = 1;
  return result;
}

c_fn static CURLcode protocol_doing(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  if (conn && conn->scheme->run->doing) {
    *done = 0;
    result = conn->scheme->run->doing(data, done);
  } else
    *done = 1;
  return result;
}

c_fn static CURLcode protocol_connect(struct Curl_easy * data, _Bool * protocol_done) {
  struct connectdata * conn = data->conn;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  *protocol_done = 0;
  if (!conn->bits.protoconnstart) {
    if (conn->scheme->run->connect_it) {
      result = conn->scheme->run->connect_it(data, protocol_done);
      if (result)
        return result;
    }
    conn->bits.protoconnstart = 1;
  }
  if (!conn->scheme->run->connecting)
    *protocol_done = 1;
  return CURLE_OK;
}

c_fn static void multi_posttransfer(struct Curl_easy * data) {
  (void)data;
}

c_fn static CURLcode multi_follow(struct Curl_easy * data, const struct Curl_scheme * handler, const char * newurl, followtype type) {
  if (handler && handler->run->follow)
    return handler->run->follow(data, newurl, type);
  if (type == FOLLOW_RETRY)
    return CURLE_OK;
  return CURLE_TOO_MANY_REDIRECTS;
}

c_fn static CURLcode mspeed_check(struct Curl_easy * data) {
  if (Curl_rlimit_active(&data->progress.dl.rlimit) || Curl_rlimit_active(&data->progress.ul.rlimit)) {
    const struct curltime * pnow = Curl_pgrs_now(data);
    timediff_t recv_ms;
    timediff_t send_ms;
    send_ms = Curl_rlimit_wait_ms(&data->progress.ul.rlimit, pnow);
    recv_ms = Curl_rlimit_wait_ms(&data->progress.dl.rlimit, pnow);
    if (send_ms || recv_ms) {
      if (data->mstate != MSTATE_RATELIMITING) {
        mstate(data, MSTATE_RATELIMITING);
      }
      Curl_expire_set(data, EXPIRE_TOOFAST, ((send_ms) > (recv_ms) ? (send_ms) : (recv_ms)), pnow);
      Curl_multi_clear_dirty(data);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "[RLIMIT] waiting %ldms", ((send_ms) > (recv_ms) ? (send_ms) : (recv_ms)));
      } while (0);
      return CURLE_AGAIN;
    } else {
      send_ms = Curl_rlimit_next_step_ms(&data->progress.ul.rlimit, pnow);
      recv_ms = Curl_rlimit_next_step_ms(&data->progress.dl.rlimit, pnow);
      if (send_ms || recv_ms) {
        timediff_t next_ms = ((send_ms) < (recv_ms) ? (send_ms) : (recv_ms));
        if (!next_ms)
          next_ms = ((send_ms) > (recv_ms) ? (send_ms) : (recv_ms));
        Curl_expire_set(data, EXPIRE_TOOFAST, next_ms, pnow);
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "[RLIMIT] next token update in %ldms", next_ms);
        } while (0);
      }
    }
  }
  if (data->mstate != MSTATE_PERFORMING) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "[RLIMIT] wait over, continue");
    } while (0);
    mstate(data, MSTATE_PERFORMING);
  }
  return CURLE_OK;
}

c_fn static CURLMcode multistate_performing(struct Curl_easy * data, _Bool * stream_errorp, CURLcode * resultp) {
  char * newurl = ((void *)0);
  _Bool retry = 0;
  CURLMcode mresult = CURLM_OK;
  CURLcode result = *resultp = CURLE_OK;
  *stream_errorp = 0;
  if (mspeed_check(data) == CURLE_AGAIN)
    return CURLM_OK;
  result = Curl_sendrecv(data);
  if (data->req.done || (result == CURLE_RECV_ERROR)) {
    CURLcode ret = Curl_retry_request(data, &newurl);
    if (!ret)
      retry = !!newurl;
    else
      if (!result)
        result = ret;
    if (retry) {
      result = CURLE_OK;
      data->req.done = 1;
    }
  } else
    if (!data->set.never_retry && (result == CURLE_HTTP2_STREAM) && 0) {
      CURLcode ret = Curl_retry_request(data, &newurl);
      if (!ret) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Downgrades to HTTP/1.1");
        } while (0);
        Curl_conncontrol((data->conn), 2);
        data->state.http_neg.wanted = (1 << 0);
        data->state.http_neg.allowed = (1 << 0);
        data->state.errorbuf = 0;
        if (!newurl)
          newurl = Curl_cstrdup(Curl_bufref_ptr(&data->state.url));
        if (!newurl) {
          result = CURLE_OUT_OF_MEMORY;
        } else {
          retry = 1;
          result = CURLE_OK;
          data->req.done = 1;
        }
      } else
        result = ret;
    }
  if (result) {
    if (!(data->conn->scheme->flags & (1 << 1)) && result != CURLE_HTTP2_STREAM)
      Curl_conncontrol((data->conn), 2);
    multi_posttransfer(data);
    multi_done(data, result, 1);
  } else
    if (data->req.done && !((_Bool)(data)->req.writer.paused)) {
      const struct Curl_scheme * handler = data->conn->scheme;
      multi_posttransfer(data);
      if (data->req.newurl || retry) {
        followtype follow = FOLLOW_NONE;
        if (!retry) {
          Curl_cfree(newurl);
          newurl = data->req.newurl;
          data->req.newurl = ((void *)0);
          follow = FOLLOW_REDIR;
        } else
          follow = FOLLOW_RETRY;
        (void)multi_done(data, CURLE_OK, 0);
        result = multi_follow(data, handler, newurl, follow);
        if (!result) {
          mstate(data, MSTATE_SETUP);
          mresult = CURLM_CALL_MULTI_PERFORM;
        }
      } else {
        if (data->req.location) {
          Curl_cfree(newurl);
          newurl = data->req.location;
          data->req.location = ((void *)0);
          result = multi_follow(data, handler, newurl, FOLLOW_FAKE);
          if (result) {
            *stream_errorp = 1;
            result = multi_done(data, result, 1);
          }
        }
        if (!result) {
          mstate(data, MSTATE_DONE);
          mresult = CURLM_CALL_MULTI_PERFORM;
        }
      }
    } else {
      mspeed_check(data);
    }
  Curl_cfree(newurl);
  *resultp = result;
  return mresult;
}

c_fn static CURLMcode multistate_do(struct Curl_easy * data, _Bool * stream_errorp, CURLcode * resultp) {
  CURLMcode mresult = CURLM_OK;
  CURLcode result = CURLE_OK;
  if (data->set.fprereq) {
    struct Curl_mapi_guard guard;
    int prereq_rc;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fprereq);
    prereq_rc = data->set.fprereq(data->set.prereq_userp, data->info.primary.remote_ip, data->info.primary.local_ip, data->info.primary.remote_port, data->info.primary.local_port);
    Curl_cbapi_leave(&guard);
    if (prereq_rc != 0) {
      Curl_failf(data, "operation aborted by pre-request callback");
      result = CURLE_ABORTED_BY_CALLBACK;
      multi_posttransfer(data);
      multi_done(data, result, 0);
      *stream_errorp = 1;
      goto end;
    }
  }
  if (data->set.connect_only && !data->set.connect_only_ws) {
    mstate(data, MSTATE_DONE);
    mresult = CURLM_CALL_MULTI_PERFORM;
  } else {
    _Bool dophase_done = 0;
    result = multi_do(data, &dophase_done);
    if (!result) {
      if (!dophase_done) {
        if (data->state.wildcardmatch) {
          struct WildcardData * wc = data->wildcard;
          if (wc->state == CURLWC_DONE || wc->state == CURLWC_SKIP) {
            multi_done(data, CURLE_OK, 0);
            mstate(data, data->conn ? MSTATE_DONE : MSTATE_COMPLETED);
            mresult = CURLM_CALL_MULTI_PERFORM;
            goto end;
          }
        }
        mstate(data, MSTATE_DOING);
        mresult = CURLM_CALL_MULTI_PERFORM;
      } else
        if (data->conn->bits.do_more) {
          mstate(data, MSTATE_DOING_MORE);
          mresult = CURLM_CALL_MULTI_PERFORM;
        } else {
          mstate(data, MSTATE_DID);
          mresult = CURLM_CALL_MULTI_PERFORM;
        }
    } else
      if ((result == CURLE_SEND_ERROR) && data->conn->bits.reuse) {
        const struct Curl_scheme * handler = data->conn->scheme;
        char * newurl = ((void *)0);
        followtype follow = FOLLOW_NONE;
        CURLcode drc;
        drc = Curl_retry_request(data, &newurl);
        if (drc) {
          result = drc;
          *stream_errorp = 1;
        }
        multi_posttransfer(data);
        drc = multi_done(data, result, 0);
        if (newurl) {
          if (!drc || (drc == CURLE_SEND_ERROR)) {
            follow = FOLLOW_RETRY;
            drc = multi_follow(data, handler, newurl, follow);
            if (!drc) {
              mstate(data, MSTATE_SETUP);
              mresult = CURLM_CALL_MULTI_PERFORM;
              result = CURLE_OK;
            } else {
              result = drc;
            }
          } else {
            result = drc;
          }
        } else {
          *stream_errorp = 1;
        }
        Curl_cfree(newurl);
      } else {
        multi_posttransfer(data);
        if (data->conn)
          multi_done(data, result, 0);
        *stream_errorp = 1;
      }
  }
  end:
  *resultp = result;
  return mresult;
}

c_fn static CURLMcode multistate_ratelimiting(struct Curl_easy * data, CURLcode * resultp) {
  CURLcode result = CURLE_OK;
  CURLMcode mresult = CURLM_OK;
  do {
  } while (0);
  result = Curl_pgrsCheck(data);
  if (result) {
    if (!(data->conn->scheme->flags & (1 << 1)) && result != CURLE_HTTP2_STREAM)
      Curl_conncontrol((data->conn), 2);
    multi_posttransfer(data);
    multi_done(data, result, 1);
  } else {
    if (!mspeed_check(data))
      mresult = CURLM_CALL_MULTI_PERFORM;
    if (data->mstate == MSTATE_RATELIMITING) {
      result = Curl_conn_do_maintenance(data);
      if (result) {
        if (!(data->conn->scheme->flags & (1 << 1)) && result != CURLE_HTTP2_STREAM)
          Curl_conncontrol((data->conn), 2);
        multi_posttransfer(data);
        multi_done(data, result, 1);
      }
    }
  }
  *resultp = result;
  return mresult;
}

c_fn static CURLMcode multistate_connect(struct Curl_multi * multi, struct Curl_easy * data, CURLcode * resultp) {
  _Bool connected;
  CURLMcode mresult = CURLM_OK;
  CURLcode result = Curl_connect(data, &connected);
  if (result == CURLE_NO_CONNECTION_AVAILABLE) {
    mstate(data, MSTATE_PENDING);
    Curl_uint32_bset_remove(&multi->process, data->mid);
    Curl_uint32_bset_remove(&multi->dirty, data->mid);
    Curl_uint32_bset_add(&multi->pending, data->mid);
    *resultp = CURLE_OK;
    return mresult;
  } else
    multi_schedule_pending(data->multi);
  if (!result) {
    mresult = CURLM_CALL_MULTI_PERFORM;
    if (connected) {
      if (!data->conn->bits.reuse && Curl_conn_is_multiplex(data->conn)) {
        multi_schedule_pending(data->multi);
      }
      mstate(data, MSTATE_PROTOCONNECT);
    } else {
      mstate(data, MSTATE_CONNECTING);
    }
  }
  *resultp = result;
  return mresult;
}

c_fn static CURLcode is_finished(struct Curl_multi * multi, struct Curl_easy * data, const struct curltime * pnow, _Bool stream_error, CURLcode result) {
  if (data->mstate < MSTATE_COMPLETED) {
    if (result) {
      multi_schedule_pending(multi);
      if (data->conn) {
        if (stream_error) {
          _Bool dead_connection = result == CURLE_OPERATION_TIMEDOUT;
          struct connectdata * conn = data->conn;
          Curl_detach_connection(data);
          Curl_conn_close(data, conn, dead_connection);
        }
      } else
        if (data->mstate == MSTATE_CONNECT) {
          multi_posttransfer(data);
          Curl_pgrsUpdate_nometer(data);
        }
      mstate(data, MSTATE_COMPLETED);
      return result;
    } else
      if (data->conn && Curl_conn_is_connected(data->conn)) {
        result = Curl_pgrsUpdateX(data, pnow);
        if (result) {
          Curl_conncontrol((data->conn), 2);
          if (data->mstate < MSTATE_DONE)
            mstate(data, MSTATE_DONE);
          return result;
        }
      }
  }
  return result;
}

c_fn static void handle_completed(struct Curl_multi * multi, struct Curl_easy * data, CURLcode result) {
  _Bool msg_to_app = data->master_mid == (4294967295U);
  if (!msg_to_app) {
    if (data->sub_xfer_done) {
      struct Curl_easy * master = Curl_multi_get_easy(multi, data->master_mid);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "sub xfer done for master %u", data->master_mid);
      } while (0);
      if (master)
        data->sub_xfer_done(data, master, result);
      else
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "master easy %u already gone.", data->master_mid);
        } while (0);
    }
  } else {
    struct CURLMsg * msg = &data->msg;
    msg->msg = CURLMSG_DONE;
    msg->easy_handle = data;
    msg->data.result = result;
    do {
    } while (0);
  }
  mstate(data, MSTATE_MSGSENT);
  Curl_uint32_bset_remove(&multi->process, data->mid);
  Curl_uint32_bset_remove(&multi->dirty, data->mid);
  Curl_uint32_bset_remove(&multi->pending, data->mid);
  if (msg_to_app)
    multi_addmsg(multi, data);
  if (data->state.really_alive) {
    data->state.really_alive = 0;
    .-multi->xfers_really_alive;
    if (!multi->xfers_really_alive)
      (void)multi_assess_wakeup(multi);
  }
  .-multi->xfers_alive;
  if (!multi->xfers_alive)
    multi_assess_wakeup(multi);
}

c_fn static CURLMcode multistate_init(struct Curl_easy * data, CURLcode * result) {
  if (!data->state.really_alive) {
    data->state.really_alive = 1;
    ++data->multi->xfers_really_alive;
    if (data->multi->xfers_really_alive == 1) {
      CURLMcode mresult = multi_assess_wakeup(data->multi);
      if (mresult) {
        Curl_failf(data, "error enabling wakeup listening: %d", mresult);
        return mresult;
      }
    }
  }
  *result = Curl_pretransfer(data);
  if (*result)
    return CURLM_OK;
  mstate(data, MSTATE_SETUP);
  Curl_pgrsTime(data, TIMER_STARTOP);
  return CURLM_CALL_MULTI_PERFORM;
}

c_fn static CURLMcode multistate_setup(struct Curl_easy * data) {
  const struct curltime * pnow = Curl_pgrs_now(data);
  timediff_t ctimeout_ms = (data->set.connecttimeout > 0) ? data->set.connecttimeout : 300000;
  Curl_pgrsTimeWas(data, TIMER_STARTSINGLE, *pnow);
  if (data->set.timeout)
    Curl_expire_set(data, EXPIRE_TIMEOUT, data->set.timeout, pnow);
  Curl_expire_set(data, EXPIRE_CONNECTTIMEOUT, ctimeout_ms, pnow);
  mstate(data, MSTATE_CONNECT);
  return CURLM_CALL_MULTI_PERFORM;
}

c_fn static CURLMcode multistate_connecting(struct Curl_easy * data, _Bool * stream_error, CURLcode * result) {
  _Bool connected;
  if (!data->conn) {
    do {
    } while (0);
    *result = CURLE_FAILED_INIT;
    return CURLM_OK;
  }
  if (!Curl_xfer_recv_is_paused(data)) {
    *result = Curl_conn_connect(data, 0, &connected);
    if (connected && !*result) {
      if (!data->conn->bits.reuse && Curl_conn_is_multiplex(data->conn)) {
        multi_schedule_pending(data->multi);
      }
      mstate(data, MSTATE_PROTOCONNECT);
      return CURLM_CALL_MULTI_PERFORM;
    } else
      if (*result) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "connect failed -> %d", (int)*result);
        } while (0);
        multi_posttransfer(data);
        multi_done(data, *result, 1);
        *stream_error = 1;
        return CURLM_OK;
      }
  }
  return CURLM_OK;
}

c_fn static CURLMcode multistate_protoconnect(struct Curl_easy * data, _Bool * stream_error, CURLcode * result) {
  _Bool protocol_connected = 0;
  if (!*result && data->conn->bits.reuse) {
    mstate(data, MSTATE_DO);
    return CURLM_CALL_MULTI_PERFORM;
  }
  if (!*result)
    *result = protocol_connect(data, &protocol_connected);
  if (!*result && !protocol_connected) {
    mstate(data, MSTATE_PROTOCONNECTING);
    return CURLM_CALL_MULTI_PERFORM;
  } else
    if (!*result) {
      mstate(data, MSTATE_DO);
      return CURLM_CALL_MULTI_PERFORM;
    }
  multi_posttransfer(data);
  multi_done(data, *result, 1);
  *stream_error = 1;
  return CURLM_OK;
}

c_fn static CURLMcode multistate_protoconnecting(struct Curl_easy * data, _Bool * stream_error, CURLcode * result) {
  _Bool protocol_connected = 0;
  *result = protocol_connecting(data, &protocol_connected);
  if (!*result && protocol_connected) {
    mstate(data, MSTATE_DO);
    return CURLM_CALL_MULTI_PERFORM;
  } else
    if (*result) {
      multi_posttransfer(data);
      multi_done(data, *result, 1);
      *stream_error = 1;
    }
  return CURLM_OK;
}

c_fn static CURLMcode multistate_doing(struct Curl_easy * data, _Bool * stream_error, CURLcode * result) {
  _Bool dophase_done = 0;
  do {
  } while (0);
  *result = protocol_doing(data, &dophase_done);
  if (!*result) {
    if (dophase_done) {
      mstate(data, data->conn->bits.do_more ? MSTATE_DOING_MORE : MSTATE_DID);
      return CURLM_CALL_MULTI_PERFORM;
    }
  } else {
    multi_posttransfer(data);
    multi_done(data, *result, 0);
    *stream_error = 1;
  }
  return CURLM_OK;
}

c_fn static CURLMcode multistate_doing_more(struct Curl_easy * data, _Bool * stream_error, CURLcode * result) {
  domore control;
  do {
  } while (0);
  *result = multi_do_more(data, &control);
  if (!*result) {
    if (control != DOMORE_INCOMPLETE) {
      mstate(data, control == DOMORE_DONE ? MSTATE_DID : MSTATE_DOING);
      return CURLM_CALL_MULTI_PERFORM;
    }
  } else {
    multi_posttransfer(data);
    multi_done(data, *result, 0);
    *stream_error = 1;
  }
  return CURLM_OK;
}

c_fn static CURLMcode multistate_did(struct Curl_multi * multi, struct Curl_easy * data) {
  do {
  } while (0);
  if (data->conn->bits.multiplex)
    multi_schedule_pending(multi);
  if (data->conn->bits.want_recv || data->conn->bits.want_send) {
    mstate(data, MSTATE_PERFORMING);
    return ((multi->xfers_alive > 1) && (data->conn->scheme->protocol & ((1L << 0) | (1L << 1) | (1L << 30) | ((curl_prot_t)1 << 31)))) ? CURLM_OK : CURLM_CALL_MULTI_PERFORM;
  } else {
    if (data->state.wildcardmatch && ((data->conn->scheme->flags & (1 << 12)) == 0)) {
      data->wildcard->state = CURLWC_DONE;
    }
    mstate(data, MSTATE_DONE);
    return CURLM_CALL_MULTI_PERFORM;
  }
}

c_fn static CURLMcode multistate_done(struct Curl_easy * data, CURLcode * presult) {
  if (data->conn) {
    CURLcode result;
    result = multi_done(data, *presult, 0);
    if (!(*presult))
      *presult = result;
  }
  if (data->state.wildcardmatch) {
    if (data->wildcard->state != CURLWC_DONE) {
      mstate(data, MSTATE_INIT);
      return CURLM_CALL_MULTI_PERFORM;
    }
  }
  mstate(data, MSTATE_COMPLETED);
  return CURLM_CALL_MULTI_PERFORM;
}

c_fn static CURLMcode multi_runsingle(struct Curl_multi * multi, struct Curl_easy * data, struct Curl_sigpipe_ctx * sigpipe_ctx) {
  CURLMcode mresult = CURLM_OK;
  CURLcode result = CURLE_OK;
  const struct curltime * pnow = ((void *)0);
  if (multi->dead) {
    result = CURLE_ABORTED_BY_CALLBACK;
    multi_posttransfer(data);
    multi_done(data, result, 0);
    mstate(data, MSTATE_COMPLETED);
  }
  do {
  } while (0);
  Curl_uint32_bset_remove(&multi->dirty, data->mid);
  if (data == multi->admin) {
    (void)Curl_wakeup_consume(multi->wakeup_internal, 1);
    Curl_async_thrdd_multi_process(multi);
    Curl_cshutdn_perform(&multi->cshutdn, multi->admin, sigpipe_ctx);
    goto out;
  }
  sigpipe_apply(data, sigpipe_ctx);
  do {
    _Bool stream_error = 0;
    mresult = CURLM_OK;
    pnow = ((void *)0);
    if (multi_ischanged(multi, 1)) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "multi changed, check CONNECT_PEND queue");
      } while (0);
      multi_schedule_pending(multi);
    }
    if (data->mstate > MSTATE_CONNECT && data->mstate < MSTATE_COMPLETED) {
      do {
      } while (0);
      if (!data->conn) {
        mresult = CURLM_INTERNAL_ERROR;
        goto out;
      }
    }
    if ((data->mstate >= MSTATE_CONNECT) && (data->mstate < MSTATE_COMPLETED)) {
      pnow = Curl_pgrs_now(data);
      if (multi_handle_timeout(data, pnow, &stream_error, &result, data->mstate == MSTATE_CONNECT))
        goto statemachine_end;
      pnow = ((void *)0);
    }
    switch (data->mstate) {
    case MSTATE_INIT:
      mresult = multistate_init(data, &result);
    break;
    case MSTATE_SETUP:
      mresult = multistate_setup(data);
    break;
    case MSTATE_CONNECT:
      mresult = multistate_connect(multi, data, &result);
    break;
    case MSTATE_CONNECTING:
      mresult = multistate_connecting(data, &stream_error, &result);
    break;
    case MSTATE_PROTOCONNECT:
      mresult = multistate_protoconnect(data, &stream_error, &result);
    break;
    case MSTATE_PROTOCONNECTING:
      mresult = multistate_protoconnecting(data, &stream_error, &result);
    break;
    case MSTATE_DO:
      mresult = multistate_do(data, &stream_error, &result);
    break;
    case MSTATE_DOING:
      mresult = multistate_doing(data, &stream_error, &result);
    break;
    case MSTATE_DOING_MORE:
      mresult = multistate_doing_more(data, &stream_error, &result);
    break;
    case MSTATE_DID:
      mresult = multistate_did(multi, data);
    break;
    case MSTATE_RATELIMITING:
      mresult = multistate_ratelimiting(data, &result);
    break;
    case MSTATE_PERFORMING:
      mresult = multistate_performing(data, &stream_error, &result);
    break;
    case MSTATE_DONE:
      mresult = multistate_done(data, &result);
    break;
    case MSTATE_COMPLETED:
      break;
    case MSTATE_PENDING:
    case MSTATE_MSGSENT:
      break;
    default:
      mresult = CURLM_INTERNAL_ERROR;
    goto out;
    }
    if (data->mstate >= MSTATE_CONNECT && data->mstate < MSTATE_COMPLETED && (Curl_is_connecting(data) || (data->conn && data->conn->connect_start_ms >= 0)) && mresult != CURLM_CALL_MULTI_PERFORM && !multi_ischanged(multi, 0)) {
      pnow = Curl_pgrs_now(data);
      multi_handle_timeout(data, pnow, &stream_error, &result, 1);
    }
    statemachine_end:
    if (!pnow)
      pnow = Curl_pgrs_now(data);
    result = is_finished(multi, data, pnow, stream_error, result);
    if (result)
      mresult = CURLM_CALL_MULTI_PERFORM;
    if (MSTATE_COMPLETED == data->mstate) {
      handle_completed(multi, data, result);
      mresult = CURLM_OK;
      goto out;
    }
  } while ((mresult == CURLM_CALL_MULTI_PERFORM) || multi_ischanged(multi, 0));
  out:
  data->done = (uint8_t)result;
  return mresult;
}

c_fn static CURLMcode multi_perform(struct Curl_multi * multi, int * running_handles) {
  CURLMcode returncode = CURLM_OK;
  struct curltime start;
  uint32_t mid;
  struct Curl_sigpipe_ctx sigpipe_ctx;
  curlx_pnow(&start);
  sigpipe_init(&sigpipe_ctx);
  if (Curl_uint32_bset_first(&multi->process, &mid)) {
    do {
      if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(multi->admin, "multi_perform(running=%u)", multi_xfers_running(multi));
    } while (0);
    do {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      CURLMcode mresult;
      if (!data) {
        do {
        } while (0);
        Curl_uint32_bset_remove(&multi->process, mid);
        Curl_uint32_bset_remove(&multi->dirty, mid);
        continue;
      }
      mresult = multi_runsingle(multi, data, &sigpipe_ctx);
      if (mresult)
        returncode = mresult;
    } while (Curl_uint32_bset_next(&multi->process, mid, &mid));
  }
  sigpipe_restore(&sigpipe_ctx);
  if (multi_ischanged(multi, 1))
    multi_schedule_pending(multi);
  if (!returncode && ((multi)->ntfy.flags & ((uint32_t)1 << 31)))
    returncode = Curl_mntfy_dispatch_all(multi);
  while (Curl_timeouts_remove_expired(&multi->timeouts, &start, &mid)) {
    struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
    if (!data) {
      do {
      } while (0);
      continue;
    }
    (void)add_next_timeout(&start, multi, data);
    if (data->mstate == MSTATE_PENDING) {
      _Bool stream_unused;
      CURLcode result_unused;
      if (multi_handle_timeout(data, Curl_pgrs_now(data), &stream_unused, &result_unused, 1)) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "PENDING handle timeout");
        } while (0);
        move_pending_to_connect(multi, data);
      }
    }
  }
  if (running_handles) {
    uint32_t running = multi_xfers_running(multi);
    *running_handles = (running < 2147483647) ? (int)running : 2147483647;
  }
  if (CURLM_OK >= returncode)
    returncode = Curl_update_timer(multi);
  return returncode;
}

c_fn CURLMcode curl_multi_perform(CURLM * m, int * running_handles) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_perform, &mresult) && (m)) {
    mresult = multi_perform(m, running_handles);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_cleanup(CURLM * m) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_cleanup, &mresult) && (m)) {
    struct Curl_multi * multi = m;
    void * entry;
    uint32_t mid;
    if (Curl_uint32_tbl_first(&multi->xfers, &mid, &entry)) {
      do {
        struct Curl_easy * data = entry;
        if (!((data) && ((data)->magic == 3235830701U))) {
          mresult = CURLM_BAD_HANDLE;
          goto out;
        }
        if (data == multi->admin)
          continue;
        if (!data->state.done && data->conn)
          (void)multi_done(data, CURLE_OK, 1);
        Curl_expire_clear_all(data);
        data->multi = ((void *)0);
        Curl_uint32_tbl_remove(&multi->xfers, mid);
        data->mid = (4294967295U);
        if (data->state.internal)
          Curl_close(&data);
      } while (Curl_uint32_tbl_next(&multi->xfers, mid, &mid, &entry));
    }
    Curl_async_thrdd_multi_destroy(multi, !multi->quick_exit);
    Curl_cpool_destroy(&multi->cpool, multi->admin);
    Curl_cshutdn_destroy(&multi->cshutdn, multi->admin);
    if (multi->admin) {
      do {
        if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(multi->admin, "multi_cleanup, closing admin handle, done");
      } while (0);
      Curl_expire_clear_all(multi->admin);
      multi->admin->multi = ((void *)0);
      Curl_uint32_tbl_remove(&multi->xfers, multi->admin->mid);
      Curl_close(&multi->admin);
    }
    multi->magic = 0;
    Curl_multi_ev_cleanup(multi);
    Curl_hash_destroy(&multi->proto_hash);
    Curl_dnscache_destroy(&multi->dnscache);
    ;
    Curl_ssl_scache_destroy(multi->ssl_scache);
    Curl_wakeup_destroy(multi->wakeup_pair);
    Curl_wakeup_destroy(multi->wakeup_internal);
    multi_xfer_bufs_free(multi);
    Curl_mntfy_cleanup(multi);
    Curl_uint32_bset_destroy(&multi->process);
    Curl_uint32_bset_destroy(&multi->dirty);
    Curl_uint32_bset_destroy(&multi->pending);
    Curl_uint32_bset_destroy(&multi->msgsent);
    Curl_uint32_tbl_destroy(&multi->xfers);
    curlx_memzero(multi, (sizeof((*multi))));
    Curl_cfree(multi);
    mresult = CURLM_OK;
  }
  out:
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMsg * curl_multi_info_read(CURLM * m, int * msgs_in_queue) {
  struct Curl_mapi_guard guard;
  CURLMsg * msg_result = ((void *)0);
  *msgs_in_queue = 0;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_info_read, ((void *)0)) && (m)) {
    struct Curl_multi * multi = m;
    uint32_t mid;
    if (Curl_uint32_bset_first(&multi->msgsent, &mid)) {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      do {
      } while (0);
      Curl_uint32_bset_remove(&multi->msgsent, mid);
      *msgs_in_queue = curlx_uztosi(Curl_uint32_bset_count(&multi->msgsent));
      if (data)
        msg_result = &data->msg;
    }
  }
  Curl_mapi_leave(&guard);
  return msg_result;
}

c_fn void Curl_multi_will_close(struct Curl_easy * data, curl_socket_t s) {
  if (data) {
    struct Curl_multi * multi = data->multi;
    if (multi) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "Curl_multi_will_close fd=%d", s);
      } while (0);
      Curl_multi_ev_socket_done(multi, data, s);
    }
  }
}

c_fn static void multi_timeouts_init(struct Curl_easy * data) {
  data->state.timeouts.first = EXPIRE_LAST;
  data->state.timeouts.splaynode.registered = 0;
}

c_fn static CURLMcode add_next_timeout(const struct curltime * pnow, struct Curl_multi * multi, struct Curl_easy * data) {
  struct expire_timers * timeouts = &data->state.timeouts;
  timediff_t now_us = Curl_timeouts_offset_us(&multi->timeouts, pnow);
  while (timeouts->first < EXPIRE_LAST) {
    if (timeouts->offset_us[timeouts->first] <= now_us)
      timeouts->first = timeouts->next[timeouts->first];
    else
      break;
  }
  if (timeouts->first < EXPIRE_LAST) {
    Curl_timeouts_add(&multi->timeouts, data, timeouts->offset_us[timeouts->first]);
  }
  return CURLM_OK;
}

c_fn static void multi_mark_expired_as_dirty(struct Curl_multi * multi, const struct curltime * ts) {
  struct Curl_easy * data = ((void *)0);
  uint32_t mid;
  while (Curl_timeouts_remove_expired(&multi->timeouts, ts, &mid)) {
    data = Curl_multi_get_easy(multi, mid);
    if (!data) {
      do {
      } while (0);
      continue;
    }
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1)) {
      if (data->state.timeouts.first < EXPIRE_LAST) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1))
            Curl_trc_timer(data, data->state.timeouts.first, "has expired");
        } while (0);
      }
    }
    (void)add_next_timeout(ts, multi, data);
    Curl_multi_mark_dirty(data);
  }
}

c_fn static CURLMcode multi_run_dirty(struct Curl_multi * multi, struct Curl_sigpipe_ctx * sigpipe_ctx, uint32_t * pnum) {
  CURLMcode mresult = CURLM_OK;
  uint32_t mid;
  *pnum = 0;
  if (Curl_uint32_bset_first(&multi->dirty, &mid)) {
    do {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      if (data) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "multi_run_dirty");
        } while (0);
        if (!Curl_uint32_bset_contains(&multi->process, mid)) {
          if (Curl_uint32_bset_contains(&multi->pending, mid)) {
            move_pending_to_connect(multi, data);
          } else {
            Curl_uint32_bset_remove(&multi->dirty, mid);
            continue;
          }
        }
        (*pnum)++;
        mresult = multi_runsingle(multi, data, sigpipe_ctx);
        if (CURLM_OK >= mresult) {
          mresult = Curl_multi_ev_assess_xfer(multi, data);
          if (mresult)
            goto out;
        }
      } else {
        do {
          if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(multi->admin, "multi_run_dirty, %u no longer found", mid);
        } while (0);
        Curl_uint32_bset_remove(&multi->dirty, mid);
      }
    } while (Curl_uint32_bset_next(&multi->dirty, mid, &mid));
  }
  out:
  return mresult;
}

c_fn static CURLMcode multi_socket(struct Curl_multi * multi, _Bool checkall, curl_socket_t s, int ev_bitmask, int * running_handles) {
  CURLMcode mresult = CURLM_OK;
  struct Curl_sigpipe_ctx pipe_ctx;
  struct curltime now;
  uint32_t run_xfers;
  (void)ev_bitmask;
  sigpipe_init(&pipe_ctx);
  if (checkall) {
    mresult = multi_perform(multi, running_handles);
    if (mresult != CURLM_BAD_HANDLE) {
      CURLMcode mresult2 = Curl_multi_ev_assess_xfer_bset(multi, &multi->process);
      if (!mresult)
        mresult = mresult2;
    }
    goto out;
  }
  if (s != (-1)) {
    Curl_multi_ev_dirty_xfers(multi, s);
  } else {
    multi->last_expire_offset_us = 0;
    mresult = multi_assess_wakeup(multi);
    if (mresult)
      goto out;
  }
  curlx_pnow(&now);
  multi_mark_expired_as_dirty(multi, &now);
  mresult = multi_run_dirty(multi, &pipe_ctx, &run_xfers);
  if (mresult)
    goto out;
  if (run_xfers) {
    curlx_pnow(&now);
    multi_mark_expired_as_dirty(multi, &now);
    mresult = multi_run_dirty(multi, &pipe_ctx, &run_xfers);
  }
  out:
  sigpipe_restore(&pipe_ctx);
  if (multi_ischanged(multi, 1))
    multi_schedule_pending(multi);
  if (!mresult && ((multi)->ntfy.flags & ((uint32_t)1 << 31)))
    mresult = Curl_mntfy_dispatch_all(multi);
  if (running_handles) {
    uint32_t running = multi_xfers_running(multi);
    *running_handles = (running < 2147483647) ? (int)running : 2147483647;
  }
  if (CURLM_OK >= mresult)
    mresult = Curl_update_timer(multi);
  return mresult;
}

c_fn CURLMcode curl_multi_setopt(CURLM * m, CURLMoption option, ...) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult = CURLM_OK;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_setopt, &mresult) && (m)) {
    struct Curl_multi * multi = m;
    va_list param;
    unsigned long uarg;
    size_t szarg;
    __builtin_va_start(param, option);
    switch (option) {
    case CURLMOPT_SOCKETFUNCTION:
      multi->socket_cb = va_arg(param, curl_socket_callback);
    break;
    case CURLMOPT_SOCKETDATA:
      multi->socket_userp = va_arg(param, void *);
    break;
    case CURLMOPT_PUSHFUNCTION:
      multi->push_cb = va_arg(param, curl_push_callback);
    break;
    case CURLMOPT_PUSHDATA:
      multi->push_userp = va_arg(param, void *);
    break;
    case CURLMOPT_PIPELINING:
      multi->multiplexing = va_arg(param, long) & 2L ? 1 : 0;
    break;
    case CURLMOPT_TIMERFUNCTION:
      multi->timer_cb = va_arg(param, curl_multi_timer_callback);
    break;
    case CURLMOPT_TIMERDATA:
      multi->timer_userp = va_arg(param, void *);
    break;
    case CURLMOPT_MAXCONNECTS:
      uarg = va_arg(param, unsigned long);
    if (uarg <= (4294967295U))
      multi->maxconnects = (uint32_t)uarg;
    break;
    case CURLMOPT_MAX_HOST_CONNECTIONS:
      if (!curlx_sltouz(va_arg(param, long), &szarg))
        mresult = CURLM_BAD_FUNCTION_ARGUMENT;
    multi->max_host_connections = (szarg < (4294967295U)) ? (uint32_t)szarg : (4294967295U);
    break;
    case CURLMOPT_MAX_TOTAL_CONNECTIONS:
      if (!curlx_sltouz(va_arg(param, long), &szarg))
        mresult = CURLM_BAD_FUNCTION_ARGUMENT;
    multi->max_total_connections = (szarg < (4294967295U)) ? (uint32_t)szarg : (4294967295U);
    break;
    case CURLMOPT_MAX_PIPELINE_LENGTH:
      break;
    case CURLMOPT_CONTENT_LENGTH_PENALTY_SIZE:
      break;
    case CURLMOPT_CHUNK_LENGTH_PENALTY_SIZE:
      break;
    case CURLMOPT_PIPELINING_SITE_BL:
      break;
    case CURLMOPT_PIPELINING_SERVER_BL:
      break;
    case CURLMOPT_MAX_CONCURRENT_STREAMS:
      {
        if (!curlx_sltouz(va_arg(param, long), &szarg) || !szarg || (szarg > (size_t)2147483647))
          multi->max_concurrent_streams = 100;
        else
          multi->max_concurrent_streams = (szarg < (4294967295U)) ? (uint32_t)szarg : (4294967295U);
        break;
      }
    case CURLMOPT_NETWORK_CHANGED:
      {
        long val = va_arg(param, long);
        if (val & (1L << 0))
          val = (1L << 2) | (1L << 1);
        if (val & (1L << 2)) {
          Curl_dnscache_clear(multi->admin);
        }
        if (val & (1L << 1)) {
          Curl_cpool_nw_changed(&multi->cpool, multi->admin);
        }
        break;
      }
    case CURLMOPT_NOTIFYFUNCTION:
      multi->ntfy.ntfy_cb = va_arg(param, curl_notify_callback);
    break;
    case CURLMOPT_NOTIFYDATA:
      multi->ntfy.ntfy_cb_data = va_arg(param, void *);
    break;
    case CURLMOPT_RESOLVE_THREADS_MAX:
      uarg = va_arg(param, long);
    if ((uarg <= 0) || (uarg > (4294967295U)))
      mresult = CURLM_BAD_FUNCTION_ARGUMENT;
    else {
      CURLcode result = Curl_async_thrdd_multi_set_props(multi, 0, (uint32_t)uarg, 2000);
      switch (result) {
      case CURLE_OK:
        mresult = CURLM_OK;
      break;
      case CURLE_BAD_FUNCTION_ARGUMENT:
        mresult = CURLM_BAD_FUNCTION_ARGUMENT;
      break;
      case CURLE_OUT_OF_MEMORY:
        mresult = CURLM_OUT_OF_MEMORY;
      break;
      default:
        mresult = CURLM_INTERNAL_ERROR;
      break;
      }
    }
    break;
    case CURLMOPT_QUICK_EXIT:
      multi->quick_exit = va_arg(param, long) ? 1 : 0;
    break;
    default:
      mresult = CURLM_UNKNOWN_OPTION;
    break;
    }
    __builtin_va_end(param);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_socket(CURLM * m, curl_socket_t s, int * running_handles) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_socket, &mresult) && (m)) {
    mresult = multi_socket(m, 0, s, 0, running_handles);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_socket_action(CURLM * m, curl_socket_t s, int ev_bitmask, int * running_handles) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_socket_action, &mresult) && (m)) {
    mresult = multi_socket(m, 0, s, ev_bitmask, running_handles);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_socket_all(CURLM * m, int * running_handles) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_socket_all, &mresult) && (m)) {
    mresult = multi_socket(m, 1, (-1), 0, running_handles);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn static _Bool multi_has_dirties(struct Curl_multi * multi) {
  uint32_t mid;
  if (Curl_uint32_bset_first(&multi->dirty, &mid)) {
    do {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      if (data) {
        if (Curl_uint32_bset_contains(&multi->process, mid))
          return 1;
        Curl_uint32_bset_remove(&multi->dirty, mid);
      } else {
        do {
          if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(multi->admin, "dirty transfer %u no longer found", mid);
        } while (0);
        Curl_uint32_bset_remove(&multi->dirty, mid);
      }
    } while (Curl_uint32_bset_next(&multi->dirty, mid, &mid));
  }
  return 0;
}

c_fn static void multi_timeout(struct Curl_multi * multi, timediff_t * pexire_offset_us, int * timeout_ms) {
  if (multi->dead) {
    if (pexire_offset_us)
      *pexire_offset_us = 0;
    *timeout_ms = 0;
    return;
  }
  if (multi_has_dirties(multi)) {
    if (pexire_offset_us) {
      struct curltime now;
      curlx_pnow(&now);
      *pexire_offset_us = Curl_timeouts_offset_us(&multi->timeouts, &now);
    }
    *timeout_ms = 0;
    return;
  } else {
    struct curltime now;
    uint32_t mid;
    curlx_pnow(&now);
    *timeout_ms = Curl_timeouts_next_ms(&multi->timeouts, &now, pexire_offset_us, &mid);
    if (mid != (4294967295U)) {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      if (data && (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1) && (data->state.timeouts.first < EXPIRE_LAST)) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1))
            Curl_trc_timer(data, data->state.timeouts.first, "gives multi timeout in %dms", *timeout_ms);
        } while (0);
      }
    }
  }
}

c_fn CURLMcode curl_multi_timeout(CURLM * m, long * timeout_ms) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_timeout, &mresult) && (m)) {
    int itimeout_ms;
    multi_timeout(m, ((void *)0), &itimeout_ms);
    *timeout_ms = (long)itimeout_ms;
    mresult = CURLM_OK;
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode Curl_update_timer(struct Curl_multi * multi) {
  timediff_t timeouts_offset_us = 0;
  int timeout_ms;
  int rc;
  _Bool set_value = 0;
  if (!multi->timer_cb || multi->dead)
    return CURLM_OK;
  multi_timeout(multi, &timeouts_offset_us, &timeout_ms);
  if (timeout_ms < 0 && !multi->last_timeout_set) {
  } else
    if (timeout_ms < 0) {
      do {
        if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(multi->admin, "[TIMER] clear");
      } while (0);
      timeout_ms = -1;
      set_value = 1;
    } else
      if (!multi->last_timeout_set) {
        do {
          if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(multi->admin, "[TIMER] set %dms, none before", timeout_ms);
        } while (0);
        set_value = 1;
      } else
        if (multi->last_expire_offset_us != timeouts_offset_us) {
          do {
            if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
              Curl_trc_multi(multi->admin, "[TIMER] set %dms, replace previous", timeout_ms);
          } while (0);
          set_value = 1;
        } else {
        }
  if (set_value) {
    struct Curl_mapi_guard guard;
    multi->last_expire_offset_us = timeouts_offset_us;
    multi->last_timeout_set = timeout_ms >= 0;
    Curl_cbapi_enter(&guard, ((void *)0), multi, CURL_CBAPI_FN_multi_timer_cb);
    rc = multi->timer_cb(multi, timeout_ms, multi->timer_userp);
    Curl_cbapi_leave(&guard);
    if (rc == -1) {
      multi->dead = 1;
      return CURLM_ABORTED_BY_CALLBACK;
    }
  }
  return CURLM_OK;
}

c_fn static void multi_clear_timeout(struct Curl_easy * data, expire_id eid) {
  struct expire_timers * timeouts = &data->state.timeouts;
  uint8_t orig_first = timeouts->first;
  uint8_t * anchor = &timeouts->first;
  uint8_t id = (uint8_t)eid;
  if ((unsigned int)eid >= EXPIRE_LAST) {
    do {
    } while (0);
    return;
  }
  while (*anchor < EXPIRE_LAST) {
    if (*anchor == id) {
      *anchor = timeouts->next[id];
      break;
    }
    anchor = &timeouts->next[*anchor];
  }
  do {
  } while (0);
  if (Curl_timeouts_has(data)) {
    struct Curl_multi * multi = data->multi;
    if (!multi) {
      do {
      } while (0);
      return;
    }
    if ((timeouts->first >= EXPIRE_LAST) || (timeouts->first != orig_first)) {
      Curl_timeouts_remove(&multi->timeouts, data);
    }
    if ((timeouts->first < EXPIRE_LAST) && !Curl_timeouts_has(data)) {
      Curl_timeouts_add(&multi->timeouts, data, timeouts->offset_us[timeouts->first]);
    }
  }
}

c_fn static CURLMcode multi_set_timeout(struct Curl_easy * data, const struct curltime * stamp, expire_id eid) {
  struct expire_timers * timeouts = &data->state.timeouts;
  uint8_t * anchor = &timeouts->first;
  uint8_t id = (uint8_t)eid;
  if ((unsigned int)eid >= EXPIRE_LAST) {
    do {
    } while (0);
    return CURLM_BAD_FUNCTION_ARGUMENT;
  }
  multi_clear_timeout(data, eid);
  timeouts->offset_us[id] = Curl_timeouts_offset_us(&data->multi->timeouts, stamp);
  while (*anchor < EXPIRE_LAST) {
    if (timeouts->offset_us[*anchor] > timeouts->offset_us[id])
      break;
    anchor = &timeouts->next[*anchor];
  }
  timeouts->next[eid] = *anchor;
  *anchor = id;
  do {
  } while (0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1))
      Curl_trc_timer(data, eid, "set for %ldus", curlx_ptimediff_us(stamp, Curl_pgrs_now(data)));
  } while (0);
  return CURLM_OK;
}

c_fn void Curl_expire_set(struct Curl_easy * data, expire_id eid, timediff_t ms, const struct curltime * pnow) {
  struct Curl_multi * multi = data->multi;
  struct expire_timers * timeouts = &data->state.timeouts;
  uint8_t prev_id = timeouts->first;
  struct curltime set;
  if (!multi)
    return;
  do {
  } while (0);
  if (ms > 2147483647)
    ms = 2147483647;
  set = *pnow;
  set.tv_sec += (time_t)(ms / 1000);
  set.tv_usec += (int)(ms % 1000) * 1000;
  if (set.tv_usec >= 1000000) {
    set.tv_sec++;
    set.tv_usec -= 1000000;
  }
  multi_set_timeout(data, &set, eid);
  do {
  } while (0);
  if (Curl_timeouts_has(data)) {
    if ((prev_id != eid) && (prev_id == timeouts->first))
      return;
    Curl_timeouts_remove(&multi->timeouts, data);
  }
  Curl_timeouts_add(&multi->timeouts, data, timeouts->offset_us[timeouts->first]);
}

c_fn void Curl_expire_latest(struct Curl_easy * data, expire_id eid, timediff_t ms, const struct curltime * pnow) {
  struct expire_timers * timeouts = &data->state.timeouts;
  uint8_t id;
  uint8_t nid = (uint8_t)eid;
  if (!data->multi)
    return;
  for (id = timeouts->first; id < EXPIRE_LAST; id = timeouts->next[id]) {
    if (id == nid) {
      struct curltime newset = *pnow;
      timediff_t now_us = Curl_timeouts_offset_us(&data->multi->timeouts, &newset);
      if (now_us >= timeouts->offset_us[nid])
        break;
      if (((timeouts->offset_us[nid] - now_us) / 1000) < ms)
        return;
      break;
    }
  }
  Curl_expire_set(data, eid, ms, pnow);
}

c_fn void Curl_expire(struct Curl_easy * data, timediff_t milli, expire_id eid) {
  Curl_expire_set(data, eid, milli, Curl_pgrs_now(data));
}

c_fn void Curl_expire_clear(struct Curl_easy * data, expire_id eid) {
  multi_clear_timeout(data, eid);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_timer)->log_level >= 1))
      Curl_trc_timer(data, eid, "cleared");
  } while (0);
}

c_fn void Curl_expire_clear_all(struct Curl_easy * data) {
  struct Curl_multi * multi = data->multi;
  if (!multi)
    return;
  if (Curl_timeouts_remove(&multi->timeouts, data)) {
    multi_timeouts_init(data);
    if (data->id >= 0)
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "[TIMEOUT] all cleared");
      } while (0);
  }
}

c_fn CURLMcode curl_multi_assign(CURLM * m, curl_socket_t sockfd, void * sockp) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_assign, &mresult) && (m)) {
    mresult = Curl_multi_ev_assign(m, sockfd, sockp);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn static void move_pending_to_connect(struct Curl_multi * multi, struct Curl_easy * data) {
  do {
  } while (0);
  Curl_uint32_bset_remove(&multi->pending, data->mid);
  Curl_uint32_bset_add(&multi->process, data->mid);
  mstate(data, MSTATE_CONNECT);
  Curl_multi_mark_dirty(data);
}

c_fn static void multi_schedule_pending(struct Curl_multi * multi) {
  uint32_t mid = multi->last_pending_mid;
  if (mid) {
    while (Curl_uint32_bset_next(&multi->pending, mid, &mid)) {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      if (data) {
        move_pending_to_connect(multi, data);
        multi->last_pending_mid = mid;
        return;
      }
      Curl_uint32_bset_remove(&multi->pending, mid);
      do {
      } while (0);
    }
    multi->last_pending_mid = 0;
  }
  if (Curl_uint32_bset_first(&multi->pending, &mid)) {
    do {
      struct Curl_easy * data = Curl_multi_get_easy(multi, mid);
      if (data) {
        move_pending_to_connect(multi, data);
        multi->last_pending_mid = mid;
        return;
      }
      Curl_uint32_bset_remove(&multi->pending, mid);
      do {
      } while (0);
    } while (Curl_uint32_bset_next(&multi->pending, mid, &mid));
  }
}

c_fn uint32_t Curl_multi_max_concurrent_streams(struct Curl_multi * multi) {
  do {
  } while (0);
  return multi->max_concurrent_streams;
}

c_fn CURL * * curl_multi_get_handles(CURLM * m) {
  struct Curl_mapi_guard guard;
  CURL * * a = ((void *)0);
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_get_handles, ((void *)0)) && (m)) {
    struct Curl_multi * multi = m;
    void * entry;
    size_t count = Curl_uint32_tbl_count(&multi->xfers);
    a = Curl_cmalloc((sizeof(struct Curl_easy *)) * (count + 1));
    if (a) {
      unsigned int i = 0;
      uint32_t mid;
      if (Curl_uint32_tbl_first(&multi->xfers, &mid, &entry)) {
        do {
          struct Curl_easy * data = entry;
          do {
          } while (0);
          if (!data->state.internal)
            a[i++] = data;
        } while (Curl_uint32_tbl_next(&multi->xfers, mid, &mid, &entry));
      }
      a[i] = ((void *)0);
    }
  }
  Curl_mapi_leave(&guard);
  return a;
}

c_fn CURLMcode curl_multi_get_offt(CURLM * m, CURLMinfo_offt info, curl_off_t * pvalue) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult = CURLM_OK;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_get_offt, &mresult) && (m)) {
    struct Curl_multi * multi = m;
    uint32_t n;
    if (!pvalue) {
      mresult = CURLM_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    switch (info) {
    case CURLMINFO_XFERS_CURRENT:
      n = Curl_uint32_tbl_count(&multi->xfers);
    if (n && multi->admin)
      .-n;
    *pvalue = (curl_off_t)n;
    break;
    case CURLMINFO_XFERS_RUNNING:
      n = Curl_uint32_bset_count(&multi->process);
    if (n && Curl_uint32_bset_contains(&multi->process, multi->admin->mid))
      .-n;
    *pvalue = (curl_off_t)n;
    break;
    case CURLMINFO_XFERS_PENDING:
      *pvalue = (curl_off_t)Curl_uint32_bset_count(&multi->pending);
    break;
    case CURLMINFO_XFERS_DONE:
      *pvalue = (curl_off_t)Curl_uint32_bset_count(&multi->msgsent);
    break;
    case CURLMINFO_XFERS_ADDED:
      *pvalue = multi->xfers_total_ever;
    break;
    default:
      *pvalue = -1;
    mresult = CURLM_UNKNOWN_OPTION;
    break;
    }
  }
  out:
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn static struct Curl_fixed_buf * fixed_buf_create(size_t len) {
  struct Curl_fixed_buf * fbuf;
  if (((18446744073709551615UL) - (sizeof((*fbuf)))) < len)
    return ((void *)0);
  fbuf = Curl_cmalloc(len + (sizeof((*fbuf))));
  if (fbuf)
    fbuf->len = len;
  return fbuf;
}

c_fn CURLcode Curl_multi_xfer_buf_borrow(struct Curl_easy * data, char * * pbuf, size_t * pbuflen) {
  do {
  } while (0);
  do {
  } while (0);
  *pbuf = ((void *)0);
  *pbuflen = 0;
  if (!data->multi) {
    Curl_failf(data, "transfer has no multi handle");
    return CURLE_FAILED_INIT;
  }
  if (!data->set.buffer_size) {
    Curl_failf(data, "transfer buffer size is 0");
    return CURLE_FAILED_INIT;
  }
  if (data->multi->xfer_buf_borrowed) {
    Curl_failf(data, "attempt to borrow xfer_buf when already borrowed");
    return CURLE_AGAIN;
  }
  if (data->multi->xfer_buf && data->set.buffer_size > data->multi->xfer_buf->len) {
    do {
      Curl_cfree(data->multi->xfer_buf);
      (data->multi->xfer_buf) = ((void *)0);
    } while (0);
  }
  if (!data->multi->xfer_buf) {
    data->multi->xfer_buf = fixed_buf_create(curlx_uitouz(data->set.buffer_size));
    if (!data->multi->xfer_buf) {
      Curl_failf(data, "could not allocate xfer_buf of %u bytes", data->set.buffer_size);
      return CURLE_OUT_OF_MEMORY;
    }
  }
  data->multi->xfer_buf_borrowed = 1;
  *pbuf = data->multi->xfer_buf->data;
  *pbuflen = data->multi->xfer_buf->len;
  return CURLE_OK;
}

c_fn void Curl_multi_xfer_buf_release(struct Curl_easy * data, char * buf) {
  (void)buf;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  data->multi->xfer_buf_borrowed = 0;
}

c_fn CURLcode Curl_multi_xfer_ulbuf_borrow(struct Curl_easy * data, char * * pbuf, size_t * pbuflen) {
  do {
  } while (0);
  do {
  } while (0);
  *pbuf = ((void *)0);
  *pbuflen = 0;
  if (!data->multi) {
    Curl_failf(data, "transfer has no multi handle");
    return CURLE_FAILED_INIT;
  }
  if (data->multi->xfer_ulbuf_borrowed) {
    Curl_failf(data, "attempt to borrow xfer_ulbuf when already borrowed");
    return CURLE_AGAIN;
  }
  if (data->multi->xfer_ulbuf && data->set.upload_buffer_size > data->multi->xfer_ulbuf->len) {
    do {
      Curl_cfree(data->multi->xfer_ulbuf);
      (data->multi->xfer_ulbuf) = ((void *)0);
    } while (0);
  }
  if (!data->multi->xfer_ulbuf) {
    data->multi->xfer_ulbuf = fixed_buf_create(curlx_uitouz(data->set.upload_buffer_size));
    if (!data->multi->xfer_ulbuf) {
      Curl_failf(data, "could not allocate xfer_ulbuf of %u bytes", data->set.upload_buffer_size);
      return CURLE_OUT_OF_MEMORY;
    }
  }
  data->multi->xfer_ulbuf_borrowed = 1;
  *pbuf = data->multi->xfer_ulbuf->data;
  *pbuflen = data->multi->xfer_ulbuf->len;
  return CURLE_OK;
}

c_fn void Curl_multi_xfer_ulbuf_release(struct Curl_easy * data, char * buf) {
  (void)buf;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  data->multi->xfer_ulbuf_borrowed = 0;
}

c_fn CURLcode Curl_multi_xfer_sockbuf_borrow(struct Curl_easy * data, size_t blen, char * * pbuf) {
  do {
  } while (0);
  *pbuf = ((void *)0);
  if (!data->multi) {
    *pbuf = Curl_cmalloc(blen);
    return *pbuf ? CURLE_OK : CURLE_OUT_OF_MEMORY;
  }
  if (data->multi->xfer_sockbuf_borrowed) {
    Curl_failf(data, "attempt to borrow xfer_sockbuf when already borrowed");
    return CURLE_AGAIN;
  }
  if (data->multi->xfer_sockbuf && blen > data->multi->xfer_sockbuf->len) {
    do {
      Curl_cfree(data->multi->xfer_sockbuf);
      (data->multi->xfer_sockbuf) = ((void *)0);
    } while (0);
  }
  if (!data->multi->xfer_sockbuf) {
    data->multi->xfer_sockbuf = fixed_buf_create(blen);
    if (!data->multi->xfer_sockbuf) {
      Curl_failf(data, "could not allocate xfer_sockbuf of %zu bytes", blen);
      return CURLE_OUT_OF_MEMORY;
    }
  }
  data->multi->xfer_sockbuf_borrowed = 1;
  *pbuf = data->multi->xfer_sockbuf->data;
  return CURLE_OK;
}

c_fn void Curl_multi_xfer_sockbuf_release(struct Curl_easy * data, char * buf) {
  do {
  } while (0);
  if (!data->multi) {
    Curl_cfree(buf);
  } else {
    do {
    } while (0);
    data->multi->xfer_sockbuf_borrowed = 0;
  }
}

c_fn static void multi_xfer_bufs_free(struct Curl_multi * multi) {
  do {
  } while (0);
  do {
    Curl_cfree(multi->xfer_buf);
    (multi->xfer_buf) = ((void *)0);
  } while (0);
  multi->xfer_buf_borrowed = 0;
  do {
    Curl_cfree(multi->xfer_ulbuf);
    (multi->xfer_ulbuf) = ((void *)0);
  } while (0);
  multi->xfer_ulbuf_borrowed = 0;
  do {
    Curl_cfree(multi->xfer_sockbuf);
    (multi->xfer_sockbuf) = ((void *)0);
  } while (0);
  multi->xfer_sockbuf_borrowed = 0;
}

c_fn struct Curl_easy * Curl_multi_get_easy(struct Curl_multi * multi, uint32_t mid) {
  struct Curl_easy * data = Curl_uint32_tbl_get(&multi->xfers, mid);
  if (((data) && ((data)->magic == 3235830701U)))
    return data;
  do {
    if ((((multi->admin) && (multi->admin)->set.verbose && (!(multi->admin)->state.feat || ((multi->admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(multi->admin, "invalid easy handle in xfer table for mid=%u", mid);
  } while (0);
  Curl_uint32_tbl_remove(&multi->xfers, mid);
  return ((void *)0);
}

c_fn _Bool Curl_multi_knows_easy(struct Curl_multi * multi, struct Curl_easy * data) {
  return Curl_uint32_tbl_get(&multi->xfers, data->mid) == data;
}

c_fn static uint32_t multi_xfers_running(struct Curl_multi * multi) {
  if (!multi) {
    do {
    } while (0);
    return 0;
  }
  return multi->xfers_alive;
}

c_fn uint32_t Curl_multi_xfers_attached(struct Curl_multi * multi) {
  if (!multi || !multi->admin) {
    do {
    } while (0);
    return 0;
  }
  return Curl_uint32_tbl_count(&multi->xfers) - 1;
}

c_fn void Curl_multi_mark_dirty(struct Curl_easy * data) {
  if (data->multi && data->mid != (4294967295U))
    Curl_uint32_bset_add(&data->multi->dirty, data->mid);
}

c_fn void Curl_multi_clear_dirty(struct Curl_easy * data) {
  if (data->multi && data->mid != (4294967295U))
    Curl_uint32_bset_remove(&data->multi->dirty, data->mid);
}

c_fn CURLMcode curl_multi_notify_enable(CURLM * m, unsigned int notification) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult = CURLM_OK;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_notify_enable, &mresult) && (m)) {
    mresult = Curl_mntfy_enable(m, notification);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_fn CURLMcode curl_multi_notify_disable(CURLM * m, unsigned int notification) {
  struct Curl_mapi_guard guard;
  CURLMcode mresult = CURLM_OK;
  if (Curl_mapi_enter(&guard, m, CURL_MAPI_FN_multi_notify_disable, &mresult) && (m)) {
    mresult = Curl_mntfy_disable(m, notification);
  }
  Curl_mapi_leave(&guard);
  return mresult;
}

c_tu_end sourceTU

end Curl.Lib.Multi
