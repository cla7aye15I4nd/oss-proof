import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Conncache

open C99

c_tu_begin sourceTU "lib/conncache.c"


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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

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

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto timediff_t curlx_ptimediff_ms(const struct curltime * newer, const struct curltime * older);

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

c_proto _Bool Curl_conn_is_multiplex(struct connectdata * conn);

c_proto _Bool Curl_conn_is_alive(struct Curl_easy * data, struct connectdata * conn, _Bool * input_pending);

c_proto CURLcode Curl_conn_keep_alive(struct Curl_easy * data, struct connectdata * conn);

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

c_fwd struct connectdata;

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

c_proto void * Curl_hash_add(struct Curl_hash * h, const void * key, size_t key_len, void * p);

c_proto int Curl_hash_delete(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len);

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

c_proto void Curl_uint32_bset_init(struct uint32_bset * bset);

c_proto CURLcode Curl_uint32_bset_resize(struct uint32_bset * bset, uint32_t nmax);

c_proto void Curl_uint32_bset_destroy(struct uint32_bset * bset);

c_proto _Bool Curl_uint32_bset_add(struct uint32_bset * bset, uint32_t i);

c_proto void Curl_uint32_bset_remove(struct uint32_bset * bset, uint32_t i);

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

c_proto _Bool Curl_uint32_tbl_first(struct uint32_tbl * tbl, uint32_t * pkey, void * * pentry);

c_proto _Bool Curl_uint32_tbl_next(struct uint32_tbl * tbl, uint32_t last_key, uint32_t * pkey, void * * pentry);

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

c_proto void Curl_cpool_init(struct cpool * cpool, struct Curl_share * share, size_t size);

c_proto void Curl_cpool_destroy(struct cpool * cpool, struct Curl_easy * admin);

c_proto void Curl_cpool_xfer_init(struct Curl_easy * data);

c_proto struct connectdata * Curl_cpool_get_last_conn(struct Curl_easy * data);

c_proto CURLcode Curl_cpool_add(struct Curl_easy * data, struct connectdata * conn, uint32_t max_total, uint32_t max_host, const struct curltime * pnow);

c_proto void Curl_cpool_conn_was_used(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow);

c_proto timediff_t Curl_cpool_conn_age_ms(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow);

c_typedef enum { CPOOL_MATCH_FOUND, CPOOL_MATCH_CONT, CPOOL_MATCH_CLOSE, CPOOL_MATCH_TOO_OLD } cpool_match_result;

c_typedef_fn cpool_match_result Curl_cpool_conn_match_cb(struct connectdata *, void *);

c_typedef_fn _Bool Curl_cpool_done_match_cb(void *);

c_proto _Bool Curl_cpool_find(struct Curl_easy * data, const char * destination, _Bool prune_dead, const struct curltime * pnow, Curl_cpool_conn_match_cb * conn_cb, Curl_cpool_done_match_cb * done_cb, void * userdata);

c_proto CURLcode Curl_cpool_upkeep(struct Curl_easy * data);

c_typedef enum { CPOOL_DO_KEEP, CPOOL_DO_IDLE, CPOOL_DO_CLOSE, CPOOL_DO_TERMINATE } cpool_do_result;

c_typedef_fn cpool_do_result Curl_cpool_return_cb(struct Curl_easy *, struct connectdata *, void *, const struct curltime *);

c_proto void Curl_cpool_return(struct Curl_easy * data, struct connectdata * conn, Curl_cpool_return_cb * cb, void * cbdata, const struct curltime * pnow);

c_proto void Curl_cpool_nw_changed(struct cpool * cpool, struct Curl_easy * admin);

c_proto _Bool Curl_cpool_conn_seems_healthy(struct connectdata * conn, struct Curl_easy * data, const struct curltime * pnow);

c_struct ptrarray {
  void * * data;
  uint32_t n;
  uint32_t capacity;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct Curl_share;

c_fwd struct Curl_sigpipe_ctx;

c_proto void Curl_cshutdn_terminate(struct Curl_easy * admin, struct connectdata * conn, _Bool do_shutdown);

c_proto void Curl_cshutdn_try_once(struct Curl_easy * admin, struct connectdata * conn, _Bool * done);

c_struct cshutdn {
  struct ptrarray conns;
};

c_proto size_t Curl_cshutdn_count(struct cshutdn * cshutdn);

c_proto size_t Curl_cshutdn_dest_count(struct cshutdn * cshutdn, const char * destination);

c_proto size_t Curl_cshutdn_close_oldest(struct cshutdn * cshutdn, struct Curl_easy * admin, const char * destination, size_t count);

c_proto void Curl_cshutdn_add(struct cshutdn * cshutdn, struct Curl_multi * multi, struct connectdata * conn, size_t max_shutdowns);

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

c_struct uint32_spbset_chunk {
  struct uint32_spbset_chunk * next;
  uint64_t slots[4];
  uint32_t offset;
};

c_struct uint32_spbset {
  struct uint32_spbset_chunk head;
};

c_proto void Curl_uint32_spbset_init(struct uint32_spbset * bset);

c_proto void Curl_uint32_spbset_destroy(struct uint32_spbset * bset);

c_proto uint32_t Curl_uint32_spbset_count(struct uint32_spbset * bset);

c_proto _Bool Curl_uint32_spbset_add(struct uint32_spbset * bset, uint32_t i);

c_proto void Curl_uint32_spbset_remove(struct uint32_spbset * bset, uint32_t i);

c_proto _Bool Curl_uint32_spbset_first(struct uint32_spbset * bset, uint32_t * pfirst);

c_proto _Bool Curl_uint32_spbset_next(struct uint32_spbset * bset, uint32_t last, uint32_t * pnext);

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

c_proto struct Curl_easy * Curl_get_admin(struct Curl_easy * data);

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_attach_connection(struct Curl_easy * data, struct connectdata * conn, _Bool matched);

c_proto void Curl_detach_connection(struct Curl_easy * data);

c_proto uint32_t Curl_multi_xfers_attached(struct Curl_multi * multi);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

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

c_proto CURLSHcode Curl_share_lock_share(struct Curl_share * share, struct Curl_easy * data, curl_lock_data type, curl_lock_access accesstype);

c_proto CURLSHcode Curl_share_unlock_share(struct Curl_share * share, struct Curl_easy * data, curl_lock_data type);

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

c_struct cpool_bundle {
  struct uint32_spbset ids;
  uint32_t refcount;
};

c_fn static void cpool_bundle_unlink(struct cpool_bundle * * pbundle) {
  if (*pbundle) {
    struct cpool_bundle * bundle = *pbundle;
    do {
    } while (0);
    *pbundle = ((void *)0);
    if (bundle->refcount)
      bundle->refcount.-;
    if (!bundle->refcount) {
      Curl_uint32_spbset_destroy(&bundle->ids);
      Curl_cfree(bundle);
    }
  }
}

c_fn static void cpool_bundle_link(struct cpool_bundle * * pdest, struct cpool_bundle * src) {
  if (*pdest != src) {
    cpool_bundle_unlink(pdest);
    *pdest = src;
    if (src) {
      do {
      } while (0);
      src->refcount++;
    }
  }
}

c_fn static struct cpool_bundle * cpool_create_bundle(void) {
  struct cpool_bundle * bundle = Curl_ccalloc(1, (sizeof((*bundle))));
  if (!bundle)
    return ((void *)0);
  Curl_uint32_spbset_init(&bundle->ids);
  bundle->refcount = 1;
  return bundle;
}

c_fn static _Bool cpool_bundle_add_id(struct cpool * cpool, struct cpool_bundle * bundle, const char * destination, uint32_t pool_id) {
  if (!Curl_uint32_spbset_add(&bundle->ids, pool_id))
    return 0;
  if (Curl_uint32_spbset_count(&bundle->ids) == 1) {
    struct cpool_bundle * new_ref = ((void *)0);
    cpool_bundle_link(&new_ref, bundle);
    if (!Curl_hash_add(&cpool->dest2bundle, destination, strlen(destination), new_ref)) {
      cpool_bundle_unlink(&new_ref);
      return 0;
    }
  }
  return 1;
}

c_fn static void cpool_bundle_remove_id(struct cpool * cpool, struct cpool_bundle * bundle, const char * destination, uint32_t pool_id) {
  Curl_uint32_spbset_remove(&bundle->ids, pool_id);
  if (!Curl_uint32_spbset_count(&bundle->ids)) {
    Curl_hash_delete(&cpool->dest2bundle, destination, strlen(destination));
  }
}

c_fn static void cpool_bundle_hash_dtor(void * entry) {
  struct cpool_bundle * bundle = entry;
  cpool_bundle_unlink(&bundle);
}

c_fn static struct cpool_bundle * cpool_get_bundle(struct cpool * cpool, const char * destination) {
  struct cpool_bundle * bundle = ((void *)0);
  cpool_bundle_link(&bundle, Curl_hash_pick(&cpool->dest2bundle, destination, strlen(destination)));
  return bundle;
}

c_fn static void cpool_remove_conn(struct cpool * cpool, struct connectdata * conn) {
  uint32_t cpid = conn->cpid;
  do {
  } while (0);
  if (cpid != (4294967295U)) {
    struct cpool_bundle * bundle;
    Curl_uint32_tbl_remove(&cpool->conns, cpid);
    Curl_uint32_bset_remove(&cpool->idles, cpid);
    conn->cpid = (4294967295U);
    bundle = cpool_get_bundle(cpool, conn->destination);
    do {
    } while (0);
    if (bundle)
      cpool_bundle_remove_id(cpool, bundle, conn->destination, cpid);
    cpool_bundle_unlink(&bundle);
  }
}

c_fn static void cpool_discard_conn(struct cpool * cpool, struct Curl_easy * data, struct connectdata * conn, _Bool aborted) {
  struct Curl_easy * admin;
  _Bool done = 0;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  admin = Curl_get_admin(data);
  if ((!!(conn)->attached_xfers)) {
    do {
      if ((((admin) && (admin)->set.verbose && (!(admin)->state.feat || ((admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(admin, "[CPOOL] not discarding #%ld still in use by %u transfers", conn->connection_id, conn->attached_xfers);
    } while (0);
    do {
    } while (0);
    return;
  }
  if (conn->bits.connect_only)
    aborted = 1;
  conn->bits.aborted = aborted;
  if (aborted)
    done = 1;
  if (!done) {
    Curl_cshutdn_try_once(admin, conn, &done);
  }
  if (done || !data->multi)
    Curl_cshutdn_terminate(admin, conn, 0);
  else {
    struct Curl_multi * multi = data->multi;
    size_t max_shutdowns = multi->max_total_connections;
    uint32_t num_conns = Curl_uint32_tbl_count(&cpool->conns);
    if (num_conns < max_shutdowns)
      max_shutdowns -= num_conns;
    else
      if (max_shutdowns)
        max_shutdowns = 1;
      else
        max_shutdowns = ((num_conns / 4) > (128) ? (num_conns / 4) : (128));
    Curl_cshutdn_add(&multi->cshutdn, multi, conn, max_shutdowns);
  }
}

c_fn void Curl_cpool_init(struct cpool * cpool, struct Curl_share * share, size_t size) {
  Curl_uint32_tbl_init(&cpool->conns);
  Curl_uint32_bset_init(&cpool->idles);
  Curl_hash_init(&cpool->dest2bundle, size, CURL_HASH_TYPE_BYTES, cpool_bundle_hash_dtor);
  cpool->share = share;
  cpool->initialized = 1;
  cpool->in_shutdown = 0;
  cpool->locked = 0;
}

c_fn void Curl_cpool_destroy(struct cpool * cpool, struct Curl_easy * admin) {
  if (cpool && cpool->initialized && admin) {
    void * entry;
    uint32_t cpid;
    do {
      if ((((admin) && (admin)->set.verbose && (!(admin)->state.feat || ((admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(admin, "%s[CPOOL] destroy, %u connections", cpool->share ? "[SHARE] " : "", Curl_uint32_tbl_count(&cpool->conns));
    } while (0);
    do {
      if (cpool) {
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_lock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
        do {
        } while (0);
        (cpool)->locked = 1;
      }
    } while (0);
    if (Curl_uint32_tbl_first(&cpool->conns, &cpid, &entry)) {
      struct Curl_sigpipe_ctx pipe_ctx;
      sigpipe_init(&pipe_ctx);
      sigpipe_apply(admin, &pipe_ctx);
      do {
        struct connectdata * conn = entry;
        cpool_remove_conn(cpool, conn);
        cpool_discard_conn(cpool, admin, conn, 0);
      } while (Curl_uint32_tbl_next(&cpool->conns, cpid, &cpid, &entry));
      sigpipe_restore(&pipe_ctx);
    }
    do {
      if (cpool) {
        do {
        } while (0);
        (cpool)->locked = 0;
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_unlock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT);
      }
    } while (0);
    Curl_hash_destroy(&cpool->dest2bundle);
    Curl_uint32_bset_destroy(&cpool->idles);
    Curl_uint32_tbl_destroy(&cpool->conns);
    cpool->initialized = 0;
  }
}

c_fn static struct cpool * cpool_get_instance(struct Curl_easy * data) {
  do {
  } while (0);
  if (((data->share) && ((data->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
    return &data->share->cpool;
  else
    if (data->multi_easy)
      return &data->multi_easy->cpool;
    else
      if (data->multi)
        return &data->multi->cpool;
  return ((void *)0);
}

c_fn void Curl_cpool_xfer_init(struct Curl_easy * data) {
  struct cpool * cpool = cpool_get_instance(data);
  if (cpool) {
    do {
      if (cpool) {
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_lock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
        do {
        } while (0);
        (cpool)->locked = 1;
      }
    } while (0);
    data->id = cpool->next_easy_id++;
    if (cpool->next_easy_id == 9223372036854775807L)
      cpool->next_easy_id = 0;
    data->state.last_conn_id = -1;
    data->state.last_cpid = (4294967295U);
    do {
      if (cpool) {
        do {
        } while (0);
        (cpool)->locked = 0;
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_unlock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT);
      }
    } while (0);
  } else {
    do {
    } while (0);
    data->id = 0;
    data->state.last_conn_id = -1;
    data->state.last_cpid = (4294967295U);
  }
}

c_fn static _Bool cpool_conn_can_be_closed(struct connectdata * conn) {
  return (conn && !(!!(conn)->attached_xfers) && !conn->bits.connect_only);
}

c_fn static struct connectdata * cpool_bundle_get_oldest_idle(struct cpool * cpool, struct cpool_bundle * bundle, const struct curltime * pnow) {
  uint32_t cpid;
  uint32_t oldest_id = (4294967295U);
  timediff_t unused_ms;
  timediff_t oldest_ms = -1;
  if (Curl_uint32_spbset_first(&bundle->ids, &cpid)) {
    do {
      struct connectdata * conn = Curl_uint32_tbl_get(&cpool->conns, cpid);
      if (cpool_conn_can_be_closed(conn)) {
        unused_ms = curlx_ptimediff_ms(pnow, &conn->created) - conn->lastused_ms;
        if (unused_ms > oldest_ms) {
          oldest_ms = unused_ms;
          oldest_id = cpid;
        }
      } else
        if (!conn) {
          do {
          } while (0);
          Curl_uint32_spbset_remove(&bundle->ids, cpid);
        }
    } while (Curl_uint32_spbset_next(&bundle->ids, cpid, &cpid));
  }
  return Curl_uint32_tbl_get(&cpool->conns, oldest_id);
}

c_fn static struct connectdata * cpool_get_oldest_idle(struct cpool * cpool, const struct curltime * pnow, timediff_t min_age_ms) {
  uint32_t cpid;
  uint32_t oldest_id = (4294967295U);
  timediff_t oldest_idle_ms = -1;
  timediff_t idle_ms;
  if (Curl_uint32_bset_first(&cpool->idles, &cpid)) {
    do {
      struct connectdata * conn = Curl_uint32_tbl_get(&cpool->conns, cpid);
      if (cpool_conn_can_be_closed(conn)) {
        idle_ms = curlx_ptimediff_ms(pnow, &conn->created) - conn->lastused_ms;
        if ((idle_ms >= min_age_ms) && (idle_ms > oldest_idle_ms)) {
          oldest_idle_ms = idle_ms;
          oldest_id = cpid;
        }
      } else {
        do {
        } while (0);
        Curl_uint32_bset_remove(&cpool->idles, cpid);
      }
    } while (Curl_uint32_bset_next(&cpool->idles, cpid, &cpid));
  }
  return Curl_uint32_tbl_get(&cpool->conns, oldest_id);
}

c_fn static void cpool_conn_close(struct cpool * cpool, struct Curl_easy * data, struct connectdata * conn, _Bool aborted) {
  struct Curl_easy * admin;
  _Bool do_lock;
  do {
  } while (0);
  do {
  } while (0);
  if (!cpool)
    return;
  if ((!!(conn)->attached_xfers)) {
    do {
    } while (0);
    do {
    } while (0);
    return;
  }
  admin = Curl_get_admin(data);
  do_lock = !((cpool) && (cpool)->locked);
  if (do_lock)
    do {
      if (cpool) {
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_lock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
        do {
        } while (0);
        (cpool)->locked = 1;
      }
    } while (0);
  if (conn->cpid != (4294967295U)) {
    cpool_remove_conn(cpool, conn);
    do {
    } while (0);
  }
  if (conn->bits.connect_only)
    aborted = 1;
  if (data->multi) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "%s connection #%ld", aborted ? "closing" : "shutting down", conn->connection_id);
    } while (0);
    cpool_discard_conn(&data->multi->cpool, data, conn, aborted);
  } else {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "closing connection #%ld", conn->connection_id);
    } while (0);
    Curl_cshutdn_terminate(admin, conn, !aborted);
  }
  if (do_lock)
    do {
      if (cpool) {
        do {
        } while (0);
        (cpool)->locked = 0;
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_unlock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT);
      }
    } while (0);
}

c_fn void Curl_conn_close(struct Curl_easy * data, struct connectdata * conn, _Bool aborted) {
  struct cpool * cpool = cpool_get_instance(data);
  cpool_conn_close(cpool, data, conn, aborted);
}

c_fn static void cpool_evict_conn(struct cpool * cpool, struct Curl_easy * admin, struct connectdata * conn) {
  if (cpool->share) {
    cpool_remove_conn(cpool, conn);
    Curl_cshutdn_terminate(admin, conn, 1);
  } else
    cpool_conn_close(cpool, admin, conn, 0);
}

c_fn static int cpool_check_limits(struct Curl_easy * data, uint32_t max_total, struct connectdata * to_add, uint32_t max_host, struct cpool_bundle * bundle, const struct curltime * pnow) {
  struct cpool * cpool = cpool_get_instance(data);
  struct cshutdn * cshutdn = data->multi ? &data->multi->cshutdn : ((void *)0);
  struct Curl_easy * admin = ((void *)0);
  if (!cpool)
    return 0;
  if (!max_total && !max_host)
    return 0;
  if (max_host) {
    size_t live = 0;
    size_t shutdowns = 0;
    admin = Curl_get_admin(data);
    if (bundle) {
      live = Curl_uint32_spbset_count(&bundle->ids);
      if (live >= max_host) {
        size_t over = live - max_host + 1;
        for (; over; .-over) {
          struct connectdata * oldest_idle = cpool_bundle_get_oldest_idle(cpool, bundle, pnow);
          if (!oldest_idle)
            break;
          do {
            if ((((admin) && (admin)->set.verbose && (!(admin)->state.feat || ((admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
              Curl_trc_multi(admin, "Shutting down connection #%ld to '%s' due to destination limit of %u", oldest_idle->connection_id, oldest_idle->destination, max_host);
          } while (0);
          cpool_evict_conn(cpool, admin, oldest_idle);
        }
        live = Curl_uint32_spbset_count(&bundle->ids);
      }
    }
    if (cshutdn) {
      shutdowns = Curl_cshutdn_dest_count(cshutdn, to_add->destination);
      if (shutdowns && ((live + shutdowns) >= max_host)) {
        size_t over = live + shutdowns - max_host + 1;
        shutdowns -= Curl_cshutdn_close_oldest(cshutdn, admin, to_add->destination, over);
      }
    }
    if ((live + shutdowns) >= max_host)
      return 1;
  }
  if (max_total && !data->state.internal) {
    size_t shutdowns = 0;
    uint32_t num_conns = Curl_uint32_tbl_count(&cpool->conns);
    if (!admin)
      admin = Curl_get_admin(data);
    if (num_conns >= max_total) {
      size_t over = num_conns - max_total + 1;
      for (; over; .-over) {
        struct connectdata * oldest_idle = cpool_get_oldest_idle(cpool, pnow, 0);
        if (!oldest_idle)
          break;
        do {
          if ((((admin) && (admin)->set.verbose && (!(admin)->state.feat || ((admin)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(admin, "Shutting down idle connection #%ld to '%s' due to total limit of %u", oldest_idle->connection_id, oldest_idle->destination, max_total);
        } while (0);
        cpool_evict_conn(cpool, admin, oldest_idle);
      }
    }
    num_conns = Curl_uint32_tbl_count(&cpool->conns);
    if (cshutdn) {
      shutdowns = Curl_cshutdn_count(cshutdn);
      if (shutdowns && (num_conns + shutdowns) >= max_total) {
        size_t over = num_conns + shutdowns - max_total + 1;
        shutdowns -= Curl_cshutdn_close_oldest(cshutdn, admin, ((void *)0), over);
      }
    }
    if ((num_conns + shutdowns) >= max_total)
      return 2;
  }
  return 0;
}

c_fn CURLcode Curl_cpool_add(struct Curl_easy * data, struct connectdata * conn, uint32_t max_total, uint32_t max_host, const struct curltime * pnow) {
  CURLcode result = CURLE_OK;
  struct cpool_bundle * bundle = ((void *)0);
  struct cpool * cpool = cpool_get_instance(data);
  uint32_t capacity;
  uint32_t cpid;
  do {
  } while (0);
  do {
  } while (0);
  if (!cpool)
    return CURLE_FAILED_INIT;
  do {
  } while (0);
  conn->created = *pnow;
  conn->connect_start_ms = -1;
  do {
    if (cpool) {
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_lock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
      do {
      } while (0);
      (cpool)->locked = 1;
    }
  } while (0);
  bundle = cpool_get_bundle(cpool, conn->destination);
  switch (cpool_check_limits(data, max_total, conn, max_host, bundle, pnow)) {
  case 1:
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "No more connections allowed to host");
    } while (0);
  result = CURLE_NO_CONNECTION_AVAILABLE;
  goto out;
  case 2:
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "No connections available, total of %u reached.", data->multi->max_total_connections);
    } while (0);
  result = CURLE_NO_CONNECTION_AVAILABLE;
  goto out;
  default:
    break;
  }
  capacity = Curl_uint32_tbl_capacity(&cpool->conns);
  if (capacity == (4294967295U)) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "No connections available, pool at max capacity");
    } while (0);
    result = CURLE_NO_CONNECTION_AVAILABLE;
    goto out;
  }
  if (Curl_uint32_tbl_count(&cpool->conns) >= capacity) {
    uint32_t growth;
    uint32_t ncapacity;
    growth = ((capacity) > (16) ? (capacity) : (16));
    if (((4294967295U) - growth) >= capacity)
      ncapacity = capacity + growth;
    else
      ncapacity = (4294967295U);
    if (Curl_uint32_bset_resize(&cpool->idles, ncapacity) || Curl_uint32_tbl_resize(&cpool->conns, ncapacity)) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
  }
  if (!bundle) {
    bundle = cpool_create_bundle();
    if (!bundle) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
  }
  if (!Curl_uint32_tbl_add(&cpool->conns, conn, &cpid)) {
    do {
    } while (0);
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  conn->cpid = cpid;
  if (!cpool_bundle_add_id(cpool, bundle, conn->destination, cpid)) {
    Curl_uint32_tbl_remove(&cpool->conns, cpid);
    conn->cpid = (4294967295U);
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  conn->connection_id = cpool->next_connection_id++;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
      Curl_trc_multi(data, "[CPOOL] added connection %ld. The cache now contains %u members", conn->connection_id, Curl_uint32_tbl_count(&cpool->conns));
  } while (0);
  out:
  cpool_bundle_unlink(&bundle);
  do {
    if (cpool) {
      do {
      } while (0);
      (cpool)->locked = 0;
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_unlock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT);
    }
  } while (0);
  return result;
}

c_fn static _Bool cpool_foreach(struct Curl_easy * data, struct cpool * cpool, void * param, int (*func)(struct cpool *, struct Curl_easy *, struct connectdata *, void *)) {
  void * entry;
  uint32_t cpid;
  if (!cpool)
    return 0;
  if (Curl_uint32_tbl_first(&cpool->conns, &cpid, &entry)) {
    do {
      struct connectdata * conn = entry;
      if (conn && func(cpool, data, conn, param) == 1)
        return 1;
    } while (Curl_uint32_tbl_next(&cpool->conns, cpid, &cpid, &entry));
  }
  return 0;
}

c_fn static _Bool cpool_conn_now_idle(struct cpool * cpool, struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow) {
  struct connectdata * oldest_idle = ((void *)0);
  struct Curl_easy * admin;
  uint32_t maxconnects;
  _Bool kept = 1;
  timediff_t min_age_ms = 0;
  if (!data || !data->multi)
    return kept;
  Curl_uint32_bset_add(&cpool->idles, conn->cpid);
  if (!data->multi->maxconnects) {
    uint32_t attached = Curl_multi_xfers_attached(data->multi);
    maxconnects = (attached <= (4294967295U) / 2) ? attached * 2 : (4294967295U);
    min_age_ms = 1000;
  } else {
    maxconnects = data->multi->maxconnects;
  }
  if (cpool && maxconnects && (maxconnects < (4294967295U))) {
    uint32_t num_conns = Curl_uint32_tbl_count(&cpool->conns);
    admin = Curl_get_admin(data);
    if (num_conns > maxconnects) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Connection pool is full, closing the oldest of %u/%u", num_conns, maxconnects);
      } while (0);
      oldest_idle = cpool_get_oldest_idle(cpool, pnow, min_age_ms);
      kept = (oldest_idle != conn);
      if (oldest_idle) {
        cpool_evict_conn(cpool, admin, oldest_idle);
      }
    }
  }
  return kept;
}

c_proto static void cpool_prune_dead(struct cpool * cpool, struct Curl_easy * data, const struct curltime * pnow);

c_fn static _Bool cpool_find_act(struct cpool * cpool, struct Curl_easy * data, struct connectdata * conn, cpool_match_result match) {
  switch (match) {
  case CPOOL_MATCH_FOUND:
    return 1;
  case CPOOL_MATCH_TOO_OLD:
    if (!cpool_conn_can_be_closed(conn))
      return 0;
  __c_fallthrough;
  case CPOOL_MATCH_CLOSE:
    cpool_conn_close(cpool, data, conn, 0);
  break;
  default:
    break;
  }
  return 0;
}

c_fn _Bool Curl_cpool_find(struct Curl_easy * data, const char * destination, _Bool prune_dead, const struct curltime * pnow, Curl_cpool_conn_match_cb * conn_cb, Curl_cpool_done_match_cb * done_cb, void * userdata) {
  struct cpool * cpool = cpool_get_instance(data);
  struct cpool_bundle * bundle = ((void *)0);
  _Bool found = 0;
  do {
  } while (0);
  do {
  } while (0);
  if (!cpool)
    return 0;
  do {
    if (cpool) {
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_lock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
      do {
      } while (0);
      (cpool)->locked = 1;
    }
  } while (0);
  if (prune_dead)
    cpool_prune_dead(cpool, data, pnow);
  if (data->state.last_cpid != (4294967295U)) {
    struct connectdata * conn = Curl_uint32_tbl_get(&cpool->conns, data->state.last_cpid);
    if (conn && (data->state.last_conn_id == conn->connection_id)) {
      found = cpool_find_act(cpool, data, conn, conn_cb(conn, userdata));
      if (found)
        goto out;
    } else {
      data->state.last_conn_id = -1;
      data->state.last_cpid = (4294967295U);
    }
  }
  bundle = cpool_get_bundle(cpool, destination);
  if (bundle) {
    uint32_t cpid;
    if (Curl_uint32_spbset_first(&bundle->ids, &cpid)) {
      do {
        struct connectdata * conn = Curl_uint32_tbl_get(&cpool->conns, cpid);
        if (conn) {
          if (data->state.last_conn_id != conn->connection_id) {
            found = cpool_find_act(cpool, data, conn, conn_cb(conn, userdata));
            if (found)
              goto out;
          }
        } else {
          do {
          } while (0);
          Curl_uint32_spbset_remove(&bundle->ids, cpid);
        }
      } while (Curl_uint32_spbset_next(&bundle->ids, cpid, &cpid));
    }
  }
  out:
  if (done_cb) {
    found = done_cb(userdata);
  }
  cpool_bundle_unlink(&bundle);
  do {
    if (cpool) {
      do {
      } while (0);
      (cpool)->locked = 0;
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_unlock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT);
    }
  } while (0);
  return found;
}

c_struct cpool_reaper_ctx {
  size_t reaped;
  const struct curltime * pnow;
};

c_fn static int cpool_reap_dead_cb(struct cpool * cpool, struct Curl_easy * admin, struct connectdata * conn, void * param) {
  struct cpool_reaper_ctx * reaper = param;
  if (cpool_conn_can_be_closed(conn)) {
    if (conn->bits.no_reuse || conn->bits.close || !Curl_cpool_conn_seems_healthy(conn, admin, reaper->pnow)) {
      reaper->reaped++;
      cpool_conn_close(cpool, admin, conn, 0);
    }
  }
  return 0;
}

c_fn static void cpool_prune_dead(struct cpool * cpool, struct Curl_easy * data, const struct curltime * pnow) {
  timediff_t elapsed_ms = curlx_ptimediff_ms(pnow, &cpool->last_cleanup);
  if (elapsed_ms >= 1000L) {
    struct Curl_easy * admin = Curl_get_admin(data);
    struct cpool_reaper_ctx reaper;
    memset(&reaper, 0, (sizeof((reaper))));
    reaper.pnow = pnow;
    cpool_foreach(admin, cpool, &reaper, cpool_reap_dead_cb);
    cpool->last_cleanup = *pnow;
  }
}

c_fn static int conn_upkeep(struct cpool * cpool, struct Curl_easy * admin, struct connectdata * conn, void * param) {
  const struct curltime * pnow = Curl_pgrs_now(admin);
  (void)param;
  if ((curlx_ptimediff_ms(pnow, &conn->created) - conn->lastupkeep_ms) >= admin->set.upkeep_interval_ms) {
    CURLcode result;
    conn->lastupkeep_ms = curlx_ptimediff_ms(pnow, &conn->created);
    Curl_attach_connection(admin, conn, 0);
    result = Curl_conn_keep_alive(admin, conn);
    Curl_detach_connection(admin);
    if (result && cpool_conn_can_be_closed(conn)) {
      cpool_conn_close(cpool, admin, conn, 0);
    }
  }
  return 0;
}

c_fn CURLcode Curl_cpool_upkeep(struct Curl_easy * data) {
  struct cpool * cpool = cpool_get_instance(data);
  struct Curl_easy * admin = Curl_get_admin(data);
  if (!cpool)
    return CURLE_OK;
  do {
    if (cpool) {
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_lock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
      do {
      } while (0);
      (cpool)->locked = 1;
    }
  } while (0);
  cpool_foreach(admin, cpool, ((void *)0), conn_upkeep);
  do {
    if (cpool) {
      do {
      } while (0);
      (cpool)->locked = 0;
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_unlock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT);
    }
  } while (0);
  return CURLE_OK;
}

c_fn struct connectdata * Curl_cpool_get_last_conn(struct Curl_easy * data) {
  struct cpool * cpool = cpool_get_instance(data);
  if (cpool && (data->state.last_cpid != (4294967295U))) {
    struct connectdata * conn;
    do {
      if (cpool) {
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_lock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
        do {
        } while (0);
        (cpool)->locked = 1;
      }
    } while (0);
    conn = Curl_uint32_tbl_get(&cpool->conns, data->state.last_cpid);
    do {
      if (cpool) {
        do {
        } while (0);
        (cpool)->locked = 0;
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_unlock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT);
      }
    } while (0);
    if (conn && (data->state.last_conn_id == conn->connection_id))
      return conn;
    data->state.last_cpid = (4294967295U);
    data->state.last_conn_id = -1;
  }
  return ((void *)0);
}

c_fn void Curl_cpool_return(struct Curl_easy * data, struct connectdata * conn, Curl_cpool_return_cb * cb, void * cbdata, const struct curltime * pnow) {
  struct cpool * cpool = cpool_get_instance(data);
  do {
    if (cpool) {
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_lock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
      do {
      } while (0);
      (cpool)->locked = 1;
    }
  } while (0);
  conn->lastchecked_ms = conn->lastupkeep_ms = conn->lastused_ms = curlx_ptimediff_ms(pnow, &conn->created);
  switch (cb(data, conn, cbdata, pnow)) {
  case CPOOL_DO_KEEP:
    break;
  case CPOOL_DO_IDLE:
    if (cpool_conn_now_idle(cpool, data, conn, pnow)) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Connection #%ld to host %s:%u left intact", conn->connection_id, conn->origin->user_hostname, conn->origin->port);
      } while (0);
    } else {
      data->state.last_conn_id = -1;
      data->state.last_cpid = (4294967295U);
    }
  break;
  case CPOOL_DO_CLOSE:
    Curl_conn_close(data, conn, 0);
  break;
  case CPOOL_DO_TERMINATE:
    Curl_conn_close(data, conn, 1);
  break;
  }
  do {
    if (cpool) {
      do {
      } while (0);
      (cpool)->locked = 0;
      if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
        Curl_share_unlock_share((cpool)->share, (data), CURL_LOCK_DATA_CONNECT);
    }
  } while (0);
}

c_fn static int cpool_reap_no_reuse(struct cpool * cpool, struct Curl_easy * admin, struct connectdata * conn, void * param) {
  (void)param;
  conn->bits.no_reuse = 1;
  if (cpool_conn_can_be_closed(conn))
    cpool_conn_close(cpool, admin, conn, 0);
  return 0;
}

c_fn void Curl_cpool_nw_changed(struct cpool * cpool, struct Curl_easy * admin) {
  if (cpool && admin) {
    do {
      if (cpool) {
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_lock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT, CURL_LOCK_ACCESS_SINGLE);
        do {
        } while (0);
        (cpool)->locked = 1;
      }
    } while (0);
    cpool_foreach(admin, cpool, ((void *)0), cpool_reap_no_reuse);
    do {
      if (cpool) {
        do {
        } while (0);
        (cpool)->locked = 0;
        if ((((cpool)->share) && (((cpool)->share)->specifier & (1 << CURL_LOCK_DATA_CONNECT))))
          Curl_share_unlock_share((cpool)->share, (admin), CURL_LOCK_DATA_CONNECT);
      }
    } while (0);
  }
}

c_fn static _Bool cpool_conn_too_old(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow) {
  timediff_t age_ms;
  if (data->set.conn_max_idle_ms) {
    age_ms = curlx_ptimediff_ms(pnow, &conn->created) - conn->lastused_ms;
    if (age_ms > data->set.conn_max_idle_ms) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Too old connection (%ld ms idle, max idle is %ld ms), disconnect it", age_ms, data->set.conn_max_idle_ms);
      } while (0);
      return 1;
    }
  }
  if (data->set.conn_max_age_ms) {
    age_ms = curlx_ptimediff_ms(pnow, &conn->created);
    if (age_ms > data->set.conn_max_age_ms) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Too old connection (created %ld ms ago, max lifetime is %ld ms), disconnect it", age_ms, data->set.conn_max_age_ms);
      } while (0);
      return 1;
    }
  }
  return 0;
}

c_fn _Bool Curl_cpool_conn_seems_healthy(struct connectdata * conn, struct Curl_easy * data, const struct curltime * pnow) {
  struct Curl_easy * admin;
  _Bool healthy = 1;
  do {
  } while (0);
  if (cpool_conn_can_be_closed(conn) && cpool_conn_too_old(data, conn, pnow))
    return 0;
  if ((!!(conn)->attached_xfers) && !conn->scheme->run->connection_is_dead && (curlx_ptimediff_ms(pnow, &conn->created) - conn->lastchecked_ms) < 1000)
    return 1;
  admin = Curl_get_admin(data);
  if (conn->scheme->run->connection_is_dead) {
    Curl_attach_connection(admin, conn, 0);
    healthy = !conn->scheme->run->connection_is_dead(admin, conn);
    Curl_detach_connection(admin);
  } else {
    _Bool input_pending = 0;
    Curl_attach_connection(admin, conn, 0);
    healthy = Curl_conn_is_alive(admin, conn, &input_pending);
    Curl_detach_connection(admin);
    if (healthy && input_pending && !(!!(conn)->attached_xfers) && !Curl_conn_is_multiplex(conn)) {
      do {
      } while (0);
      healthy = 0;
    }
  }
  if (healthy)
    conn->lastchecked_ms = curlx_ptimediff_ms(pnow, &conn->created);
  return healthy;
}

c_fn void Curl_cpool_conn_was_used(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow) {
  (void)data;
  conn->lastupkeep_ms = curlx_ptimediff_ms(pnow, &conn->created);
}

c_fn timediff_t Curl_cpool_conn_age_ms(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow) {
  (void)data;
  return curlx_ptimediff_ms(pnow, &conn->created);
}

c_tu_end sourceTU

end Curl.Lib.Conncache
