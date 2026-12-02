import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.CfSocket

open C99

c_tu_begin sourceTU "lib/cf-socket.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_typedef __ssize_t ssize_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __socklen_t socklen_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "struct __attribute__((may_alias)) sockaddr_storage;"
c_struct sockaddr_storage {
  sa_family_t ss_family;
  char __ss_padding[118];
  unsigned long __ss_align;
};

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
  MSG_TRYHARD = 4,
  MSG_CTRUNC = 8,
  MSG_PROXY = 16,
  MSG_TRUNC = 32,
  MSG_DONTWAIT = 64,
  MSG_EOR = 128,
  MSG_WAITALL = 256,
  MSG_FIN = 512,
  MSG_SYN = 1024,
  MSG_CONFIRM = 2048,
  MSG_RST = 4096,
  MSG_ERRQUEUE = 8192,
  MSG_NOSIGNAL = 16384,
  MSG_MORE = 32768,
  MSG_WAITFORONE = 65536,
  MSG_BATCH = 262144,
  MSG_SOCK_DEVMEM = 33554432,
  MSG_ZEROCOPY = 67108864,
  MSG_FASTOPEN = 536870912,
  MSG_CMSG_CLOEXEC = 1073741824
};

c_typedef union {
  struct sockaddr * restrict __sockaddr__;
  struct sockaddr_at * restrict __sockaddr_at__;
  struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  struct sockaddr_dl * restrict __sockaddr_dl__;
  struct sockaddr_eon * restrict __sockaddr_eon__;
  struct sockaddr_in * restrict __sockaddr_in__;
  struct sockaddr_in6 * restrict __sockaddr_in6__;
  struct sockaddr_inarp * restrict __sockaddr_inarp__;
  struct sockaddr_ipx * restrict __sockaddr_ipx__;
  struct sockaddr_iso * restrict __sockaddr_iso__;
  struct sockaddr_ns * restrict __sockaddr_ns__;
  struct sockaddr_un * restrict __sockaddr_un__;
  struct sockaddr_x25 * restrict __sockaddr_x25__;
} __SOCKADDR_ARG;

c_typedef union {
  const struct sockaddr * restrict __sockaddr__;
  const struct sockaddr_at * restrict __sockaddr_at__;
  const struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  const struct sockaddr_dl * restrict __sockaddr_dl__;
  const struct sockaddr_eon * restrict __sockaddr_eon__;
  const struct sockaddr_in * restrict __sockaddr_in__;
  const struct sockaddr_in6 * restrict __sockaddr_in6__;
  const struct sockaddr_inarp * restrict __sockaddr_inarp__;
  const struct sockaddr_ipx * restrict __sockaddr_ipx__;
  const struct sockaddr_iso * restrict __sockaddr_iso__;
  const struct sockaddr_ns * restrict __sockaddr_ns__;
  const struct sockaddr_un * restrict __sockaddr_un__;
  const struct sockaddr_x25 * restrict __sockaddr_x25__;
} __CONST_SOCKADDR_ARG;

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_pp "extern int bind(int, __CONST_SOCKADDR_ARG, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getsockname(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getpeername(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

c_proto extern ssize_t recv(int __fd, void * __buf, size_t __n, int __flags);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_proto extern int accept4(int __fd, __SOCKADDR_ARG __addr, socklen_t * __addr_len, int __flags);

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

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto extern int close(int __fd);

c_typedef unsigned int curl_bit;

c_proto int curlx_sltosi(long slnum);

c_proto _Bool curlx_sztouz(ssize_t sznum, size_t * puznum);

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

c_enum {
  IPPROTO_IP = 0,
  IPPROTO_ICMP = 1,
  IPPROTO_IGMP = 2,
  IPPROTO_IPIP = 4,
  IPPROTO_TCP = 6,
  IPPROTO_EGP = 8,
  IPPROTO_PUP = 12,
  IPPROTO_UDP = 17,
  IPPROTO_IDP = 22,
  IPPROTO_TP = 29,
  IPPROTO_DCCP = 33,
  IPPROTO_IPV6 = 41,
  IPPROTO_RSVP = 46,
  IPPROTO_GRE = 47,
  IPPROTO_ESP = 50,
  IPPROTO_AH = 51,
  IPPROTO_MTP = 92,
  IPPROTO_BEETPH = 94,
  IPPROTO_ENCAP = 98,
  IPPROTO_PIM = 103,
  IPPROTO_COMP = 108,
  IPPROTO_L2TP = 115,
  IPPROTO_SCTP = 132,
  IPPROTO_UDPLITE = 136,
  IPPROTO_MPLS = 137,
  IPPROTO_ETHERNET = 143,
  IPPROTO_RAW = 255,
  IPPROTO_SMC = 256,
  IPPROTO_MPTCP = 262,
  IPPROTO_MAX
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_struct ifaddrs {
  struct ifaddrs * ifa_next;
  char * ifa_name;
  unsigned int ifa_flags;
  struct sockaddr * ifa_addr;
  struct sockaddr * ifa_netmask;
  union {
    struct sockaddr * ifu_broadaddr;
    struct sockaddr * ifu_dstaddr;
  } ifa_ifu;
  void * ifa_data;
};

c_pp "extern int getifaddrs(struct ifaddrs **) __attribute__((nothrow));"
c_proto extern int getifaddrs(struct ifaddrs * * __ifap);

c_pp "extern void freeifaddrs(struct ifaddrs *) __attribute__((nothrow));"
c_proto extern void freeifaddrs(struct ifaddrs * __ifa);

c_enum {
  IFF_UP = 1,
  IFF_BROADCAST = 2,
  IFF_DEBUG = 4,
  IFF_LOOPBACK = 8,
  IFF_POINTOPOINT = 16,
  IFF_NOTRAILERS = 32,
  IFF_RUNNING = 64,
  IFF_NOARP = 128,
  IFF_PROMISC = 256,
  IFF_ALLMULTI = 512,
  IFF_MASTER = 1024,
  IFF_SLAVE = 2048,
  IFF_MULTICAST = 4096,
  IFF_PORTSEL = 8192,
  IFF_AUTOMEDIA = 16384,
  IFF_DYNAMIC = 32768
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

c_fwd struct Curl_dns_entry;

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

c_proto _Bool Curl_cf_def_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data);

c_proto CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx);

c_proto void Curl_cfchain_reset(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto void Curl_cfchain_add(struct Curl_cfchain * chain, struct Curl_cfilter * cf);

c_proto int Curl_socktype_for_transport(uint8_t transport);

c_proto int Curl_protocol_for_transport(uint8_t transport);

c_fwd struct Curl_sockaddr_ex;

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

c_fwd struct Curl_dns_entry;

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

c_fwd struct Curl_dns_entry;

c_proto void Curl_printable_address(const struct Curl_addrinfo * ai, char * buf, size_t bufsize);

c_proto CURLcode Curl_resolv_blocking(struct Curl_easy * data, uint8_t dns_queries, const char * hostname, uint16_t port, uint8_t transport, struct Curl_dns_entry * * pdns);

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

c_struct Curl_dns_entry {
  struct Curl_addrinfo * addr;
  struct curltime added;
  uint32_t refcount;
  uint16_t hostlen;
  uint16_t port;
  char type;
  uint8_t dns_queries;
  uint8_t dns_responses;
  curl_bit permanent : 1;
  char hostname[1];
};

c_proto void Curl_dns_entry_unlink(struct Curl_easy * data, struct Curl_dns_entry * * pdns);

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

c_fwd struct Curl_sockaddr_ex;

c_fwd struct ip_quadruple;

c_proto CURLcode Curl_parse_interface(const char * input, char * * dev, char * * iface, char * * host);

c_proto CURLcode Curl_socket_addr_from_ai(struct Curl_sockaddr_ex * addr, const struct Curl_addrinfo * ai, uint8_t transport);

c_proto CURLcode Curl_socket_open(struct Curl_easy * data, const struct Curl_addrinfo * ai, struct Curl_sockaddr_ex * addr, uint8_t transport, curl_socket_t * sockfd);

c_proto int Curl_socket_close(struct Curl_easy * data, struct connectdata * conn, curl_socket_t sock);

c_proto CURLcode Curl_cf_tcp_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport);

c_proto CURLcode Curl_cf_udp_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport);

c_proto CURLcode Curl_cf_unix_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport);

c_proto CURLcode Curl_conn_tcp_listen_set(struct Curl_easy * data, struct Curl_cfchain * chain, curl_socket_t * s);

c_proto _Bool Curl_cfchain_is_tcp_listen(struct Curl_cfchain * chain);

c_proto CURLcode Curl_cf_socket_peek(struct Curl_cfilter * cf, struct Curl_easy * data, curl_socket_t * psock, const struct Curl_sockaddr_ex * * paddr, struct ip_quadruple * pip);

c_global extern struct Curl_cftype Curl_cft_tcp;

c_global extern struct Curl_cftype Curl_cft_udp;

c_global extern struct Curl_cftype Curl_cft_unix;

c_global extern struct Curl_cftype Curl_cft_tcp_accept;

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

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto unsigned int Curl_ipv6_scope(const struct sockaddr * sa);

c_typedef enum { IF2IP_NOT_FOUND = 0, IF2IP_AF_NOT_SUPPORTED = 1, IF2IP_FOUND = 2 } if2ip_result_t;

c_proto if2ip_result_t Curl_if2ip(int af, unsigned int remote_scope, unsigned int local_scope_id, const char * interf, char * buf, size_t buf_size);

c_proto timediff_t Curl_timeleft_ms(struct Curl_easy * data);

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto int Curl_socket_check(curl_socket_t readfd, curl_socket_t writefd, timediff_t timeout_ms);

c_proto int Curl_poll(struct pollfd * ufds, unsigned int nfds, timediff_t timeout_ms);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_proto void Curl_multi_will_close(struct Curl_easy * data, curl_socket_t s);

c_proto CURLcode curlx_inet_ntop(int af, const void * src, char * buf, size_t size);

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsTimeWas(struct Curl_easy * data, timerid timer, struct curltime timestamp);

c_struct Curl_sockaddr_storage {
  union {
    struct sockaddr sa;
    struct sockaddr_in sa_in;
    struct sockaddr_in6 sa_in6;
    struct sockaddr_storage sa_stor;
  } buffer;
};

c_struct Curl_sockaddr_ex {
  int family;
  int socktype;
  int protocol;
  unsigned int addrlen;
  union {
    struct sockaddr sa;
    struct Curl_sockaddr_storage buf;
  } addr;
};

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto int curlx_nonblock(curl_socket_t sockfd, int nonblock);

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_proto const char * curlx_strerror(int err, char * buf, size_t buflen);

c_proto static CURLcode sockaddr2string(struct sockaddr * sa, curl_socklen_t salen, char * addr, uint16_t * port);

c_fn static CURLcode sockaddr2string(struct sockaddr * sa, curl_socklen_t salen, char * addr, uint16_t * port) {
  CURLcode result;
  struct sockaddr_in * si = ((void *)0);
  struct sockaddr_in6 * si6 = ((void *)0);
  struct sockaddr_un * su = ((void *)0);
  switch (sa->sa_family) {
  case 2:
    si = (struct sockaddr_in *)(void *)sa;
  result = curlx_inet_ntop(sa->sa_family, &si->sin_addr, addr, (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))));
  if (!result) {
    *port = __bswap_16(si->sin_port);
    return result;
  }
  break;
  case 10:
    si6 = (struct sockaddr_in6 *)(void *)sa;
  result = curlx_inet_ntop(sa->sa_family, &si6->sin6_addr, addr, (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))));
  if (!result) {
    *port = __bswap_16(si6->sin6_port);
    return result;
  }
  break;
  case 1:
    if (salen > (curl_socklen_t)(sizeof(sa_family_t))) {
      su = (struct sockaddr_un *)sa;
      curl_msnprintf(addr, (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255"))), "%s", su->sun_path);
    } else
      addr[0] = 0;
  *port = 0;
  return CURLE_OK;
  default:
    result = CURLE_UNSUPPORTED_PROTOCOL;
  break;
  }
  addr[0] = '\x00';
  *port = 0;
  return result;
}

c_fn static void tcpnodelay(struct Curl_cfilter * cf, struct Curl_easy * data, curl_socket_t sockfd) {
  curl_socklen_t onoff = (curl_socklen_t)1;
  int level = IPPROTO_TCP;
  char buffer[256];
  if (setsockopt(sockfd, level, 1, (void *)&onoff, (sizeof((onoff)))) < 0)
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "Could not set TCP_NODELAY: %s", curlx_strerror((*__errno_location()), buffer, (sizeof((buffer)))));
    } while (0);
}

c_fn static void tcpkeepalive(struct Curl_cfilter * cf, struct Curl_easy * data, curl_socket_t sockfd) {
  int optval = data->set.tcp_keepalive ? 1 : 0;
  if (setsockopt(sockfd, 1, 9, (void *)&optval, (sizeof((optval)))) < 0) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "Failed to set SO_KEEPALIVE on fd %d: errno %d", sockfd, (*__errno_location()));
    } while (0);
  } else {
    optval = curlx_sltosi(data->set.tcp_keepidle);
    ;
    if (setsockopt(sockfd, IPPROTO_TCP, 4, (void *)&optval, (sizeof((optval)))) < 0) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "Failed to set TCP_KEEPIDLE on fd %d: errno %d", sockfd, (*__errno_location()));
      } while (0);
    }
    optval = curlx_sltosi(data->set.tcp_keepintvl);
    ;
    if (setsockopt(sockfd, IPPROTO_TCP, 5, (void *)&optval, (sizeof((optval)))) < 0) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "Failed to set TCP_KEEPINTVL on fd %d: errno %d", sockfd, (*__errno_location()));
      } while (0);
    }
    optval = curlx_sltosi(data->set.tcp_keepcnt);
    if (setsockopt(sockfd, IPPROTO_TCP, 6, (void *)&optval, (sizeof((optval)))) < 0) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "Failed to set TCP_KEEPCNT on fd %d: errno %d", sockfd, (*__errno_location()));
      } while (0);
    }
  }
}

c_fn CURLcode Curl_socket_addr_from_ai(struct Curl_sockaddr_ex * addr, const struct Curl_addrinfo * ai, uint8_t transport) {
  addr->family = ai->ai_family;
  addr->socktype = Curl_socktype_for_transport(transport);
  addr->protocol = Curl_protocol_for_transport(transport);
  addr->addrlen = (unsigned int)ai->ai_addrlen;
  do {
  } while (0);
  if (addr->addrlen > (sizeof((addr->addr.buf))))
    return CURLE_TOO_LARGE;
  memcpy(&addr->addr.buf, ai->ai_addr, addr->addrlen);
  return CURLE_OK;
}

c_fn static uint32_t get_scope_id(struct Curl_easy * data, struct sockaddr_in6 * sa6) {
  uint32_t scope_id = 0;
  if (data->conn->scope_id)
    return data->conn->scope_id;
  scope_id = sa6->sin6_scope_id;
  if (!scope_id && (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&sa6->sin6_addr); (__a->__in6_u.__u6_addr32[0] & __bswap_32(4290772992U)) == __bswap_32(4269801472U); }))) {
    struct ifaddrs * ifa;
    struct ifaddrs * ifa_list;
    if (getifaddrs(&ifa_list) == 0) {
      for (ifa = ifa_list; ifa; ifa = ifa->ifa_next) {
        if (ifa->ifa_addr && ifa->ifa_addr->sa_family == 10 && (ifa->ifa_flags & IFF_UP) && !(ifa->ifa_flags & IFF_LOOPBACK)) {
          struct sockaddr_in6 * s6 = (void *)ifa->ifa_addr;
          if ((__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&s6->sin6_addr); (__a->__in6_u.__u6_addr32[0] & __bswap_32(4290772992U)) == __bswap_32(4269801472U); })) && s6->sin6_scope_id) {
            scope_id = s6->sin6_scope_id;
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "determined scope_id=%lu for link-local address from local interface", (unsigned long)scope_id);
            } while (0);
            break;
          }
        }
      }
      freeifaddrs(ifa_list);
    }
  }
  return scope_id;
}

c_fn static CURLcode socket_open(struct Curl_easy * data, struct Curl_sockaddr_ex * addr, curl_socket_t * sockfd) {
  char errbuf[256];
  addr->socktype |= SOCK_CLOEXEC;
  do {
  } while (0);
  do {
  } while (0);
  if (data->set.fopensocket) {
    struct Curl_mapi_guard guard;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fopensocket);
    *sockfd = data->set.fopensocket(data->set.opensocket_client, CURLSOCKTYPE_IPCXN, (struct curl_sockaddr *)addr);
    Curl_cbapi_leave(&guard);
  } else {
    *sockfd = socket(addr->family, addr->socktype, addr->protocol);
    if ((*sockfd == (-1)) && ((*__errno_location()) == 12))
      return CURLE_OUT_OF_MEMORY;
  }
  if (*sockfd == (-1)) {
    Curl_failf(data, "failed to open socket: %s", curlx_strerror((*__errno_location()), errbuf, (sizeof((errbuf)))));
    return CURLE_COULDNT_CONNECT;
  }
  if (addr->family == 10) {
    struct sockaddr_in6 *const sa6 = (void *)&addr->addr.sa;
    sa6->sin6_scope_id = get_scope_id(data, sa6);
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_socket_open(struct Curl_easy * data, const struct Curl_addrinfo * ai, struct Curl_sockaddr_ex * addr, uint8_t transport, curl_socket_t * sockfd) {
  struct Curl_sockaddr_ex dummy;
  CURLcode result;
  if (!addr)
    addr = &dummy;
  result = Curl_socket_addr_from_ai(addr, ai, transport);
  if (result)
    return result;
  return socket_open(data, addr, sockfd);
}

c_fn static int socket_close(struct Curl_easy * data, struct connectdata * conn, int use_callback, curl_socket_t sock) {
  if (sock == (-1))
    return 0;
  if (use_callback && conn && conn->fclosesocket) {
    struct Curl_mapi_guard guard;
    int rc;
    Curl_multi_will_close(data, sock);
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_closesocket);
    rc = conn->fclosesocket(conn->closesocket_client, sock);
    Curl_cbapi_leave(&guard);
    return rc;
  }
  if (conn)
    Curl_multi_will_close(data, sock);
  close(sock);
  return 0;
}

c_fn int Curl_socket_close(struct Curl_easy * data, struct connectdata * conn, curl_socket_t sock) {
  return socket_close(data, conn, 0, sock);
}

c_fn CURLcode Curl_parse_interface(const char * input, char * * dev, char * * iface, char * * host) {
  static const char if_prefix[4] = "if!";
  static const char host_prefix[6] = "host!";
  static const char if_host_prefix[8] = "ifhost!";
  size_t len;
  len = strlen(input);
  if (len > 512)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (dev)
    *dev = ((void *)0);
  if (iface)
    *iface = ((void *)0);
  if (host)
    *host = ((void *)0);
  if (!strncmp(if_prefix, input, strlen(if_prefix))) {
    input += strlen(if_prefix);
    if (!*input)
      return CURLE_BAD_FUNCTION_ARGUMENT;
    if (iface) {
      *iface = curlx_memdup0(input, len - strlen(if_prefix));
      return *iface ? CURLE_OK : CURLE_OUT_OF_MEMORY;
    }
    return CURLE_OK;
  } else
    if (!strncmp(host_prefix, input, strlen(host_prefix))) {
      input += strlen(host_prefix);
      if (!*input)
        return CURLE_BAD_FUNCTION_ARGUMENT;
      if (host) {
        *host = curlx_memdup0(input, len - strlen(host_prefix));
        return *host ? CURLE_OK : CURLE_OUT_OF_MEMORY;
      }
      return CURLE_OK;
    } else
      if (!strncmp(if_host_prefix, input, strlen(if_host_prefix))) {
        const char * host_part;
        input += strlen(if_host_prefix);
        len -= strlen(if_host_prefix);
        host_part = (const void *)(memchr(input, '!', len));
        if (!host_part || !*(host_part + 1))
          return CURLE_BAD_FUNCTION_ARGUMENT;
        if (iface) {
          *iface = curlx_memdup0(input, host_part - input);
          if (!*iface)
            return CURLE_OUT_OF_MEMORY;
        }
        ++host_part;
        if (host) {
          *host = curlx_memdup0(host_part, len - (host_part - input));
          if (!*host) {
            if (iface)
              do {
                Curl_cfree(*iface);
                (*iface) = ((void *)0);
              } while (0);
            return CURLE_OUT_OF_MEMORY;
          }
        }
        return CURLE_OK;
      }
  if (!*input)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (dev) {
    *dev = curlx_memdup0(input, len);
    return *dev ? CURLE_OK : CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn static CURLcode bindlocal(struct Curl_easy * data, struct connectdata * conn, curl_socket_t sockfd, int af, unsigned int scope, uint8_t transport) {
  struct Curl_sockaddr_storage sa;
  struct sockaddr * sock = (struct sockaddr *)&sa;
  curl_socklen_t sizeof_sa = 0;
  struct sockaddr_in * si4 = (struct sockaddr_in *)&sa;
  struct sockaddr_in6 * si6 = (struct sockaddr_in6 *)&sa;
  struct Curl_dns_entry * h = ((void *)0);
  unsigned short port = data->set.localport;
  int portnum = data->set.localportrange;
  char * dev_in = ((void *)0);
  char * iface_in = ((void *)0);
  char * host_in = ((void *)0);
  const char * iface = ((void *)0);
  const char * host = ((void *)0);
  int sockerr;
  int on = 1;
  CURLcode result = CURLE_OK;
  if (conn->interface_opts) {
    result = Curl_parse_interface(conn->interface_opts, &dev_in, &iface_in, &host_in);
    if (result)
      goto out;
    iface = iface_in ? iface_in : dev_in;
    host = host_in ? host_in : dev_in;
  }
  if (!iface && !host && !port)
    goto out;
  if (iface && (strlen(iface) >= 255)) {
    result = CURLE_BAD_FUNCTION_ARGUMENT;
    goto out;
  }
  memset(&sa, 0, (sizeof(struct Curl_sockaddr_storage)));
  if (iface || host) {
    char myhost[256] = "";
    int done = 0;
    if2ip_result_t if2ip_result = IF2IP_NOT_FOUND;
    if (iface && setsockopt(sockfd, 1, 25, iface, (curl_socklen_t)strlen(iface) + 1) == 0 && !host_in) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "socket successfully bound to interface '%s'", iface);
      } while (0);
      result = CURLE_OK;
      goto out;
    }
    if (!host_in) {
      if2ip_result = Curl_if2ip(af, scope, conn->scope_id, iface, myhost, (sizeof((myhost))));
    }
    switch (if2ip_result) {
    case IF2IP_NOT_FOUND:
      if (iface_in && !host_in) {
        char buffer[256];
        data->state.os_errno = sockerr = (*__errno_location());
        Curl_failf(data, "Could not bind to interface '%s' with errno %d: %s", iface, sockerr, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
        result = CURLE_INTERFACE_FAILED;
        goto out;
      }
    break;
    case IF2IP_AF_NOT_SUPPORTED:
      result = CURLE_UNSUPPORTED_PROTOCOL;
    goto out;
    case IF2IP_FOUND:
      host = myhost;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Local Interface %s is ip %s using address family %d", iface, host, af);
    } while (0);
    done = 1;
    break;
    }
    if (!iface_in || host_in) {
      uint8_t dns_queries = (af == 2) ? (1U << 0) : ((1U << 0) | (1U << 1));
      if (af == 10)
        dns_queries = (1U << 1);
      (void)Curl_resolv_blocking(data, dns_queries, host, 80, transport, &h);
      if (h) {
        int h_af = h->addr->ai_family;
        Curl_printable_address(h->addr, myhost, (sizeof((myhost))));
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Name '%s' family %d resolved to '%s' family %d", host, af, myhost, h_af);
        } while (0);
        Curl_dns_entry_unlink(data, &h);
        if (af != h_af) {
          result = CURLE_UNSUPPORTED_PROTOCOL;
          goto out;
        }
        done = 1;
      } else {
        done = -1;
      }
    }
    if (done > 0) {
      if (af == 10) {
        char * scope_ptr = strchr(myhost, '%');
        if (scope_ptr)
          *(scope_ptr++) = '\x00';
        if (curlx_inet_pton(10, myhost, &si6->sin6_addr) > 0) {
          si6->sin6_family = 10;
          si6->sin6_port = __bswap_16(port);
          if (scope_ptr) {
            curl_off_t scope_id;
            if (curlx_str_number((const char * *)((void *)(uintptr_t)(const void *)(&scope_ptr)), &scope_id, (2147483647 * 2U + 1U))) {
              result = CURLE_UNSUPPORTED_PROTOCOL;
              goto out;
            }
            si6->sin6_scope_id = (unsigned int)scope_id;
          }
        }
        sizeof_sa = (sizeof(struct sockaddr_in6));
      } else
        if ((af == 2) && (curlx_inet_pton(2, myhost, &si4->sin_addr) > 0)) {
          si4->sin_family = 2;
          si4->sin_port = __bswap_16(port);
          sizeof_sa = (sizeof(struct sockaddr_in));
        }
    }
    if (done < 1) {
      char buffer[256];
      data->state.errorbuf = 0;
      data->state.os_errno = sockerr = (*__errno_location());
      Curl_failf(data, "Could not bind to '%s' with errno %d: %s", host, sockerr, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
      result = CURLE_INTERFACE_FAILED;
      goto out;
    }
  } else {
    if (af == 10) {
      si6->sin6_family = 10;
      si6->sin6_port = __bswap_16(port);
      sizeof_sa = (sizeof(struct sockaddr_in6));
    } else
      if (af == 2) {
        si4->sin_family = 2;
        si4->sin_port = __bswap_16(port);
        sizeof_sa = (sizeof(struct sockaddr_in));
      }
  }
  (void)setsockopt(sockfd, 0, 24, &on, (sizeof((on))));
  for (; ; ) {
    if (bind(sockfd, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = sock }, sizeof_sa) >= 0) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Local port: %hu", port);
      } while (0);
      conn->bits.bound = 1;
      result = CURLE_OK;
      goto out;
    }
    if (.-portnum > 0) {
      port++;
      if (port == 0)
        break;
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Bind to local port %d failed, trying next", port - 1);
      } while (0);
      if (sock->sa_family == 2)
        si4->sin_port = __bswap_16(port);
      else
        si6->sin6_port = __bswap_16(port);
    } else
      break;
  }
  {
    char buffer[256];
    data->state.os_errno = sockerr = (*__errno_location());
    Curl_failf(data, "bind failed with errno %d: %s", sockerr, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
  }
  result = CURLE_INTERFACE_FAILED;
  out:
  Curl_cfree(dev_in);
  Curl_cfree(iface_in);
  Curl_cfree(host_in);
  return result;
}

c_fn static _Bool verifyconnect(curl_socket_t sockfd, int * psockerr) {
  _Bool rc = 1;
  int sockerr = 0;
  curl_socklen_t errSize = (sizeof((sockerr)));
  if (getsockopt(sockfd, 1, 4, (void *)&sockerr, &errSize))
    sockerr = (*__errno_location());
  if ((sockerr == 0) || (106 == sockerr))
    rc = 1;
  else
    rc = 0;
  if (psockerr)
    *psockerr = sockerr;
  return rc;
}

c_fn static CURLcode socket_connect_result(struct Curl_easy * data, const char * ipaddress, int sockerr) {
  if (sockerr == 115 || ((sockerr) == 11))
    return CURLE_OK;
  {
    char buffer[256];
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Immediate connect fail for %s: %s", ipaddress, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
    } while (0);
    do {
    } while (0);
  }
  data->state.os_errno = sockerr;
  return CURLE_COULDNT_CONNECT;
}

c_struct cf_socket_ctx {
  struct Curl_peer * peer;
  struct Curl_sockaddr_ex addr;
  curl_socket_t sock;
  struct ip_quadruple ip;
  struct curltime started_at;
  struct curltime connected_at;
  struct curltime first_byte_at;
  int sockerr;
  uint8_t transport;
  curl_bit got_first_byte : 1;
  curl_bit listening : 1;
  curl_bit accepted : 1;
  curl_bit sock_connected : 1;
  curl_bit stats_reported : 1;
};

c_fn static CURLcode cf_socket_ctx_init(struct cf_socket_ctx * ctx, struct Curl_peer * peer, struct Curl_sockaddr_ex * addr, uint8_t transport) {
  memset(ctx, 0, (sizeof((*ctx))));
  Curl_peer_link(&ctx->peer, peer);
  ctx->sock = (-1);
  ctx->transport = transport;
  ctx->addr = *addr;
  return CURLE_OK;
}

c_fn static void cf_socket_ctx_free(struct cf_socket_ctx * ctx) {
  if (ctx) {
    Curl_peer_unlink(&ctx->peer);
    Curl_cfree(ctx);
  }
}

c_fn static CURLcode cf_socket_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  if (cf->connected) {
    struct cf_socket_ctx * ctx = cf->ctx;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "cf_socket_shutdown, fd=%d", ctx->sock);
    } while (0);
    if (ctx->sock != (-1) && ctx->transport == 3 && (curlx_nonblock(ctx->sock, 1) >= 0)) {
      unsigned char buf[1024];
      (void)(ssize_t)recv((int)(ctx->sock), (void *)(buf), (size_t)((sizeof((buf)))), (int)(0));
    }
  }
  *done = 1;
  return CURLE_OK;
}

c_fn static void cf_socket_destroy(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "destroy");
  } while (0);
  if (ctx) {
    if (ctx->sock != (-1)) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "cf_socket_close, fd=%d", ctx->sock);
      } while (0);
      if (ctx->sock == cf->chain->sock)
        cf->chain->sock = (-1);
      socket_close(data, (cf)->chain->conn, !ctx->accepted, ctx->sock);
    }
    cf_socket_ctx_free(ctx);
  }
}

c_fn static void set_local_ip(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  ctx->ip.local_ip[0] = 0;
  ctx->ip.local_port = 0;
  if ((ctx->sock != (-1)) && !(data->conn->scheme->protocol & (1L << 11))) {
    struct Curl_sockaddr_storage ssloc;
    curl_socklen_t slen = (sizeof(struct Curl_sockaddr_storage));
    memset(&ssloc, 0, (sizeof((ssloc))));
    if (getsockname(ctx->sock, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&ssloc }, &slen)) {
      char buffer[256];
      int sockerr = (*__errno_location());
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "getsockname() failed with errno %d: %s", sockerr, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
      } while (0);
    } else {
      CURLcode result = sockaddr2string((struct sockaddr *)&ssloc, slen, ctx->ip.local_ip, &ctx->ip.local_port);
      if (result)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "ssloc inet_ntop() failed with %d", (int)result);
        } while (0);
    }
  }
}

c_fn static CURLcode set_remote_ip(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result;
  ctx->ip.transport = ctx->transport;
  result = sockaddr2string(&ctx->addr.addr.sa, (curl_socklen_t)ctx->addr.addrlen, ctx->ip.remote_ip, &ctx->ip.remote_port);
  if (result) {
    ctx->sockerr = 97;
    Curl_failf(data, "curl_sa_addr inet_ntop() failed with %d", (int)result);
    return CURLE_FAILED_INIT;
  }
  return CURLE_OK;
}

c_fn static int cf_socktype(int x) {
  x &= ~SOCK_CLOEXEC;
  x &= ~SOCK_NONBLOCK;
  return x;
}

c_fn static CURLcode cf_socket_open(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  int error = 0;
  _Bool isconnected = 0;
  CURLcode result = CURLE_COULDNT_CONNECT;
  _Bool is_tcp;
  do {
  } while (0);
  ctx->started_at = *Curl_pgrs_now(data);
  if (!data->set.fopensocket)
    ctx->addr.socktype |= SOCK_NONBLOCK;
  result = socket_open(data, &ctx->addr, &ctx->sock);
  if (!data->set.fopensocket)
    ctx->addr.socktype &= ~SOCK_NONBLOCK;
  if (result)
    goto out;
  result = set_remote_ip(cf, data);
  if (result)
    goto out;
  if (ctx->addr.family == 10) {
    {
      struct sockaddr_in6 * sa6 = (void *)&ctx->addr.addr.sa;
      if (sa6->sin6_scope_id)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "  Trying [%s]:%d scope_id=%lu...", ctx->ip.remote_ip, ctx->ip.remote_port, (unsigned long)sa6->sin6_scope_id);
        } while (0);
      else
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "  Trying [%s]:%d...", ctx->ip.remote_ip, ctx->ip.remote_port);
        } while (0);
    }
  } else
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "  Trying %s:%d...", ctx->ip.remote_ip, ctx->ip.remote_port);
    } while (0);
  is_tcp = (ctx->addr.family == 2 || ctx->addr.family == 10) && cf_socktype(ctx->addr.socktype) == SOCK_STREAM;
  if (is_tcp) {
    if (data->set.tcp_nodelay)
      tcpnodelay(cf, data, ctx->sock);
    if (data->set.tcp_keepalive)
      tcpkeepalive(cf, data, ctx->sock);
    ;
  }
  if (data->set.fsockopt) {
    struct Curl_mapi_guard guard;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fsockopt);
    error = data->set.fsockopt(data->set.sockopt_client, ctx->sock, CURLSOCKTYPE_IPCXN);
    Curl_cbapi_leave(&guard);
    if (error == 2)
      isconnected = 1;
    else
      if (error) {
        result = CURLE_ABORTED_BY_CALLBACK;
        goto out;
      }
  }
  if (ctx->addr.family == 2 || ctx->addr.family == 10) {
    result = bindlocal(data, (cf)->chain->conn, ctx->sock, ctx->addr.family, Curl_ipv6_scope(&ctx->addr.addr.sa), ctx->transport);
    if (result) {
      if (result == CURLE_UNSUPPORTED_PROTOCOL) {
        result = CURLE_COULDNT_CONNECT;
      }
      goto out;
    }
  }
  if (data->set.fopensocket) {
    error = curlx_nonblock(ctx->sock, 1);
    if (error < 0) {
      result = CURLE_UNSUPPORTED_PROTOCOL;
      ctx->sockerr = (*__errno_location());
      goto out;
    }
  }
  ctx->sock_connected = (cf_socktype(ctx->addr.socktype) != SOCK_DGRAM);
  out:
  if (result) {
    if (ctx->sock != (-1)) {
      socket_close(data, (cf)->chain->conn, 1, ctx->sock);
      ctx->sock = (-1);
    }
  } else {
    cf->chain->sock = ctx->sock;
    cf->chain->ipv6 = (ctx->addr.family == 10);
    if (isconnected) {
      set_local_ip(cf, data);
      ctx->connected_at = *Curl_pgrs_now(data);
      cf->connected = 1;
    }
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "cf_socket_open() -> %d, fd=%d", (int)result, ctx->sock);
  } while (0);
  return result;
}

c_fn static int do_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool is_tcp_fastopen) {
  struct cf_socket_ctx * ctx = cf->ctx;
  int optval = 1;
  int rc = -1;
  (void)data;
  if (is_tcp_fastopen) {
    if (setsockopt(ctx->sock, IPPROTO_TCP, 30, (void *)&optval, (sizeof((optval)))) < 0)
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "Failed to enable TCP Fast Open on fd %d", ctx->sock);
      } while (0);
    rc = connect(ctx->sock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = &ctx->addr.addr.sa }, ctx->addr.addrlen);
  } else {
    rc = connect(ctx->sock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = &ctx->addr.addr.sa }, (curl_socklen_t)ctx->addr.addrlen);
  }
  return rc;
}

c_fn static CURLcode cf_tcp_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result = CURLE_COULDNT_CONNECT;
  int rc = 0;
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  *done = 0;
  if (ctx->sock == (-1)) {
    int sockerr;
    result = cf_socket_open(cf, data);
    if (result)
      goto out;
    if (cf->connected) {
      *done = 1;
      return CURLE_OK;
    }
    rc = do_connect(cf, data, (_Bool)(cf)->chain->conn->bits.tcp_fastopen);
    sockerr = (*__errno_location());
    set_local_ip(cf, data);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "local address %s port %d", ctx->ip.local_ip, ctx->ip.local_port);
    } while (0);
    if (rc == -1) {
      ctx->sockerr = sockerr;
      result = socket_connect_result(data, ctx->ip.remote_ip, sockerr);
      goto out;
    }
  }
  rc = Curl_socket_check((-1), ctx->sock, 0);
  if (rc == 0) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "not connected yet on fd=%d", ctx->sock);
    } while (0);
    return CURLE_OK;
  } else
    if (rc == 2 || (cf)->chain->conn->bits.tcp_fastopen) {
      if (verifyconnect(ctx->sock, &ctx->sockerr)) {
        ctx->connected_at = *Curl_pgrs_now(data);
        set_local_ip(cf, data);
        *done = 1;
        cf->connected = 1;
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "connected on fd=%d", ctx->sock);
        } while (0);
        return CURLE_OK;
      }
      result = CURLE_COULDNT_CONNECT;
    } else
      if (rc & 4) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "poll/select error on fd=%d", ctx->sock);
        } while (0);
        (void)verifyconnect(ctx->sock, &ctx->sockerr);
        result = CURLE_COULDNT_CONNECT;
      }
  out:
  if (result) {
    char buffer[256];
    set_local_ip(cf, data);
    if (ctx->sockerr) {
      data->state.os_errno = ctx->sockerr;
      ((*__errno_location()) = (ctx->sockerr));
      curlx_strerror(ctx->sockerr, buffer, (sizeof((buffer))));
    } else {
      curlx_strcopy(buffer, (sizeof((buffer))), "peer closed", ((sizeof(("peer closed"))) - 1));
    }
    if (ctx->sock != (-1)) {
      socket_close(data, (cf)->chain->conn, 1, ctx->sock);
      ctx->sock = (-1);
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "connect to %s port %u from %s port %d failed: %s", ctx->ip.remote_ip, ctx->ip.remote_port, ctx->ip.local_ip, ctx->ip.local_port, curlx_strerror(ctx->sockerr, buffer, (sizeof((buffer)))));
    } while (0);
    *done = 0;
  }
  return result;
}

c_fn static CURLcode cf_socket_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result = CURLE_OK;
  if (ctx->sock != (-1)) {
    if (ctx->listening) {
      result = Curl_pollset_change(data, ps, ctx->sock, 1, 2);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "adjust_pollset, listening, POLLIN fd=%d", ctx->sock);
      } while (0);
    } else
      if (!cf->connected) {
        result = Curl_pollset_change(data, ps, ctx->sock, 2, 1);
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "adjust_pollset, !connected, POLLOUT fd=%d", ctx->sock);
        } while (0);
      } else
        if (cf->chain && cf->chain->parent) {
          result = Curl_pollset_change(data, ps, ctx->sock, 1, 0);
          do {
            if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
              Curl_trc_cf_infof(data, cf, "adjust_pollset, sub-chain, POLLIN fd=%d", ctx->sock);
          } while (0);
        }
  }
  return result;
}

c_fn static CURLcode cf_socket_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten) {
  struct cf_socket_ctx * ctx = cf->ctx;
  curl_socket_t fdsave;
  ssize_t rv;
  CURLcode result = CURLE_OK;
  size_t orig_len = len;
  (void)eos;
  *pnwritten = 0;
  fdsave = cf->chain->sock;
  cf->chain->sock = ctx->sock;
  rv = (ssize_t)send((int)(ctx->sock), (const void *)(buf), (size_t)(len), (int)(MSG_NOSIGNAL));
  if (!curlx_sztouz(rv, pnwritten)) {
    int sockerr = (*__errno_location());
    if (((sockerr) == 11) || (sockerr == 4) || (sockerr == 115)) {
      result = CURLE_AGAIN;
    } else {
      char buffer[256];
      Curl_failf(data, "Send failure: %s", curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
      data->state.os_errno = sockerr;
      result = CURLE_SEND_ERROR;
    }
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "send(len=%zu) -> %d, %zu", orig_len, (int)result, *pnwritten);
  } while (0);
  cf->chain->sock = fdsave;
  return result;
}

c_fn static CURLcode cf_socket_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result = CURLE_OK;
  ssize_t rv;
  *pnread = 0;
  rv = (ssize_t)recv((int)(ctx->sock), (void *)(buf), (size_t)(len), (int)(0));
  if (!curlx_sztouz(rv, pnread)) {
    int sockerr = (*__errno_location());
    if (((sockerr) == 11) || (sockerr == 4)) {
      result = CURLE_AGAIN;
    } else {
      char buffer[256];
      Curl_failf(data, "Recv failure: %s", curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
      data->state.os_errno = sockerr;
      result = CURLE_RECV_ERROR;
    }
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "recv(len=%zu) -> %d, %zu", len, (int)result, *pnread);
  } while (0);
  if (!result && !ctx->got_first_byte) {
    ctx->first_byte_at = *Curl_pgrs_now(data);
    ctx->got_first_byte = 1;
  }
  return result;
}

c_fn static void cf_socket_update_data(struct Curl_cfilter * cf, struct Curl_easy * data) {
  if (cf->connected && (_Bool)(cf)->chain->primary) {
    struct cf_socket_ctx * ctx = cf->ctx;
    data->info.primary = ctx->ip;
  }
}

c_fn static CURLcode cf_socket_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2) {
  struct cf_socket_ctx * ctx = cf->ctx;
  (void)arg1;
  (void)arg2;
  switch (event) {
  case (256 + 0):
  case 4:
    cf_socket_update_data(cf, data);
  break;
  case (256 + 1):
    ctx->sock = (-1);
  break;
  case (256 + 3):
    if (cf->connected && !ctx->stats_reported) {
      struct curltime * ts = ((void *)0);
      switch (ctx->transport) {
      case 4:
      case 5:
        if (ctx->got_first_byte)
          ts = &ctx->first_byte_at;
      break;
      default:
        ts = &ctx->connected_at;
      break;
      }
      if (ts) {
        Curl_pgrsTimeWas(data, TIMER_CONNECT, *ts);
        ctx->stats_reported = 1;
      }
    }
  }
  return CURLE_OK;
}

c_fn static _Bool cf_socket_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending) {
  struct cf_socket_ctx * ctx = cf->ctx;
  struct pollfd pfd[1];
  int r;
  *input_pending = 0;
  if (!ctx || ctx->sock == (-1))
    return 0;
  pfd[0].fd = ctx->sock;
  pfd[0].events = 64 | 1 | 128 | 2;
  pfd[0].revents = 0;
  r = Curl_poll(pfd, 1, 0);
  if (r < 0) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "is_alive: poll error, assume dead");
    } while (0);
    return 0;
  } else
    if (r == 0) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "is_alive: poll timeout, assume alive");
      } while (0);
      return 1;
    } else
      if (pfd[0].revents & (8 | 16 | 2 | 32)) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf, "is_alive: err/hup/etc events, assume dead");
        } while (0);
        return 0;
      }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "is_alive: valid events, looks alive");
  } while (0);
  *input_pending = 1;
  return 1;
}

c_fn static CURLcode cf_socket_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2) {
  struct cf_socket_ctx * ctx = cf->ctx;
  switch (query) {
  case 14:
    do {
    } while (0);
  *pres1 = ctx->transport;
  return CURLE_OK;
  case 10:
    do {
    } while (0);
  *((const struct Curl_sockaddr_ex * *)pres2) = cf->connected ? &ctx->addr : ((void *)0);
  return CURLE_OK;
  case 2:
    if (ctx->got_first_byte) {
      timediff_t ms = curlx_ptimediff_ms(&ctx->first_byte_at, &ctx->started_at);
      *pres1 = (ms < 2147483647) ? (int)ms : 2147483647;
    } else
      *pres1 = -1;
  return CURLE_OK;
  case 8:
    *pres1 = (ctx->addr.family == 10);
  *(struct ip_quadruple *)pres2 = ctx->ip;
  return CURLE_OK;
  case 16:
    if (cf->cft != &Curl_cft_udp)
      *pres1 = cf->connected;
    else
      *pres1 = ctx->got_first_byte;
  return CURLE_OK;
  default:
    break;
  }
  return cf->next ? cf->next->cft->query(cf->next, data, query, pres1, pres2) : CURLE_UNKNOWN_OPTION;
}

c_global struct Curl_cftype Curl_cft_tcp = {
  "TCP", (1 << 0), 0, cf_socket_destroy, cf_tcp_connect, cf_socket_shutdown, cf_socket_adjust_pollset, Curl_cf_def_data_pending,
  cf_socket_send, cf_socket_recv, cf_socket_cntrl, cf_socket_conn_is_alive, Curl_cf_def_conn_keep_alive, cf_socket_query
};

c_fn CURLcode Curl_cf_tcp_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport) {
  struct cf_socket_ctx * ctx = ((void *)0);
  struct Curl_cfilter * cf = ((void *)0);
  CURLcode result;
  (void)data;
  (void)origin;
  (void)tunnel_peer;
  (void)tunnel_transport;
  do {
  } while (0);
  if (!addr) {
    result = CURLE_BAD_FUNCTION_ARGUMENT;
    goto out;
  }
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = cf_socket_ctx_init(ctx, peer, addr, transport_peer);
  if (result)
    goto out;
  result = Curl_cf_create(&chain->cf, &Curl_cft_tcp, ctx);
  if (!result)
    chain->cf->chain = chain;
  out:
  if (result) {
    do {
      Curl_cfree(cf);
      (cf) = ((void *)0);
    } while (0);
    cf_socket_ctx_free(ctx);
  }
  return result;
}

c_fn static void linux_quic_mtu(struct cf_socket_ctx * ctx) {
  int val;
  switch (ctx->addr.family) {
  case 2:
    val = 2;
  (void)setsockopt(ctx->sock, IPPROTO_IP, 10, &val, (sizeof((val))));
  break;
  case 10:
    val = 2;
  (void)setsockopt(ctx->sock, IPPROTO_IPV6, 23, &val, (sizeof((val))));
  break;
  }
}

c_fn static void linux_quic_ecn(struct cf_socket_ctx * ctx) {
  unsigned int tos = 1;
  switch (ctx->addr.family) {
  case 2:
    (void)setsockopt(ctx->sock, IPPROTO_IP, 13, &tos, (sizeof((tos))));
  break;
  case 10:
    (void)setsockopt(ctx->sock, IPPROTO_IPV6, 66, &tos, (sizeof((tos))));
  break;
  }
}

c_fn static CURLcode cf_udp_setup_quic(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  int rc;
  do {
  } while (0);
  rc = connect(ctx->sock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = &ctx->addr.addr.sa }, (curl_socklen_t)ctx->addr.addrlen);
  if (rc == -1) {
    return socket_connect_result(data, ctx->ip.remote_ip, (*__errno_location()));
  }
  ctx->sock_connected = 1;
  set_local_ip(cf, data);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "%s socket %d connected: [%s:%d] -> [%s:%d]", (ctx->transport == 5) ? "QUIC" : "UDP", ctx->sock, ctx->ip.local_ip, ctx->ip.local_port, ctx->ip.remote_ip, ctx->ip.remote_port);
  } while (0);
  linux_quic_ecn(ctx);
  linux_quic_mtu(ctx);
  ;
  ;
  return CURLE_OK;
}

c_fn static CURLcode cf_udp_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result = CURLE_COULDNT_CONNECT;
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  *done = 0;
  if (ctx->sock == (-1)) {
    result = cf_socket_open(cf, data);
    if (result) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "cf_udp_connect(), open failed -> %d", (int)result);
      } while (0);
      goto out;
    }
    if (ctx->transport == 5) {
      result = cf_udp_setup_quic(cf, data);
      if (result)
        goto out;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "cf_udp_connect(), opened socket=%d (%s:%d)", ctx->sock, ctx->ip.local_ip, ctx->ip.local_port);
      } while (0);
    }
    *done = 1;
    cf->connected = 1;
  }
  out:
  return result;
}

c_global struct Curl_cftype Curl_cft_udp = {
  "UDP", (1 << 0), 0, cf_socket_destroy, cf_udp_connect, cf_socket_shutdown, cf_socket_adjust_pollset, Curl_cf_def_data_pending,
  cf_socket_send, cf_socket_recv, cf_socket_cntrl, cf_socket_conn_is_alive, Curl_cf_def_conn_keep_alive, cf_socket_query
};

c_fn CURLcode Curl_cf_udp_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport) {
  struct cf_socket_ctx * ctx = ((void *)0);
  struct Curl_cfilter * cf = ((void *)0);
  CURLcode result;
  (void)data;
  (void)origin;
  (void)tunnel_peer;
  (void)tunnel_transport;
  do {
  } while (0);
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = cf_socket_ctx_init(ctx, peer, addr, transport_peer);
  if (result)
    goto out;
  result = Curl_cf_create(&cf, &Curl_cft_udp, ctx);
  out:
  Curl_cfchain_add(chain, cf);
  if (result) {
    do {
      Curl_cfree(cf);
      (cf) = ((void *)0);
    } while (0);
    cf_socket_ctx_free(ctx);
  }
  return result;
}

c_global struct Curl_cftype Curl_cft_unix = {
  "UNIX", (1 << 0), 0, cf_socket_destroy, cf_tcp_connect, cf_socket_shutdown, cf_socket_adjust_pollset, Curl_cf_def_data_pending,
  cf_socket_send, cf_socket_recv, cf_socket_cntrl, cf_socket_conn_is_alive, Curl_cf_def_conn_keep_alive, cf_socket_query
};

c_fn CURLcode Curl_cf_unix_create(struct Curl_cfchain * chain, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_sockaddr_ex * addr, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport) {
  struct cf_socket_ctx * ctx = ((void *)0);
  struct Curl_cfilter * cf = ((void *)0);
  CURLcode result;
  (void)data;
  (void)origin;
  (void)tunnel_peer;
  (void)tunnel_transport;
  do {
  } while (0);
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = cf_socket_ctx_init(ctx, peer, addr, transport_peer);
  if (result)
    goto out;
  result = Curl_cf_create(&cf, &Curl_cft_unix, ctx);
  if (result)
    goto out;
  Curl_cfchain_add(chain, cf);
  cf = ((void *)0);
  ctx = ((void *)0);
  out:
  if (cf)
    do {
      Curl_cfree(cf);
      (cf) = ((void *)0);
    } while (0);
  if (ctx)
    cf_socket_ctx_free(ctx);
  return result;
}

c_fn static timediff_t cf_tcp_accept_timeleft(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  timediff_t timeout_ms = 60000;
  timediff_t other_ms;
  if (data->set.accepttimeout > 0)
    timeout_ms = data->set.accepttimeout;
  other_ms = Curl_timeleft_ms(data);
  if (other_ms && (other_ms < timeout_ms))
    timeout_ms = other_ms;
  else {
    timeout_ms -= curlx_ptimediff_ms(Curl_pgrs_now(data), &ctx->started_at);
    if (!timeout_ms)
      timeout_ms = -1;
  }
  return timeout_ms;
}

c_fn static void cf_tcp_set_accepted_remote_ip(struct Curl_cfilter * cf, struct Curl_easy * data) {
  struct cf_socket_ctx * ctx = cf->ctx;
  CURLcode result;
  struct Curl_sockaddr_storage ssrem;
  curl_socklen_t plen;
  ctx->ip.remote_ip[0] = 0;
  ctx->ip.remote_port = 0;
  plen = (sizeof((ssrem)));
  memset(&ssrem, 0, plen);
  if (getpeername(ctx->sock, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&ssrem }, &plen)) {
    char buffer[256];
    int sockerr = (*__errno_location());
    Curl_failf(data, "getpeername() failed with errno %d: %s", sockerr, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
    return;
  }
  result = sockaddr2string((struct sockaddr *)&ssrem, plen, ctx->ip.remote_ip, &ctx->ip.remote_port);
  if (result) {
    Curl_failf(data, "ssrem inet_ntop() failed with %d", (int)result);
    return;
  }
}

c_fn static CURLcode cf_tcp_accept_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct cf_socket_ctx * ctx = cf->ctx;
  char errbuf[256];
  struct Curl_sockaddr_storage add;
  curl_socklen_t size = (curl_socklen_t)(sizeof((add)));
  curl_socket_t s_accepted = (-1);
  timediff_t timeout_ms;
  int socketstate = 0;
  _Bool incoming = 0;
  (void)data;
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  *done = 0;
  timeout_ms = cf_tcp_accept_timeleft(cf, data);
  if (timeout_ms < 0) {
    Curl_failf(data, "Accept timeout occurred while waiting server connect");
    return CURLE_FTP_ACCEPT_TIMEOUT;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "Checking for incoming on fd=%d ip=%s:%d", ctx->sock, ctx->ip.local_ip, ctx->ip.local_port);
  } while (0);
  socketstate = Curl_socket_check(ctx->sock, (-1), 0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "socket_check -> %x", (unsigned int)socketstate);
  } while (0);
  switch (socketstate) {
  case -1:
    Curl_failf(data, "Error while waiting for server connect");
  return CURLE_FTP_ACCEPT_FAILED;
  default:
    if (socketstate & 1) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Ready to accept data connection from server");
      } while (0);
      incoming = 1;
    }
  break;
  }
  if (!incoming) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "nothing heard from the server yet");
    } while (0);
    return CURLE_OK;
  }
  size = (sizeof((add)));
  s_accepted = accept4(ctx->sock, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&add }, &size, SOCK_NONBLOCK | SOCK_CLOEXEC);
  if (s_accepted == (-1)) {
    Curl_failf(data, "Error accept()ing server connect: %s", curlx_strerror((*__errno_location()), errbuf, (sizeof((errbuf)))));
    return CURLE_FTP_ACCEPT_FAILED;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "Connection accepted from server");
  } while (0);
  ctx->listening = 0;
  ctx->accepted = 1;
  socket_close(data, (cf)->chain->conn, 1, ctx->sock);
  ctx->sock = s_accepted;
  cf->chain->sock = ctx->sock;
  cf_tcp_set_accepted_remote_ip(cf, data);
  set_local_ip(cf, data);
  ctx->connected_at = *Curl_pgrs_now(data);
  cf->connected = 1;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "accepted_set(sock=%d, remote=%s port=%d)", ctx->sock, ctx->ip.remote_ip, ctx->ip.remote_port);
  } while (0);
  if (data->set.fsockopt) {
    struct Curl_mapi_guard guard;
    int error = 0;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fsockopt);
    error = data->set.fsockopt(data->set.sockopt_client, ctx->sock, CURLSOCKTYPE_ACCEPT);
    Curl_cbapi_leave(&guard);
    if (error)
      return CURLE_ABORTED_BY_CALLBACK;
  }
  *done = 1;
  return CURLE_OK;
}

c_global struct Curl_cftype Curl_cft_tcp_accept = {
  "TCP-ACCEPT", (1 << 0), 0, cf_socket_destroy, cf_tcp_accept_connect, cf_socket_shutdown, cf_socket_adjust_pollset, Curl_cf_def_data_pending,
  cf_socket_send, cf_socket_recv, cf_socket_cntrl, cf_socket_conn_is_alive, Curl_cf_def_conn_keep_alive, cf_socket_query
};

c_fn CURLcode Curl_conn_tcp_listen_set(struct Curl_easy * data, struct Curl_cfchain * chain, curl_socket_t * s) {
  CURLcode result;
  struct Curl_cfilter * cf = ((void *)0);
  struct cf_socket_ctx * ctx = ((void *)0);
  Curl_cfchain_reset(chain, data);
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  ctx->transport = 3;
  ctx->sock = *s;
  ctx->listening = 1;
  ctx->accepted = 0;
  result = Curl_cf_create(&cf, &Curl_cft_tcp_accept, ctx);
  if (result)
    goto out;
  Curl_cfchain_add(chain, cf);
  ctx->started_at = *Curl_pgrs_now(data);
  chain->sock = ctx->sock;
  set_local_ip(cf, data);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "set filter for listen socket fd=%d ip=%s:%d", ctx->sock, ctx->ip.local_ip, ctx->ip.local_port);
  } while (0);
  out:
  if (result) {
    do {
      Curl_cfree(cf);
      (cf) = ((void *)0);
    } while (0);
    do {
      Curl_cfree(ctx);
      (ctx) = ((void *)0);
    } while (0);
  }
  return result;
}

c_fn _Bool Curl_cfchain_is_tcp_listen(struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf;
  for (cf = chain->cf; cf; cf = cf->next) {
    if (cf->cft == &Curl_cft_tcp_accept)
      return 1;
  }
  return 0;
}

c_fn static _Bool cf_is_socket(struct Curl_cfilter * cf) {
  return cf && (cf->cft == &Curl_cft_tcp || cf->cft == &Curl_cft_udp || cf->cft == &Curl_cft_unix || cf->cft == &Curl_cft_tcp_accept);
}

c_fn CURLcode Curl_cf_socket_peek(struct Curl_cfilter * cf, struct Curl_easy * data, curl_socket_t * psock, const struct Curl_sockaddr_ex * * paddr, struct ip_quadruple * pip) {
  (void)data;
  if (cf_is_socket(cf) && cf->ctx) {
    struct cf_socket_ctx * ctx = cf->ctx;
    if (psock)
      *psock = ctx->sock;
    if (paddr)
      *paddr = &ctx->addr;
    if (pip)
      *pip = ctx->ip;
    return CURLE_OK;
  }
  return CURLE_FAILED_INIT;
}

c_tu_end sourceTU

end Curl.Lib.CfSocket
