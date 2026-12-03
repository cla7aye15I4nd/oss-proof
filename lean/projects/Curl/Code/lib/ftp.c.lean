import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Ftp

open C99

c_tu_begin sourceTU "lib/ftp.c"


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

c_typedef __int64_t int64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_typedef __socklen_t socklen_t;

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

c_pp "extern int bind(int, __CONST_SOCKADDR_ARG, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getsockname(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_pp "extern int listen(int, int) __attribute__((nothrow));"
c_proto extern int listen(int __fd, int __n);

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

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz(curl_off_t sonum);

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

c_typedef enum { CURLFILETYPE_FILE = 0, CURLFILETYPE_DIRECTORY, CURLFILETYPE_SYMLINK, CURLFILETYPE_DEVICE_BLOCK, CURLFILETYPE_DEVICE_CHAR, CURLFILETYPE_NAMEDPIPE, CURLFILETYPE_SOCKET, CURLFILETYPE_DOOR, CURLFILETYPE_UNKNOWN } curlfiletype;

c_struct curl_fileinfo {
  char * filename;
  curlfiletype filetype;
  time_t time;
  unsigned int perm;
  int uid;
  int gid;
  curl_off_t size;
  long hardlinks;
  struct {
    char * time;
    char * perm;
    char * user;
    char * group;
    char * target;
  } strings;
  unsigned int flags;
  char * b_data;
  size_t b_size;
  size_t b_used;
};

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

c_pp "char * curl_easy_escape(CURL *, const char *, int) __attribute__((visibility(\"default\")));"
c_proto char * curl_easy_escape(CURL * curl, const char * string, int length);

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

c_pp "const char * curl_easy_strerror(CURLcode) __attribute__((visibility(\"default\")));"
c_proto const char * curl_easy_strerror(CURLcode error);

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

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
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

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto CURLcode curlx_gmtime(time_t intime, struct tm * store);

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

c_proto void Curl_node_remove(struct Curl_llist_node * e);

c_proto struct Curl_llist_node * Curl_llist_head(const struct Curl_llist * list);

c_proto size_t Curl_llist_count(const struct Curl_llist * list);

c_proto void * Curl_node_elem(const struct Curl_llist_node * n);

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

c_proto _Bool Curl_cf_def_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending);

c_proto CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx);

c_proto void Curl_conn_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_cfilter * cf_new);

c_proto void Curl_cfchain_init(struct Curl_cfchain * chain, struct connectdata * conn, _Bool primary);

c_proto void Curl_cfchain_cleanup(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto void Curl_cfchain_reset(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto CURLcode Curl_conn_cf_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_conn_cf_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool ignore_result, int event, int arg1, void * arg2);

c_proto _Bool Curl_cfchain_is_connected(struct Curl_cfchain * chain);

c_proto _Bool Curl_cfchain_is_ip_connected(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_is_ssl(struct connectdata * conn);

c_proto _Bool Curl_cfchain_is_ssl(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_is_tunneling(struct connectdata * conn);

c_proto CURLcode Curl_conn_get_ip_info(struct Curl_easy * data, struct connectdata * conn, _Bool * is_ipv6, struct ip_quadruple * ipquad);

c_proto unsigned char Curl_conn_get_transport(struct Curl_easy * data, struct connectdata * conn);

c_proto _Bool Curl_conn_data_pending(struct Curl_easy * data);

c_proto _Bool Curl_cfchain_data_pending(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto _Bool Curl_cfchain_needs_flush(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto struct Curl_cfilter * Curl_conn_get_first_cf(struct connectdata * conn, const struct Curl_cftype * cft);

c_fwd struct Curl_sockaddr_ex;

c_proto const struct Curl_sockaddr_ex * Curl_conn_get_remote_addr(struct Curl_easy * data);

c_proto CURLcode Curl_cfchain_adjust_pollset(struct Curl_easy * data, struct Curl_cfchain * chain, struct easy_pollset * ps);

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

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

c_proto size_t curlx_dyn_len(const struct dynbuf * s);

c_fwd struct connectdata;

c_fwd struct Curl_cwtype;

c_fwd struct Curl_crtype;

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

c_proto int curlx_str_single(const char * * linep, char byte);

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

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

c_proto CURLcode Curl_peer_create(struct Curl_easy * data, const struct Curl_scheme * scheme, const char * hostname, uint16_t port, struct Curl_peer * * ppeer);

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

c_proto const char * Curl_u8_strset_get(struct u8_strset * set, uint8_t id);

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

c_proto uint8_t Curl_resolv_dns_queries(struct Curl_easy * data, uint8_t ip_version);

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

c_global extern const struct Curl_protocol Curl_protocol_ftp;

c_proto _Bool Curl_ftp_conn_matches(struct Curl_easy * data, struct connectdata * conn);

c_enum { FTPFILE_MULTICWD = 1, FTPFILE_NOCWD = 2, FTPFILE_SINGLECWD = 3 };

c_global extern struct Curl_cftype Curl_cft_ftp;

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

c_fwd struct ftp_parselist_data;

c_proto CURLcode Curl_ftp_parselist_geterror(struct ftp_parselist_data * pl_data);

c_proto struct ftp_parselist_data * Curl_ftp_parselist_data_alloc(void);

c_proto void Curl_ftp_parselist_data_free(struct ftp_parselist_data * * parserp);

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

c_proto CURLcode Curl_cshutdn_cfchain_try_once(struct Curl_easy * data, struct Curl_cfchain * chain, _Bool * done);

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

c_proto CURLcode Curl_socket_open(struct Curl_easy * data, const struct Curl_addrinfo * ai, struct Curl_sockaddr_ex * addr, uint8_t transport, curl_socket_t * sockfd);

c_proto int Curl_socket_close(struct Curl_easy * data, struct connectdata * conn, curl_socket_t sock);

c_proto CURLcode Curl_conn_tcp_listen_set(struct Curl_easy * data, struct Curl_cfchain * chain, curl_socket_t * s);

c_proto _Bool Curl_cfchain_is_tcp_listen(struct Curl_cfchain * chain);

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

c_proto CURLcode Curl_cwriter_create(struct Curl_cwriter * * pwriter, struct Curl_easy * data, const struct Curl_cwtype * cwt, Curl_cwriter_phase phase);

c_proto void Curl_cwriter_free(struct Curl_easy * data, struct Curl_cwriter * writer);

c_proto CURLcode Curl_cwriter_add(struct Curl_easy * data, struct Curl_cwriter * writer);

c_proto CURLcode Curl_cwriter_def_init(struct Curl_easy * data, struct Curl_cwriter * writer);

c_proto CURLcode Curl_cwriter_def_flush(struct Curl_easy * data, struct Curl_cwriter * writer, _Bool eos);

c_proto void Curl_cwriter_def_close(struct Curl_easy * data, struct Curl_cwriter * writer);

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

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_ftp;

c_proto void Curl_trc_ftp(struct Curl_easy * data, const char * fmt, ...);

c_proto unsigned int Curl_ipv6_scope(const struct sockaddr * sa);

c_typedef enum { IF2IP_NOT_FOUND = 0, IF2IP_AF_NOT_SUPPORTED = 1, IF2IP_FOUND = 2 } if2ip_result_t;

c_proto if2ip_result_t Curl_if2ip(int af, unsigned int remote_scope, unsigned int local_scope_id, const char * interf, char * buf, size_t buf_size);

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsSetDownloadSize(struct Curl_easy * data, curl_off_t size);

c_proto void Curl_pgrsSetUploadSize(struct Curl_easy * data, curl_off_t size);

c_proto CURLcode Curl_pgrsUpdate(struct Curl_easy * data);

c_proto void Curl_pgrsReset(struct Curl_easy * data);

c_proto void Curl_xfer_setup_nop(struct Curl_easy * data);

c_proto void Curl_xfer_setup_send(struct Curl_easy * data);

c_proto void Curl_xfer_setup_recv(struct Curl_easy * data, curl_off_t recv_size);

c_enum urlreject { REJECT_NADA = 2, REJECT_CTRL, REJECT_ZERO };

c_proto CURLcode Curl_urldecode(const char * string, size_t length, char * * ostring, size_t * olen, enum urlreject ctrl);

c_typedef enum { PPTRANSFER_BODY, PPTRANSFER_INFO, PPTRANSFER_NONE } curl_pp_transfer;

c_typedef_fn CURLcode Curl_pp_send_cb(struct Curl_easy *, void *, char *, size_t, _Bool, size_t *);

c_typedef_fn CURLcode Curl_pp_recv_cb(struct Curl_easy *, void *, char *, size_t, size_t *);

c_typedef_fn CURLcode Curl_pp_poll_cb(struct Curl_easy *, void *, _Bool, _Bool, timediff_t);

c_struct pingpong {
  size_t nread_resp;
  char * sendthis;
  size_t sendleft;
  size_t sendsize;
  struct curltime response;
  struct dynbuf sendbuf;
  struct dynbuf recvbuf;
  size_t overflow;
  size_t nfinal;
  CURLcode (*statemachine)(struct Curl_easy *, struct connectdata *);
  _Bool (*endofresp)(struct Curl_easy *, struct connectdata *, const char *, size_t, int *);
  Curl_pp_send_cb * do_send;
  Curl_pp_recv_cb * do_recv;
  Curl_pp_poll_cb * do_poll;
  void * io_user_data;
  curl_bit initialized : 1;
  curl_bit pending_resp : 1;
};

c_proto void Curl_pp_set_io(struct pingpong * pp, Curl_pp_send_cb * do_send, Curl_pp_recv_cb * do_recv, Curl_pp_poll_cb * do_poll, void * io_user_data);

c_proto CURLcode Curl_pp_statemach(struct Curl_easy * data, struct pingpong * pp, _Bool block);

c_proto void Curl_pp_init(struct pingpong * pp, const struct curltime * pnow);

c_proto timediff_t Curl_pp_state_timeleft_ms(struct Curl_easy * data, struct pingpong * pp);

c_proto CURLcode Curl_pp_sendf(struct Curl_easy * data, struct pingpong * pp, const char * fmt, ...);

c_proto CURLcode Curl_pp_readresp(struct Curl_easy * data, struct pingpong * pp, int * code, size_t * size);

c_proto _Bool Curl_pp_needs_flush(struct Curl_easy * data, struct pingpong * pp);

c_proto CURLcode Curl_pp_flushsend(struct Curl_easy * data, struct pingpong * pp);

c_proto CURLcode Curl_pp_disconnect(struct pingpong * pp);

c_enum {
  FTP_STOP,
  FTP_WAIT220,
  FTP_AUTH,
  FTP_USER,
  FTP_PASS,
  FTP_ACCT,
  FTP_PBSZ,
  FTP_PROT,
  FTP_CCC,
  FTP_PWD,
  FTP_SYST,
  FTP_NAMEFMT,
  FTP_QUOTE,
  FTP_RETR_PREQUOTE,
  FTP_STOR_PREQUOTE,
  FTP_LIST_PREQUOTE,
  FTP_POSTQUOTE,
  FTP_CWD,
  FTP_MKD,
  FTP_MDTM,
  FTP_TYPE,
  FTP_LIST_TYPE,
  FTP_RETR_LIST_TYPE,
  FTP_RETR_TYPE,
  FTP_STOR_TYPE,
  FTP_SIZE,
  FTP_RETR_SIZE,
  FTP_STOR_SIZE,
  FTP_REST,
  FTP_RETR_REST,
  FTP_PORT,
  FTP_PRET,
  FTP_PASV,
  FTP_LIST,
  FTP_RETR,
  FTP_STOR
};

c_typedef unsigned char ftpstate;

c_struct ftp_wc {
  struct ftp_parselist_data * parser;
};

c_struct FTP {
  char * path;
  char * pathalloc;
  curl_pp_transfer transfer;
  curl_off_t downloadsize;
};

c_struct pathcomp {
  int start;
  int len;
};

c_struct cf_ftp_ctx {
  struct pingpong pp;
  struct Curl_cfchain chain_data;
  char * account;
  char * alternative_to_user;
  char * entrypath;
  const char * file;
  char * rawpath;
  struct pathcomp * dirs;
  char * prevpath;
  char transfertype;
  char * server_os;
  curl_off_t known_filesize;
  int count1;
  int count2;
  int count3;
  unsigned short dirdepth;
  unsigned short cwdcount;
  unsigned char state;
  unsigned char use_ssl;
  unsigned char ccc;
  curl_bit ftp_trying_alternative : 1;
  curl_bit dont_check : 1;
  curl_bit cwddone : 1;
  curl_bit cwdfail : 1;
  curl_bit wait_data_conn : 1;
  curl_bit sent_quit : 1;
  curl_bit data_shutdown : 1;
};

c_proto CURLcode Curl_range(struct Curl_easy * data);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto int Curl_timestrcmp(const char * a, const char * b);

c_proto CURLcode Curl_ssl_cfilter_add(struct Curl_easy * data, struct Curl_peer * origin, struct Curl_cfchain * chain);

c_proto CURLcode Curl_ssl_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer);

c_proto CURLcode Curl_ssl_cfilter_remove(struct Curl_easy * data, _Bool send_shutdown);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_proto CURLcode Curl_conn_setup(struct Curl_easy * data, struct connectdata * conn, struct Curl_cfchain * chain, int ssl_mode);

c_proto CURLcode Curl_cfchain_connect(struct Curl_easy * data, struct Curl_cfchain * chain, _Bool blocking, _Bool * done);

c_proto struct Curl_peer * Curl_conn_get_origin(struct connectdata * conn);

c_proto struct Curl_peer * Curl_conn_get_destination(struct connectdata * conn);

c_proto CURLcode curlx_inet_ntop(int af, const void * src, char * buf, size_t size);

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_proto int Curl_socket_check(curl_socket_t readfd, curl_socket_t writefd, timediff_t timeout_ms);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_proto void Curl_pollset_check(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, _Bool * pwant_read, _Bool * pwant_write);

c_global extern const char *const Curl_wkday[7];

c_global extern const char *const Curl_month[12];

c_proto int Curl_getdate_capped(const char * p, time_t * tp);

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

c_proto void Curl_expire(struct Curl_easy * data, timediff_t milli, expire_id eid);

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_meta_get(struct Curl_easy * data, const char * key);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto const char * curlx_strerror(int err, char * buf, size_t buflen);

c_global static const char *const ftp_state_names[36] = {
  "STOP", "WAIT220", "AUTH", "USER", "PASS", "ACCT", "PBSZ", "PROT",
  "CCC", "PWD", "SYST", "NAMEFMT", "QUOTE", "RETR_PREQUOTE", "STOR_PREQUOTE", "LIST_PREQUOTE",
  "POSTQUOTE", "CWD", "MKD", "MDTM", "TYPE", "LIST_TYPE", "RETR_LIST_TYPE", "RETR_TYPE",
  "STOR_TYPE", "SIZE", "RETR_SIZE", "STOR_SIZE", "REST", "RETR_REST", "PORT", "PRET",
  "PASV", "LIST", "RETR", "STOR"
};

c_fn static void ftp_state_low(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, ftpstate newstate) {
  if (ftpc->state != newstate) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] -> [%s]", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"), ftp_state_names[newstate]);
    } while (0);
  }
  ftpc->state = newstate;
}

c_proto static struct cf_ftp_ctx * ftp_get_cf_ctx(struct connectdata * conn);

c_proto static CURLcode ftp_state_mdtm(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp);

c_proto static CURLcode ftp_state_quote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool init, ftpstate instate);

c_proto static CURLcode ftp_nb_type(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool ascii, ftpstate newstate);

c_proto static CURLcode getftpresponse(struct Curl_easy * data, size_t * nreadp, int * ftpcodep);

c_fn static void freedirs(struct cf_ftp_ctx * ftpc) {
  do {
    Curl_cfree(ftpc->dirs);
    (ftpc->dirs) = ((void *)0);
  } while (0);
  ftpc->dirdepth = 0;
  do {
    Curl_cfree(ftpc->rawpath);
    (ftpc->rawpath) = ((void *)0);
  } while (0);
  ftpc->file = ((void *)0);
}

c_fn static size_t numof_slashes(const char * str) {
  const char * slashPos;
  size_t num = 0;
  do {
    slashPos = (const char *)(strchr(str, '/'));
    if (slashPos) {
      ++num;
      str = slashPos + 1;
    }
  } while (slashPos);
  return num;
}

c_fn static CURLcode ftp_parse_url_path(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  const char * slashPos = ((void *)0);
  const char * fileName = ((void *)0);
  CURLcode result = CURLE_OK;
  const char * rawPath = ((void *)0);
  size_t pathLen = 0;
  ftpc->cwdfail = 0;
  if (ftpc->rawpath)
    freedirs(ftpc);
  result = Curl_urldecode(ftp->path, 0, &ftpc->rawpath, &pathLen, REJECT_CTRL);
  if (result) {
    Curl_failf(data, "path contains control characters");
    return result;
  }
  rawPath = ftpc->rawpath;
  switch (data->set.ftp_filemethod) {
  case FTPFILE_NOCWD:
    if ((pathLen > 0) && (rawPath[pathLen - 1] != '/'))
      fileName = rawPath;
  break;
  case FTPFILE_SINGLECWD:
    slashPos = (const char *)(strrchr(rawPath, '/'));
  if (slashPos) {
    size_t dirlen = slashPos - rawPath;
    if (dirlen == 0)
      dirlen = 1;
    ftpc->dirs = Curl_ccalloc(1, (sizeof((ftpc->dirs[0]))));
    if (!ftpc->dirs)
      return CURLE_OUT_OF_MEMORY;
    ftpc->dirs[0].start = 0;
    ftpc->dirs[0].len = (int)dirlen;
    ftpc->dirdepth = 1;
    fileName = slashPos + 1;
  } else
    fileName = rawPath;
  break;
  default:
  case FTPFILE_MULTICWD:
    {
      const char * curPos = rawPath;
      size_t dirAlloc = numof_slashes(rawPath);
      if (dirAlloc >= 1000)
        return CURLE_URL_MALFORMAT;
      if (dirAlloc) {
        ftpc->dirs = Curl_ccalloc(dirAlloc, (sizeof((ftpc->dirs[0]))));
        if (!ftpc->dirs)
          return CURLE_OUT_OF_MEMORY;
        while (dirAlloc.-) {
          const char * spos = (const char *)(strchr(curPos, '/'));
          size_t clen = spos - curPos;
          if (!clen && (ftpc->dirdepth == 0))
            ++clen;
          if (clen) {
            ftpc->dirs[ftpc->dirdepth].start = (int)(curPos - rawPath);
            ftpc->dirs[ftpc->dirdepth].len = (int)clen;
            ftpc->dirdepth++;
          }
          curPos = spos + 1;
        }
      }
      fileName = curPos;
    }
  break;
  }
  if (fileName && *fileName)
    ftpc->file = fileName;
  else
    ftpc->file = ((void *)0);
  if (data->state.upload && !ftpc->file && (ftp->transfer == PPTRANSFER_BODY)) {
    Curl_failf(data, "Uploading to a URL without a filename");
    return CURLE_URL_MALFORMAT;
  }
  ftpc->cwddone = 0;
  if ((data->set.ftp_filemethod == FTPFILE_NOCWD) && (rawPath[0] == '/'))
    ftpc->cwddone = 1;
  else {
    const char * oldPath = data->conn->bits.reuse ? ftpc->prevpath : "";
    if (oldPath) {
      size_t n = pathLen;
      if (data->set.ftp_filemethod == FTPFILE_NOCWD)
        n = 0;
      else
        n -= ftpc->file ? strlen(ftpc->file) : 0;
      if ((strlen(oldPath) == n) && rawPath && !strncmp(rawPath, oldPath, n)) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Request has same path as previous transfer");
        } while (0);
        ftpc->cwddone = 1;
      }
    }
  }
  return CURLE_OK;
}

c_fn static int ftp_need_type(struct cf_ftp_ctx * ftpc, _Bool ascii_wanted) {
  return ftpc->transfertype != (ascii_wanted ? 'A' : 'I');
}

c_fn static void ftp_close_chain_data(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] closing DATA connection", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  Curl_cfchain_reset(&ftpc->chain_data, data);
}

c_struct ftp_cw_lc_ctx {
  struct Curl_cwriter super;
  _Bool newline_pending;
};

c_fn static CURLcode ftp_cw_lc_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t blen) {
  static const char nl = '\x0a';
  struct ftp_cw_lc_ctx * ctx = writer->ctx;
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  if (!ftpc)
    return CURLE_FAILED_INIT;
  if (!(type & (1 << 0)) || ftpc->transfertype != 'A')
    return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (blen)) : CURLE_WRITE_ERROR);
  while (blen) {
    int chunk_type = (type & ~(1 << 7));
    const char * cp;
    size_t chunk_len;
    CURLcode result;
    if (ctx->newline_pending) {
      if (buf[0] != '\x0a') {
        result = ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (chunk_type), (&nl), (1)) : CURLE_WRITE_ERROR);
        if (result)
          return result;
      }
      ctx->newline_pending = 0;
    }
    cp = (const void *)(memchr(buf, '\x0d', blen));
    if (!cp)
      break;
    chunk_len = cp - buf;
    if (chunk_len) {
      result = ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (chunk_type), (buf), (chunk_len)) : CURLE_WRITE_ERROR);
      if (result)
        return result;
    }
    buf = cp + 1;
    blen = blen - chunk_len - 1;
    ctx->newline_pending = 1;
  }
  if (blen) {
    do {
    } while (0);
    return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (blen)) : CURLE_WRITE_ERROR);
  } else
    if (type & (1 << 7)) {
      if (ctx->newline_pending) {
        ctx->newline_pending = 0;
        return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (&nl), (1)) : CURLE_WRITE_ERROR);
      }
      return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (0)) : CURLE_WRITE_ERROR);
    }
  return CURLE_OK;
}

c_global static const struct Curl_cwtype ftp_cw_lc = { "ftp-lineconv", ((void *)0), 0, Curl_cwriter_def_init, ftp_cw_lc_write, Curl_cwriter_def_flush, Curl_cwriter_def_close, (sizeof(struct ftp_cw_lc_ctx)) };

c_fn static CURLcode ftp_check_ctrl_on_data_wait(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  struct connectdata * conn = data->conn;
  curl_socket_t ctrl_sock = conn->chain.sock;
  struct pingpong * pp = &ftpc->pp;
  size_t nread;
  int ftpcode;
  _Bool response = 0;
  if (curlx_dyn_len(&pp->recvbuf)) {
    const char * l = curlx_dyn_ptr(&pp->recvbuf);
    if (!(((*l) >= '0') && ((*l) <= '9')) || (*l > '3')) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "There is negative response in cache while serv connect");
      } while (0);
      (void)getftpresponse(data, &nread, &ftpcode);
      return CURLE_FTP_ACCEPT_FAILED;
    }
  }
  if (pp->overflow)
    response = 1;
  else {
    int socketstate = Curl_socket_check(ctrl_sock, (-1), 0);
    switch (socketstate) {
    case -1:
      Curl_failf(data, "Error while waiting for server connect");
    return CURLE_FTP_ACCEPT_FAILED;
    default:
      if (socketstate & 1)
        response = 1;
    break;
    }
  }
  if (response) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Ctrl conn has data while waiting for data conn");
    } while (0);
    if (pp->overflow > 3) {
      const char * r = curlx_dyn_ptr(&pp->recvbuf);
      size_t len = curlx_dyn_len(&pp->recvbuf);
      do {
      } while (0);
      r += pp->nfinal;
      len -= pp->nfinal;
      if ((len > 3) && ((((((r)[0]) >= '0') && (((r)[0]) <= '9')) && ((((r)[1]) >= '0') && (((r)[1]) <= '9')) && ((((r)[2]) >= '0') && (((r)[2]) <= '9'))) && (' ' == (r)[3]))) {
        curl_off_t status;
        if (!curlx_str_number(&r, &status, 999) && (status == 226)) {
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "Got 226 before data activity");
          } while (0);
          return CURLE_OK;
        }
      }
    }
    (void)getftpresponse(data, &nread, &ftpcode);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "FTP code: %03d", ftpcode);
    } while (0);
    if (ftpcode / 100 > 3)
      return CURLE_FTP_ACCEPT_FAILED;
    return CURLE_WEIRD_SERVER_REPLY;
  }
  return CURLE_OK;
}

c_fn static CURLcode ftp_initiate_transfer(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  CURLcode result = CURLE_OK;
  _Bool connected;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "ftp_initiate_transfer()");
  } while (0);
  result = Curl_cfchain_connect(data, &ftpc->chain_data, 1, &connected);
  if (result || !connected)
    return result;
  if (data->state.upload) {
    Curl_pgrsSetUploadSize(data, data->state.infilesize);
    Curl_xfer_setup_send(data);
  } else {
    Curl_xfer_setup_recv(data, data->req.size);
  }
  ftpc->pp.pending_resp = 1;
  ftpc->data_shutdown = 0;
  ftp_state_low(data, ftpc, FTP_STOP);
  return CURLE_OK;
}

c_fn static _Bool ftp_endofresp(struct Curl_easy * data, struct connectdata * conn, const char * line, size_t len, int * code) {
  curl_off_t status;
  (void)data;
  (void)conn;
  if ((len > 3) && ((((((line)[0]) >= '0') && (((line)[0]) <= '9')) && ((((line)[1]) >= '0') && (((line)[1]) <= '9')) && ((((line)[2]) >= '0') && (((line)[2]) <= '9'))) && (' ' == (line)[3])) && !curlx_str_number(&line, &status, 999)) {
    *code = (int)status;
    return 1;
  }
  return 0;
}

c_fn static CURLcode ftp_readresp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct pingpong * pp, int * ftpcodep, size_t * size) {
  int code;
  CURLcode result = Curl_pp_readresp(data, pp, &code, size);
  do {
  } while (0);
  if (!ftpc->sent_quit)
    data->info.httpcode = code;
  *ftpcodep = code;
  if (code == 421) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "We got a 421 - timeout");
    } while (0);
    ftp_state_low(data, ftpc, FTP_STOP);
    return CURLE_OPERATION_TIMEDOUT;
  }
  return result;
}

c_fn static CURLcode getftpresponse(struct Curl_easy * data, size_t * nreadp, int * ftpcodep) {
  struct connectdata * conn = data->conn;
  curl_socket_t sockfd = conn->chain.sock;
  CURLcode result = CURLE_OK;
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  struct pingpong * pp = &ftpc->pp;
  size_t nread;
  int cache_skip = 0;
  do {
  } while (0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "getftpresponse start");
  } while (0);
  *nreadp = 0;
  *ftpcodep = 0;
  if (!ftpc)
    return CURLE_FAILED_INIT;
  while (!*ftpcodep && !result) {
    timediff_t timeout = Curl_pp_state_timeleft_ms(data, pp);
    timediff_t interval_ms;
    if (timeout <= 0) {
      Curl_failf(data, "FTP response timeout");
      return CURLE_OPERATION_TIMEDOUT;
    }
    interval_ms = 1000;
    if (timeout < interval_ms)
      interval_ms = timeout;
    if (curlx_dyn_len(&pp->recvbuf) && (cache_skip < 2)) {
    } else
      if (!Curl_conn_data_pending(data)) {
        curl_socket_t wsock = Curl_pp_needs_flush(data, pp) ? sockfd : (-1);
        int ev = Curl_socket_check(sockfd, wsock, interval_ms);
        if (ev < 0) {
          Curl_failf(data, "FTP response aborted due to select/poll error: %d", (*__errno_location()));
          return CURLE_RECV_ERROR;
        } else
          if (ev == 0) {
            result = Curl_pgrsUpdate(data);
            continue;
          }
      }
    if (Curl_pp_needs_flush(data, pp)) {
      result = Curl_pp_flushsend(data, pp);
      if (result)
        break;
    }
    result = ftp_readresp(data, ftpc, pp, ftpcodep, &nread);
    if (result)
      break;
    if (!nread && curlx_dyn_len(&pp->recvbuf))
      cache_skip++;
    else
      cache_skip = 0;
    *nreadp += nread;
  }
  pp->pending_resp = 0;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "getftpresponse -> result=%d, nread=%zu, ftpcode=%d", (int)result, *nreadp, *ftpcodep);
  } while (0);
  return result;
}

c_fn static CURLcode ftp_state_user(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct connectdata * conn) {
  CURLcode result = Curl_pp_sendf(data, &ftpc->pp, "USER %s", ((conn->creds) ? (conn->creds)->user : ""));
  if (!result) {
    ftpc->ftp_trying_alternative = 0;
    ftp_state_low(data, ftpc, FTP_USER);
  }
  return result;
}

c_fn static CURLcode ftp_state_pwd(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  CURLcode result;
  result = Curl_pp_sendf(data, &ftpc->pp, "%s", "PWD");
  if (!result)
    ftp_state_low(data, ftpc, FTP_PWD);
  return result;
}

c_fn static int pathlen(struct cf_ftp_ctx * ftpc, int num) {
  do {
  } while (0);
  do {
  } while (0);
  return ftpc->dirs[num].len;
}

c_fn static const char * pathpiece(struct cf_ftp_ctx * ftpc, int num) {
  do {
  } while (0);
  do {
  } while (0);
  return &ftpc->rawpath[ftpc->dirs[num].start];
}

c_fn static CURLcode ftp_state_cwd(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  if (ftpc->cwddone)
    result = ftp_state_mdtm(data, ftpc, ftp);
  else {
    do {
    } while (0);
    ftpc->count2 = 0;
    if (data->conn->bits.reuse && ftpc->entrypath && !(ftpc->dirdepth && ftpc->rawpath[0] == '/')) {
      ftpc->cwdcount = 0;
      result = Curl_pp_sendf(data, &ftpc->pp, "CWD %s", ftpc->entrypath);
      if (!result)
        ftp_state_low(data, ftpc, FTP_CWD);
    } else {
      if (ftpc->dirdepth) {
        ftpc->cwdcount = 1;
        result = Curl_pp_sendf(data, &ftpc->pp, "CWD %.*s", pathlen(ftpc, 0), pathpiece(ftpc, 0));
        if (!result)
          ftp_state_low(data, ftpc, FTP_CWD);
      } else {
        result = ftp_state_mdtm(data, ftpc, ftp);
      }
    }
  }
  return result;
}

c_typedef enum { EPRT, PORT, DONE } ftpport;

c_fn static CURLcode ftp_port_parse_string(struct Curl_easy * data, struct connectdata * conn, const char * string_ftpport, struct Curl_sockaddr_storage * ss, unsigned short * port_minp, unsigned short * port_maxp, const char * * hostp, char * hbuf, size_t hbuflen) {
  const char * ip_end = ((void *)0);
  const char * addr = ((void *)0);
  size_t addrlen = 0;
  unsigned short port_min = 0;
  unsigned short port_max = 0;
  char ipstr[50];
  *hostp = ((void *)0);
  *port_minp = *port_maxp = 0;
  if (!string_ftpport || (strlen(string_ftpport) <= 1))
    goto done;
  if (*string_ftpport == '[') {
    const char * ip_start = string_ftpport + 1;
    ip_end = (const char *)(strchr(ip_start, ']'));
    if (ip_end) {
      addrlen = ip_end - ip_start;
      addr = ip_start;
    }
  } else
    if (*string_ftpport == ':') {
      ip_end = string_ftpport;
    } else {
      ip_end = (const char *)(strchr(string_ftpport, ':'));
      addr = string_ftpport;
      if (ip_end) {
        struct sockaddr_in6 *const sa6 = (void *)ss;
        addrlen = ip_end - string_ftpport;
        if (curlx_inet_pton(10, string_ftpport, &sa6->sin6_addr) == 1) {
          addrlen = strlen(string_ftpport);
          ip_end = ((void *)0);
        }
      } else
        addrlen = strlen(string_ftpport);
    }
  if (ip_end) {
    const char * portp = (const char *)(strchr(ip_end, ':'));
    if (portp) {
      curl_off_t start;
      curl_off_t end;
      portp++;
      if (!curlx_str_number(&portp, &start, 65535)) {
        port_min = (unsigned short)start;
        if (!curlx_str_single(&portp, '-') && !curlx_str_number(&portp, &end, 65535))
          port_max = (unsigned short)end;
        else
          port_max = port_min;
      }
    }
  }
  if (port_min > port_max)
    port_min = port_max = 0;
  if (addrlen) {
    const struct Curl_sockaddr_ex * remote_addr = Curl_conn_get_remote_addr(data);
    do {
    } while (0);
    do {
    } while (0);
    if (!remote_addr || (addrlen >= (sizeof((ipstr)))) || (addrlen >= hbuflen))
      return CURLE_FTP_PORT_FAILED;
    memcpy(ipstr, addr, addrlen);
    ipstr[addrlen] = 0;
    switch (Curl_if2ip(remote_addr->family, Curl_ipv6_scope(&remote_addr->addr.sa), conn->scope_id, ipstr, hbuf, hbuflen)) {
    case IF2IP_NOT_FOUND:
      memcpy(hbuf, addr, addrlen);
    hbuf[addrlen] = 0;
    *hostp = hbuf;
    break;
    case IF2IP_AF_NOT_SUPPORTED:
      return CURLE_FTP_PORT_FAILED;
    case IF2IP_FOUND:
      *hostp = hbuf;
    break;
    }
  }
  done:
  *port_minp = port_min;
  *port_maxp = port_max;
  return CURLE_OK;
}

c_fn static CURLcode ftp_port_default_host(struct Curl_easy * data, struct connectdata * conn, struct Curl_sockaddr_storage * ss, curl_socklen_t * sslenp, const char * * hostp, char * hbuf, size_t hbuflen, _Bool * non_localp) {
  struct sockaddr * sa = (struct sockaddr *)ss;
  struct sockaddr_in *const sa4 = (void *)sa;
  struct sockaddr_in6 *const sa6 = (void *)sa;
  char buffer[256];
  CURLcode result;
  *sslenp = (sizeof((*ss)));
  if (getsockname(conn->chain.sock, (__SOCKADDR_ARG){ .__sockaddr__ = sa }, sslenp)) {
    Curl_failf(data, "getsockname() failed: %s", curlx_strerror((*__errno_location()), buffer, (sizeof((buffer)))));
    return CURLE_FTP_PORT_FAILED;
  }
  switch (sa->sa_family) {
  case 10:
    result = curlx_inet_ntop(sa->sa_family, &sa6->sin6_addr, hbuf, hbuflen);
  break;
  default:
    result = curlx_inet_ntop(sa->sa_family, &sa4->sin_addr, hbuf, hbuflen);
  break;
  }
  if (result)
    return CURLE_FTP_PORT_FAILED;
  *hostp = hbuf;
  *non_localp = 0;
  return CURLE_OK;
}

c_fn static CURLcode ftp_port_resolve_host(struct Curl_easy * data, struct connectdata * conn, const char * host, struct Curl_dns_entry * * dns_entryp, const struct Curl_addrinfo * * resp) {
  CURLcode result;
  *resp = ((void *)0);
  result = Curl_resolv_blocking(data, Curl_resolv_dns_queries(data, conn->ip_version), host, 0, Curl_conn_get_transport(data, conn), dns_entryp);
  if (result)
    Curl_failf(data, "failed to resolve the address provided to PORT: %s", host);
  else {
    do {
    } while (0);
    *resp = (*dns_entryp)->addr;
  }
  return result;
}

c_fn static CURLcode ftp_port_open_socket(struct Curl_easy * data, struct connectdata * conn, const struct Curl_addrinfo * res, const struct Curl_addrinfo * * aip, curl_socket_t * portsockp) {
  char buffer[256];
  int sockerr = 0;
  const struct Curl_addrinfo * ai;
  CURLcode result = CURLE_FTP_PORT_FAILED;
  for (ai = res; ai; ai = ai->ai_next) {
    result = Curl_socket_open(data, ai, ((void *)0), Curl_conn_get_transport(data, conn), portsockp);
    if (result) {
      if (result == CURLE_OUT_OF_MEMORY)
        return result;
      result = CURLE_FTP_PORT_FAILED;
      sockerr = (*__errno_location());
      continue;
    }
    break;
  }
  if (!ai) {
    Curl_failf(data, "socket failure: %s", curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
    return CURLE_FTP_PORT_FAILED;
  }
  *aip = ai;
  return result;
}

c_fn static CURLcode ftp_port_bind_socket(struct Curl_easy * data, struct connectdata * conn, curl_socket_t portsock, const struct Curl_addrinfo * ai, struct Curl_sockaddr_storage * ss, curl_socklen_t * sslen_io, unsigned short port_min, unsigned short port_max, _Bool non_local) {
  struct sockaddr * sa = (struct sockaddr *)ss;
  struct sockaddr_in *const sa4 = (void *)sa;
  struct sockaddr_in6 *const sa6 = (void *)sa;
  char buffer[256];
  unsigned short port;
  int sockerr;
  memcpy(sa, ai->ai_addr, ai->ai_addrlen);
  *sslen_io = ai->ai_addrlen;
  for (port = port_min; port <= port_max; ) {
    if (sa->sa_family == 2)
      sa4->sin_port = __bswap_16(port);
    else
      sa6->sin6_port = __bswap_16(port);
    if (bind(portsock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = sa }, *sslen_io)) {
      sockerr = (*__errno_location());
      if (non_local && (sockerr == 99)) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "bind(port=%hu) on non-local address failed: %s", port, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
        } while (0);
        *sslen_io = (sizeof((*ss)));
        if (getsockname(conn->chain.sock, (__SOCKADDR_ARG){ .__sockaddr__ = sa }, sslen_io)) {
          Curl_failf(data, "getsockname() failed: %s", curlx_strerror((*__errno_location()), buffer, (sizeof((buffer)))));
          return CURLE_FTP_PORT_FAILED;
        }
        port = port_min;
        non_local = 0;
        continue;
      }
      if (sockerr != 98 && sockerr != 13) {
        Curl_failf(data, "bind(port=%hu) failed: %s", port, curlx_strerror(sockerr, buffer, (sizeof((buffer)))));
        return CURLE_FTP_PORT_FAILED;
      }
    } else
      break;
    if (port == port_max) {
      Curl_failf(data, "bind() failed, ran out of ports");
      return CURLE_FTP_PORT_FAILED;
    }
    port++;
  }
  *sslen_io = (sizeof((*ss)));
  if (getsockname(portsock, (__SOCKADDR_ARG){ .__sockaddr__ = sa }, sslen_io)) {
    Curl_failf(data, "getsockname() failed: %s", curlx_strerror((*__errno_location()), buffer, (sizeof((buffer)))));
    return CURLE_FTP_PORT_FAILED;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "ftp_port_bind_socket(), socket bound to port %d", port);
  } while (0);
  return CURLE_OK;
}

c_fn static CURLcode ftp_port_listen(struct Curl_easy * data, curl_socket_t portsock) {
  char buffer[256];
  if (listen(portsock, 1)) {
    Curl_failf(data, "socket failure: %s", curlx_strerror((*__errno_location()), buffer, (sizeof((buffer)))));
    return CURLE_FTP_PORT_FAILED;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "ftp_port_listen(), listening on port");
  } while (0);
  return CURLE_OK;
}

c_fn static CURLcode ftp_port_send_command(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct connectdata * conn, struct Curl_sockaddr_storage * ss, const struct Curl_addrinfo * ai, ftpport fcmd) {
  static const char mode[2][5] = { "EPRT", "PORT" };
  struct sockaddr * sa = (struct sockaddr *)ss;
  struct sockaddr_in *const sa4 = (void *)sa;
  struct sockaddr_in6 *const sa6 = (void *)sa;
  char myhost[47] = "";
  unsigned short port;
  CURLcode result;
  Curl_printable_address(ai, myhost, (sizeof((myhost))));
  if (!conn->bits.ftp_use_eprt && conn->chain.ipv6)
    conn->bits.ftp_use_eprt = 1;
  for (; fcmd != DONE; fcmd++) {
    if (!conn->bits.ftp_use_eprt && (EPRT == fcmd))
      continue;
    if ((PORT == fcmd) && sa->sa_family != 2)
      continue;
    switch (sa->sa_family) {
    case 2:
      port = __bswap_16(sa4->sin_port);
    break;
    case 10:
      port = __bswap_16(sa6->sin6_port);
    break;
    default:
      continue;
    }
    if (EPRT == fcmd) {
      result = Curl_pp_sendf(data, &ftpc->pp, "%s |%d|%s|%hu|", mode[fcmd], sa->sa_family == 2 ? 1 : 2, myhost, port);
      if (result) {
        Curl_failf(data, "Failure sending EPRT command: %s", curl_easy_strerror(result));
        return result;
      }
      break;
    }
    if (PORT == fcmd) {
      char target[67];
      const char * source = myhost;
      char * dest = target;
      while (*source) {
        if (*source == '.')
          *dest = ',';
        else
          *dest = *source;
        dest++;
        source++;
      }
      *dest = 0;
      curl_msnprintf(dest, 20, ",%d,%d", (int)(port >> 8), (int)(port & 255));
      result = Curl_pp_sendf(data, &ftpc->pp, "%s %s", mode[fcmd], target);
      if (result) {
        Curl_failf(data, "Failure sending PORT command: %s", curl_easy_strerror(result));
        return result;
      }
      break;
    }
  }
  ftpc->count1 = fcmd;
  ftp_state_low(data, ftpc, FTP_PORT);
  return CURLE_OK;
}

c_fn static CURLcode ftp_state_use_port(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, ftpport fcmd) {
  CURLcode result = CURLE_FTP_PORT_FAILED;
  struct connectdata * conn = data->conn;
  curl_socket_t portsock = (-1);
  struct Curl_sockaddr_storage ss;
  curl_socklen_t sslen;
  char hbuf[1025];
  const char * host = ((void *)0);
  const char * string_ftpport = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTPPORT));
  struct Curl_dns_entry * dns_entry = ((void *)0);
  const struct Curl_addrinfo * res = ((void *)0);
  const struct Curl_addrinfo * ai = ((void *)0);
  unsigned short port_min = 0;
  unsigned short port_max = 0;
  _Bool non_local = 1;
  result = ftp_port_parse_string(data, conn, string_ftpport, &ss, &port_min, &port_max, &host, hbuf, (sizeof((hbuf))));
  if (!result && !host)
    result = ftp_port_default_host(data, conn, &ss, &sslen, &host, hbuf, (sizeof((hbuf))), &non_local);
  if (!result)
    result = ftp_port_resolve_host(data, conn, host, &dns_entry, &res);
  if (!result)
    result = ftp_port_open_socket(data, conn, res, &ai, &portsock);
  if (!result) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] ftp_state_use_port(), opened socket", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
    } while (0);
    result = ftp_port_bind_socket(data, conn, portsock, ai, &ss, &sslen, port_min, port_max, non_local);
  }
  if (!result)
    result = ftp_port_listen(data, portsock);
  if (!result)
    result = ftp_port_send_command(data, ftpc, conn, &ss, ai, fcmd);
  if (!result)
    result = Curl_conn_tcp_listen_set(data, &ftpc->chain_data, &portsock);
  if (!result)
    portsock = (-1);
  if (dns_entry)
    Curl_dns_entry_unlink(data, &dns_entry);
  if (result) {
    ftp_state_low(data, ftpc, FTP_STOP);
  } else {
    if (conn->bits.ftp_use_data_ssl && data->set.ftp_use_port && !Curl_cfchain_is_ssl(&ftpc->chain_data)) {
      result = Curl_ssl_cfilter_add(data, Curl_conn_get_origin(conn), &ftpc->chain_data);
    }
    conn->bits.do_more = 0;
    Curl_expire(data, (data->set.accepttimeout > 0) ? data->set.accepttimeout : 60000, EXPIRE_FTP_ACCEPT);
  }
  if (portsock != (-1))
    Curl_socket_close(data, conn, portsock);
  return result;
}

c_fn static CURLcode ftp_state_use_pasv(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  static const char mode[2][5] = { "EPSV", "PASV" };
  int modeoff;
  if (!conn->bits.ftp_use_epsv && conn->chain.ipv6)
    conn->bits.ftp_use_epsv = 1;
  modeoff = conn->bits.ftp_use_epsv ? 0 : 1;
  result = Curl_pp_sendf(data, &ftpc->pp, "%s", mode[modeoff]);
  if (!result) {
    ftpc->count1 = modeoff;
    ftp_state_low(data, ftpc, FTP_PASV);
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Connect data stream passively");
    } while (0);
  }
  return result;
}

c_fn static CURLcode ftp_state_prepare_transfer(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  if (ftp->transfer != PPTRANSFER_BODY) {
    ftp_state_low(data, ftpc, FTP_RETR_PREQUOTE);
    result = ftp_state_quote(data, ftpc, ftp, 1, FTP_RETR_PREQUOTE);
  } else
    if (data->set.ftp_use_port) {
      result = ftp_state_use_port(data, ftpc, EPRT);
    } else {
      if (data->set.ftp_use_pret) {
        if (!ftpc->file)
          result = Curl_pp_sendf(data, &ftpc->pp, "PRET %s", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST)) ? Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST)) : (data->state.list_only ? "NLST" : "LIST"));
        else
          if (data->state.upload)
            result = Curl_pp_sendf(data, &ftpc->pp, "PRET STOR %s", ftpc->file);
          else
            result = Curl_pp_sendf(data, &ftpc->pp, "PRET RETR %s", ftpc->file);
        if (!result)
          ftp_state_low(data, ftpc, FTP_PRET);
      } else
        result = ftp_state_use_pasv(data, ftpc, conn);
    }
  return result;
}

c_fn static CURLcode ftp_state_rest(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  if ((ftp->transfer != PPTRANSFER_BODY) && ftpc->file) {
    result = Curl_pp_sendf(data, &ftpc->pp, "REST %d", 0);
    if (!result)
      ftp_state_low(data, ftpc, FTP_REST);
  } else
    result = ftp_state_prepare_transfer(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_size(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  if ((ftp->transfer == PPTRANSFER_INFO) && ftpc->file) {
    result = Curl_pp_sendf(data, &ftpc->pp, "SIZE %s", ftpc->file);
    if (!result)
      ftp_state_low(data, ftpc, FTP_SIZE);
  } else
    result = ftp_state_rest(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_list(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  const char * lstArg = ((void *)0);
  int lstArglen = 0;
  char * cmd;
  if ((data->set.ftp_filemethod == FTPFILE_NOCWD) && ftp->path) {
    const char * rawPath = ftpc->rawpath;
    const char * slashPos = (const char *)(strrchr(rawPath, '/'));
    if (slashPos) {
      size_t n = slashPos - rawPath;
      if (n == 0)
        ++n;
      lstArg = rawPath;
      lstArglen = (int)n;
    }
  }
  cmd = curl_maprintf("%s%s%.*s", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST)) ? Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST)) : (data->state.list_only ? "NLST" : "LIST"), lstArg ? " " : "", lstArglen, lstArg ? lstArg : "");
  if (!cmd)
    return CURLE_OUT_OF_MEMORY;
  result = Curl_pp_sendf(data, &ftpc->pp, "%s", cmd);
  Curl_cfree(cmd);
  if (!result)
    ftp_state_low(data, ftpc, FTP_LIST);
  return result;
}

c_fn static CURLcode ftp_state_list_prequote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  return ftp_state_quote(data, ftpc, ftp, 1, FTP_LIST_PREQUOTE);
}

c_fn static CURLcode ftp_state_retr_prequote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  return ftp_state_quote(data, ftpc, ftp, 1, FTP_RETR_PREQUOTE);
}

c_fn static CURLcode ftp_state_stor_prequote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  return ftp_state_quote(data, ftpc, ftp, 1, FTP_STOR_PREQUOTE);
}

c_fn static CURLcode ftp_state_type(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  if (data->req.no_body && ftpc->file && ftp_need_type(ftpc, (_Bool)data->state.prefer_ascii)) {
    ftp->transfer = PPTRANSFER_INFO;
    result = ftp_nb_type(data, ftpc, ftp, (_Bool)data->state.prefer_ascii, FTP_TYPE);
    if (result)
      return result;
  } else
    result = ftp_state_size(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_mdtm(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  CURLcode result = CURLE_OK;
  if ((data->set.get_filetime || data->set.timecondition) && ftpc->file) {
    result = Curl_pp_sendf(data, &ftpc->pp, "MDTM %s", ftpc->file);
    if (!result)
      ftp_state_low(data, ftpc, FTP_MDTM);
  } else
    result = ftp_state_type(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_ul_setup(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool sizechecked) {
  CURLcode result = CURLE_OK;
  curl_bit append = data->set.remote_append;
  if ((data->state.resume_from && !sizechecked) || ((data->state.resume_from > 0) && sizechecked)) {
    int seekerr = 0;
    if (data->state.resume_from < 0) {
      result = Curl_pp_sendf(data, &ftpc->pp, "SIZE %s", ftpc->file);
      if (!result)
        ftp_state_low(data, ftpc, FTP_STOR_SIZE);
      return result;
    }
    append = 1;
    if (data->set.seek_func) {
      struct Curl_mapi_guard guard;
      Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_seek_func);
      seekerr = data->set.seek_func(data->set.seek_client, data->state.resume_from, 0);
      Curl_cbapi_leave(&guard);
    }
    if (seekerr != 0) {
      curl_off_t passed = 0;
      if (seekerr != 2) {
        Curl_failf(data, "Could not seek stream");
        return CURLE_FTP_COULDNT_USE_REST;
      }
      do {
        char scratch[4096];
        size_t readthisamountnow = (data->state.resume_from - passed > (curl_off_t)(sizeof((scratch)))) ? (sizeof((scratch))) : curlx_sotouz(data->state.resume_from - passed);
        size_t actuallyread = data->state.fread_func(scratch, 1, readthisamountnow, data->state.in);
        passed += actuallyread;
        if ((actuallyread == 0) || (actuallyread > readthisamountnow)) {
          Curl_failf(data, "Failed to read data");
          return CURLE_FTP_COULDNT_USE_REST;
        }
      } while (passed < data->state.resume_from);
    }
    if (data->state.infilesize > 0) {
      data->state.infilesize -= data->state.resume_from;
      if (data->state.infilesize <= 0) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "File already completely uploaded");
        } while (0);
        Curl_xfer_setup_nop(data);
        ftp->transfer = PPTRANSFER_NONE;
        ftp_state_low(data, ftpc, FTP_STOP);
        return CURLE_OK;
      }
    }
  }
  result = Curl_pp_sendf(data, &ftpc->pp, append ? "APPE %s" : "STOR %s", ftpc->file);
  if (!result)
    ftp_state_low(data, ftpc, FTP_STOR);
  return result;
}

c_fn static CURLcode ftp_state_retr(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, curl_off_t filesize) {
  CURLcode result = CURLE_OK;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] ftp_state_retr()", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  if (data->set.max_filesize && (filesize > data->set.max_filesize)) {
    Curl_failf(data, "Maximum file size exceeded");
    return CURLE_FILESIZE_EXCEEDED;
  }
  ftp->downloadsize = filesize;
  if (data->state.resume_from) {
    if (filesize == -1) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "ftp server does not support SIZE");
      } while (0);
    } else {
      if (data->state.resume_from < 0) {
        if (filesize < -data->state.resume_from) {
          Curl_failf(data, "Offset (%ld) was beyond file size (%ld)", data->state.resume_from, filesize);
          return CURLE_BAD_DOWNLOAD_RESUME;
        }
        ftp->downloadsize = -data->state.resume_from;
        data->state.resume_from = filesize - ftp->downloadsize;
      } else {
        if (filesize < data->state.resume_from) {
          Curl_failf(data, "Offset (%ld) was beyond file size (%ld)", data->state.resume_from, filesize);
          return CURLE_BAD_DOWNLOAD_RESUME;
        }
        ftp->downloadsize = filesize - data->state.resume_from;
      }
    }
    if (ftp->downloadsize == 0) {
      Curl_xfer_setup_nop(data);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "File already completely downloaded");
      } while (0);
      ftp->transfer = PPTRANSFER_NONE;
      ftp_state_low(data, ftpc, FTP_STOP);
      return CURLE_OK;
    }
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Instructs server to resume from offset %ld", data->state.resume_from);
    } while (0);
    result = Curl_pp_sendf(data, &ftpc->pp, "REST %ld", data->state.resume_from);
    if (!result)
      ftp_state_low(data, ftpc, FTP_RETR_REST);
  } else {
    result = Curl_pp_sendf(data, &ftpc->pp, "RETR %s", ftpc->file);
    if (!result)
      ftp_state_low(data, ftpc, FTP_RETR);
  }
  return result;
}

c_fn static CURLcode ftp_state_quote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool init, ftpstate instate) {
  struct Curl_frzn_strs * fstrs = ((void *)0);
  CURLcode result = CURLE_OK;
  _Bool quote = 0;
  switch (instate) {
  case FTP_QUOTE:
  default:
    fstrs = data->set.a.quote;
  break;
  case FTP_RETR_PREQUOTE:
  case FTP_STOR_PREQUOTE:
  case FTP_LIST_PREQUOTE:
    fstrs = data->set.a.prequote;
  break;
  case FTP_POSTQUOTE:
    fstrs = data->set.a.postquote;
  break;
  }
  if (init)
    ftpc->count1 = 0;
  else
    ftpc->count1++;
  if (fstrs && (ftpc->count1 >= 0)) {
    const char * cmd = ((fstrs) && (((size_t)ftpc->count1) < (fstrs)->n) ? (fstrs)->strs[((size_t)ftpc->count1)].str : ((void *)0));
    if (cmd) {
      if (cmd[0] == '*') {
        cmd++;
        ftpc->count2 = 1;
      } else
        ftpc->count2 = 0;
      result = Curl_pp_sendf(data, &ftpc->pp, "%s", cmd);
      if (result)
        return result;
      ftp_state_low(data, ftpc, instate);
      quote = 1;
    }
  }
  if (!quote) {
    switch (instate) {
    case FTP_QUOTE:
    default:
      result = ftp_state_cwd(data, ftpc, ftp);
    break;
    case FTP_RETR_PREQUOTE:
      if (ftp->transfer != PPTRANSFER_BODY)
        ftp_state_low(data, ftpc, FTP_STOP);
      else {
        if (ftpc->known_filesize != -1) {
          Curl_pgrsSetDownloadSize(data, ftpc->known_filesize);
          result = ftp_state_retr(data, ftpc, ftp, ftpc->known_filesize);
        } else {
          if (data->set.ignorecl || data->state.prefer_ascii) {
            result = Curl_pp_sendf(data, &ftpc->pp, "RETR %s", ftpc->file);
            if (!result)
              ftp_state_low(data, ftpc, FTP_RETR);
          } else {
            result = Curl_pp_sendf(data, &ftpc->pp, "SIZE %s", ftpc->file);
            if (!result)
              ftp_state_low(data, ftpc, FTP_RETR_SIZE);
          }
        }
      }
    break;
    case FTP_STOR_PREQUOTE:
      result = ftp_state_ul_setup(data, ftpc, ftp, 0);
    break;
    case FTP_POSTQUOTE:
      break;
    case FTP_LIST_PREQUOTE:
      ftp_state_low(data, ftpc, FTP_LIST_TYPE);
    result = ftp_state_list(data, ftpc, ftp);
    break;
    }
  }
  return result;
}

c_fn static CURLcode ftp_epsv_disable(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  if (conn->chain.ipv6 && !Curl_conn_is_tunneling(conn)) {
    Curl_failf(data, "Failed EPSV attempt, exiting");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "Failed EPSV attempt. Disabling EPSV");
  } while (0);
  conn->bits.ftp_use_epsv = 0;
  ftp_close_chain_data(data, ftpc);
  data->state.errorbuf = 0;
  result = Curl_pp_sendf(data, &ftpc->pp, "%s", "PASV");
  if (!result) {
    ftpc->count1++;
    ftp_state_low(data, ftpc, FTP_PASV);
  }
  return result;
}

c_fn static CURLcode ftp_control_addr_dup(struct Curl_easy * data, char * * newhostp) {
  struct connectdata * conn = data->conn;
  struct ip_quadruple ipquad;
  _Bool is_ipv6;
  if (Curl_conn_is_tunneling(conn))
    *newhostp = Curl_cstrdup(conn->origin->hostname);
  else
    if (!Curl_conn_get_ip_info(data, conn, &is_ipv6, &ipquad) && *ipquad.remote_ip)
      *newhostp = Curl_cstrdup(ipquad.remote_ip);
    else {
      Curl_failf(data, "unable to get peername of DATA connection");
      *newhostp = ((void *)0);
      return CURLE_FTP_CANT_GET_HOST;
    }
  return *newhostp ? CURLE_OK : CURLE_OUT_OF_MEMORY;
}

c_fn static _Bool match_pasv_6nums(const char * p, unsigned int * array) {
  int i;
  for (i = 0; i < 6; i++) {
    curl_off_t num;
    if (i) {
      if (*p != ',')
        return 0;
      p++;
    }
    if (curlx_str_number(&p, &num, 255))
      return 0;
    array[i] = (unsigned int)num;
  }
  return 1;
}

c_fn static CURLcode ftp_state_pasv_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, int ftpcode) {
  struct connectdata * conn = data->conn;
  CURLcode result;
  const struct pingpong * pp = &ftpc->pp;
  char * newhost = ((void *)0);
  unsigned short newport = 0;
  const char * str = curlx_dyn_ptr(&pp->recvbuf) + 4;
  if ((ftpc->count1 == 0) && (ftpcode == 229)) {
    const char * ptr = (const char *)(strchr(str, '('));
    if (ptr) {
      char sep;
      ptr++;
      sep = ptr[0];
      if (sep && (ptr[1] == sep) && (ptr[2] == sep) && (((ptr[3]) >= '0') && ((ptr[3]) <= '9'))) {
        const char * p = &ptr[3];
        curl_off_t num;
        if (curlx_str_number(&p, &num, 65535) || (*p != sep)) {
          Curl_failf(data, "Illegal port number in EPSV reply");
          return CURLE_FTP_WEIRD_PASV_REPLY;
        }
        newport = (unsigned short)num;
        result = ftp_control_addr_dup(data, &newhost);
        if (result)
          return result;
      } else
        ptr = ((void *)0);
    }
    if (!ptr) {
      Curl_failf(data, "Weirdly formatted EPSV reply");
      return CURLE_FTP_WEIRD_PASV_REPLY;
    }
  } else
    if ((ftpc->count1 == 1) && (ftpcode == 227)) {
      unsigned int ip[6];
      while (*str) {
        if (match_pasv_6nums(str, ip))
          break;
        str++;
      }
      if (!*str) {
        Curl_failf(data, "Could not interpret the 227-response");
        return CURLE_FTP_WEIRD_227_FORMAT;
      }
      if (data->set.ftp_skip_ip) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Skip %u.%u.%u.%u for data connection, reuse %s instead", ip[0], ip[1], ip[2], ip[3], conn->origin->hostname);
        } while (0);
        result = ftp_control_addr_dup(data, &newhost);
        if (result)
          return result;
      } else
        newhost = curl_maprintf("%u.%u.%u.%u", ip[0], ip[1], ip[2], ip[3]);
      if (!newhost)
        return CURLE_OUT_OF_MEMORY;
      newport = (unsigned short)(((ip[4] << 8) + ip[5]) & 65535);
    } else
      if (ftpc->count1 == 0) {
        return ftp_epsv_disable(data, ftpc, conn);
      } else {
        Curl_failf(data, "Bad PASV/EPSV response: %03d", ftpcode);
        return CURLE_FTP_WEIRD_PASV_REPLY;
      }
  do {
  } while (0);
  Curl_peer_unlink(&conn->origin2);
  result = Curl_peer_create(data, conn->scheme, newhost, newport, &conn->origin2);
  if (result)
    goto error;
  if (conn->via_peer) {
    Curl_peer_unlink(&conn->via_peer2);
    result = Curl_peer_create(data, conn->via_peer->scheme, conn->via_peer->hostname, newport, &conn->via_peer2);
    if (result)
      goto error;
  }
  result = Curl_conn_setup(data, conn, &ftpc->chain_data, conn->bits.ftp_use_data_ssl ? 1 : 0);
  if (result) {
    if ((result != CURLE_OUT_OF_MEMORY) && (ftpc->count1 == 0) && (ftpcode == 229)) {
      result = ftp_epsv_disable(data, ftpc, conn);
    }
    goto error;
  }
  if (data->set.verbose) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Connecting to %s port %d", conn->origin2->hostname, conn->origin2->port);
    } while (0);
  }
  if (0) {
    _Bool done;
    result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &done);
  }
  conn->bits.do_more = 1;
  ftp_state_low(data, ftpc, FTP_STOP);
  error:
  Curl_cfree(newhost);
  return result;
}

c_fn static CURLcode ftp_statemach(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, _Bool * done) {
  CURLcode result = Curl_pp_statemach(data, &ftpc->pp, 0);
  *done = (ftpc->state == FTP_STOP);
  return result;
}

c_fn static CURLcode ftp_do_more(struct Curl_easy * data, domore * more) {
  struct connectdata * conn = data->conn;
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  struct FTP * ftp = Curl_meta_get(data, "meta:proto:ftp:easy");
  CURLcode result = CURLE_OK;
  _Bool connected = 0;
  _Bool complete = 0;
  if (!ftpc || !ftp)
    return CURLE_FAILED_INIT;
  *more = DOMORE_INCOMPLETE;
  if (ftpc->chain_data.cf) {
    _Bool is_eptr = Curl_cfchain_is_tcp_listen(&ftpc->chain_data);
    result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &connected);
    if (result == CURLE_OUT_OF_MEMORY)
      return result;
    if (result || (!connected && !is_eptr && !Curl_cfchain_is_ip_connected(&ftpc->chain_data))) {
      if (result && !is_eptr && (ftpc->count1 == 0)) {
        *more = DOMORE_GOBACK;
        return ftp_epsv_disable(data, ftpc, conn);
      }
      return result;
    }
  }
  if (ftpc->state) {
    result = ftp_statemach(data, ftpc, &complete);
    if (complete)
      *more = DOMORE_DONE;
    if (result || !ftpc->wait_data_conn)
      return result;
    *more = DOMORE_INCOMPLETE;
  }
  if (ftp->transfer <= PPTRANSFER_INFO) {
    if (ftpc->wait_data_conn) {
      _Bool serv_conned;
      result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &serv_conned);
      if (result)
        return result;
      if (serv_conned) {
        ftpc->wait_data_conn = 0;
        result = ftp_initiate_transfer(data, ftpc);
        if (result)
          return result;
        *more = DOMORE_DONE;
      } else {
        result = ftp_check_ctrl_on_data_wait(data, ftpc);
        if (result)
          return result;
      }
    } else
      if (data->state.upload) {
        result = ftp_nb_type(data, ftpc, ftp, (_Bool)data->state.prefer_ascii, FTP_STOR_TYPE);
        if (result)
          return result;
        result = ftp_statemach(data, ftpc, &complete);
        *more = (!ftpc->wait_data_conn && complete) ? DOMORE_DONE : DOMORE_INCOMPLETE;
      } else {
        ftp->downloadsize = -1;
        result = Curl_range(data);
        if (result == CURLE_OK && data->req.maxdownload >= 0) {
          ftpc->dont_check = 1;
        }
        if (result)
          return result;
        if ((data->state.list_only || !ftpc->file) && !data->set.a.prequote) {
          if (ftp->transfer == PPTRANSFER_BODY) {
            result = ftp_nb_type(data, ftpc, ftp, 1, FTP_LIST_TYPE);
            if (result)
              return result;
          }
        } else {
          if (data->set.a.prequote && !ftpc->file) {
            result = ftp_nb_type(data, ftpc, ftp, 1, FTP_RETR_LIST_TYPE);
          } else {
            result = ftp_nb_type(data, ftpc, ftp, (_Bool)data->state.prefer_ascii, FTP_RETR_TYPE);
          }
          if (result)
            return result;
        }
        result = ftp_statemach(data, ftpc, &complete);
        if (complete)
          *more = DOMORE_DONE;
      }
    return result;
  }
  Curl_xfer_setup_nop(data);
  if (!ftpc->wait_data_conn) {
    *more = DOMORE_DONE;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] DO-MORE phase ends with %d", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"), (int)result);
    } while (0);
  }
  return result;
}

c_fn static CURLcode ftp_dophase_done(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool connected) {
  if (connected) {
    domore completed;
    CURLcode result = ftp_do_more(data, &completed);
    if (result) {
      ftp_close_chain_data(data, ftpc);
      return result;
    }
  }
  if (ftp->transfer != PPTRANSFER_BODY)
    Curl_xfer_setup_nop(data);
  else
    if (!connected)
      data->conn->bits.do_more = 1;
  return CURLE_OK;
}

c_fn static CURLcode ftp_state_port_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode) {
  struct connectdata * conn = data->conn;
  ftpport fcmd = (ftpport)ftpc->count1;
  CURLcode result = CURLE_OK;
  if (ftpcode / 100 != 2) {
    if (EPRT == fcmd) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "disabling EPRT usage");
      } while (0);
      conn->bits.ftp_use_eprt = 0;
    }
    fcmd++;
    if (fcmd == DONE) {
      Curl_failf(data, "Failed to do PORT");
      result = CURLE_FTP_PORT_FAILED;
    } else
      result = ftp_state_use_port(data, ftpc, fcmd);
  } else {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Connect data stream actively");
    } while (0);
    ftp_state_low(data, ftpc, FTP_STOP);
    result = ftp_dophase_done(data, ftpc, ftp, 0);
  }
  return result;
}

c_fn static _Bool twodigit(const char * p, int * val) {
  if (!(((p[0]) >= '0') && ((p[0]) <= '9')) || !(((p[1]) >= '0') && ((p[1]) <= '9')))
    return 1;
  *val = ((unsigned char)(curlx_hexasciitable[(p[0]) - '0'] & 15) * 10) + (unsigned char)(curlx_hexasciitable[(p[1]) - '0'] & 15);
  return 0;
}

c_proto static _Bool ftp_213_date(const char * p, int * year, int * month, int * day, int * hour, int * minute, int * second);

c_fn static _Bool ftp_213_date(const char * p, int * year, int * month, int * day, int * hour, int * minute, int * second) {
  int century;
  if ((strlen(p) < 14) || twodigit(&p[0], &century) || twodigit(&p[2], year) || twodigit(&p[4], month) || twodigit(&p[6], day) || twodigit(&p[8], hour) || twodigit(&p[10], minute) || twodigit(&p[12], second))
    return 0;
  *year += century * 100;
  if ((*month > 12) || (*day > 31) || (*hour > 23) || (*minute > 59) || (*second > 60))
    return 0;
  return 1;
}

c_fn static CURLcode client_write_header(struct Curl_easy * data, char * buf, size_t blen) {
  CURLcode result;
  _Bool save = (_Bool)data->set.include_header;
  data->set.include_header = 1;
  result = Curl_client_write(data, (1 << 2), buf, blen);
  data->set.include_header = save;
  return result;
}

c_fn static CURLcode ftp_state_mdtm_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode) {
  CURLcode result = CURLE_OK;
  switch (ftpcode) {
  case 213:
    {
      int year;
      int month;
      int day;
      int hour;
      int minute;
      int second;
      struct pingpong * pp = &ftpc->pp;
      const char * resp = curlx_dyn_ptr(&pp->recvbuf) + 4;
      _Bool showtime = 0;
      if (ftp_213_date(resp, &year, &month, &day, &hour, &minute, &second)) {
        char timebuf[24];
        curl_msnprintf(timebuf, (sizeof((timebuf))), "%04d%02d%02d %02d:%02d:%02d GMT", year, month, day, hour, minute, second);
        if (!Curl_getdate_capped(timebuf, &data->info.filetime))
          showtime = 1;
      }
      if (data->req.no_body && ftpc->file && data->set.get_filetime && showtime) {
        char headerbuf[128];
        int headerbuflen;
        time_t filetime = data->info.filetime;
        struct tm buffer;
        const struct tm * tm = &buffer;
        result = curlx_gmtime(filetime, &buffer);
        if (result)
          return result;
        headerbuflen = curl_msnprintf(headerbuf, (sizeof((headerbuf))), "Last-Modified: %s, %02d %s %4d %02d:%02d:%02d GMT\x0d\x0a", Curl_wkday[tm->tm_wday ? tm->tm_wday - 1 : 6], tm->tm_mday, Curl_month[tm->tm_mon], tm->tm_year + 1900, tm->tm_hour, tm->tm_min, tm->tm_sec);
        result = client_write_header(data, headerbuf, headerbuflen);
        if (result)
          return result;
      }
    }
  break;
  default:
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "unsupported MDTM reply format");
    } while (0);
  break;
  case 550:
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "MDTM failed: file does not exist or permission problem, continuing");
    } while (0);
  break;
  }
  if (data->set.timecondition) {
    if ((data->info.filetime > 0) && (data->set.timevalue > 0)) {
      switch (data->set.timecondition) {
      case 1L:
      default:
        if (data->info.filetime <= data->set.timevalue) {
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "The requested document is not new enough");
          } while (0);
          ftp->transfer = PPTRANSFER_NONE;
          data->info.timecond = 1;
          ftp_state_low(data, ftpc, FTP_STOP);
          return CURLE_OK;
        }
      break;
      case 2L:
        if (data->info.filetime > data->set.timevalue) {
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "The requested document is not old enough");
          } while (0);
          ftp->transfer = PPTRANSFER_NONE;
          data->info.timecond = 1;
          ftp_state_low(data, ftpc, FTP_STOP);
          return CURLE_OK;
        }
      break;
      }
    } else {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Skipping time comparison");
      } while (0);
    }
  }
  if (!result)
    result = ftp_state_type(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_type_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode, ftpstate instate) {
  CURLcode result = CURLE_OK;
  if (ftpcode / 100 != 2) {
    Curl_failf(data, "Could not set desired mode");
    return CURLE_FTP_COULDNT_SET_TYPE;
  }
  if (ftpcode != 200)
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Got a %03d response code instead of the assumed 200", ftpcode);
    } while (0);
  if (instate == FTP_TYPE)
    result = ftp_state_size(data, ftpc, ftp);
  else
    if (instate == FTP_LIST_TYPE)
      result = ftp_state_list(data, ftpc, ftp);
    else
      if (instate == FTP_RETR_TYPE)
        result = ftp_state_retr_prequote(data, ftpc, ftp);
      else
        if (instate == FTP_STOR_TYPE)
          result = ftp_state_stor_prequote(data, ftpc, ftp);
        else
          if (instate == FTP_RETR_LIST_TYPE)
            result = ftp_state_list_prequote(data, ftpc, ftp);
  return result;
}

c_fn static CURLcode ftp_state_size_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode, ftpstate instate) {
  CURLcode result = CURLE_OK;
  curl_off_t filesize = -1;
  const char * buf = curlx_dyn_ptr(&ftpc->pp.recvbuf);
  size_t len = ftpc->pp.nfinal;
  if (ftpcode == 213) {
    if (buf && (len > 4)) {
      const char * start = &buf[4];
      const char * fdigit = (const void *)(memchr(start, '\x0d', len - 4));
      if (fdigit) {
        if (fdigit > start) {
          fdigit.-;
          if ((fdigit > start) && (*fdigit == '\x0a'))
            fdigit.-;
          while ((fdigit > start) && (((fdigit[-1]) >= '0') && ((fdigit[-1]) <= '9')))
            fdigit.-;
        }
      } else
        fdigit = start;
      if (curlx_str_number(&fdigit, &filesize, 9223372036854775807L))
        filesize = -1;
    }
  } else
    if (ftpcode == 550 && instate != FTP_STOR_SIZE) {
      Curl_failf(data, "The file does not exist");
      return CURLE_REMOTE_FILE_NOT_FOUND;
    }
  if (instate == FTP_SIZE) {
    if (filesize != -1) {
      char clbuf[128];
      int clbuflen = curl_msnprintf(clbuf, (sizeof((clbuf))), "Content-Length: %ld\x0d\x0a", filesize);
      result = client_write_header(data, clbuf, clbuflen);
      if (result)
        return result;
    }
    Curl_pgrsSetDownloadSize(data, filesize);
    result = ftp_state_rest(data, ftpc, ftp);
  } else
    if (instate == FTP_RETR_SIZE) {
      Curl_pgrsSetDownloadSize(data, filesize);
      result = ftp_state_retr(data, ftpc, ftp, filesize);
    } else
      if (instate == FTP_STOR_SIZE) {
        data->state.resume_from = filesize;
        result = ftp_state_ul_setup(data, ftpc, ftp, 1);
      }
  return result;
}

c_fn static CURLcode ftp_state_rest_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode, ftpstate instate) {
  CURLcode result = CURLE_OK;
  switch (instate) {
  case FTP_REST:
  default:
    if (ftpcode == 350) {
      char buffer[24] = { "Accept-ranges: bytes\x0d\x0a" };
      result = client_write_header(data, buffer, strlen(buffer));
      if (result)
        return result;
    }
  result = ftp_state_prepare_transfer(data, ftpc, ftp);
  break;
  case FTP_RETR_REST:
    if (ftpcode != 350) {
      Curl_failf(data, "Could not use REST");
      result = CURLE_FTP_COULDNT_USE_REST;
    } else {
      result = Curl_pp_sendf(data, &ftpc->pp, "RETR %s", ftpc->file);
      if (!result)
        ftp_state_low(data, ftpc, FTP_RETR);
    }
  break;
  }
  return result;
}

c_fn static CURLcode ftp_state_stor_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, int ftpcode) {
  CURLcode result = CURLE_OK;
  if (ftpcode >= 400) {
    Curl_failf(data, "Failed FTP upload: %0d", ftpcode);
    ftp_state_low(data, ftpc, FTP_STOP);
    return CURLE_UPLOAD_FAILED;
  }
  if (data->set.ftp_use_port) {
    _Bool connected;
    ftp_state_low(data, ftpc, FTP_STOP);
    result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &connected);
    if (result)
      return result;
    if (!connected) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Data conn was not available immediately");
      } while (0);
      ftpc->wait_data_conn = 1;
      return ftp_check_ctrl_on_data_wait(data, ftpc);
    }
    ftpc->wait_data_conn = 0;
  }
  return ftp_initiate_transfer(data, ftpc);
}

c_fn static CURLcode ftp_state_get_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, int ftpcode, ftpstate instate) {
  CURLcode result = CURLE_OK;
  if ((ftpcode == 150) || (ftpcode == 125)) {
    data->req.size = -1;
    if ((instate != FTP_LIST) && !data->state.prefer_ascii && !data->set.ignorecl && (ftp->downloadsize < 1)) {
      size_t len = curlx_dyn_len(&ftpc->pp.recvbuf);
      if (len >= 7) {
        size_t i;
        for (i = 0; i < len - 7; i++) {
          curl_off_t what;
          const char * buf = curlx_dyn_ptr(&ftpc->pp.recvbuf);
          const char * c = &buf[i];
          if (!curlx_str_number(&c, &what, 9223372036854775807L) && !curlx_str_single(&c, ' ') && !strncmp(c, "bytes", 5)) {
            data->req.size = what;
            break;
          }
        }
      }
    } else
      if (ftp->downloadsize > -1)
        data->req.size = ftp->downloadsize;
    if (data->req.size > data->req.maxdownload && data->req.maxdownload > 0)
      data->req.size = data->req.maxdownload;
    else
      if ((instate != FTP_LIST) && data->state.prefer_ascii)
        data->req.size = -1;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Maxdownload = %ld", data->req.maxdownload);
    } while (0);
    if (instate != FTP_LIST)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Getting file with size: %ld", data->req.size);
      } while (0);
    if (data->set.ftp_use_port) {
      _Bool connected;
      result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &connected);
      if (result)
        return result;
      if (!connected) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Data conn was not available immediately");
        } while (0);
        ftp_state_low(data, ftpc, FTP_STOP);
        ftpc->wait_data_conn = 1;
        return ftp_check_ctrl_on_data_wait(data, ftpc);
      }
      ftpc->wait_data_conn = 0;
    }
    return ftp_initiate_transfer(data, ftpc);
  } else {
    if ((instate == FTP_LIST) && (ftpcode == 450)) {
      ftp->transfer = PPTRANSFER_NONE;
      ftp_state_low(data, ftpc, FTP_STOP);
    } else {
      Curl_failf(data, "RETR response: %03d", ftpcode);
      return instate == FTP_RETR && ftpcode == 550 ? CURLE_REMOTE_FILE_NOT_FOUND : CURLE_FTP_COULDNT_RETR_FILE;
    }
  }
  return result;
}

c_fn static CURLcode ftp_state_loggedin(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  CURLcode result = CURLE_OK;
  if (Curl_conn_is_ssl(data->conn)) {
    result = Curl_pp_sendf(data, &ftpc->pp, "PBSZ %d", 0);
    if (!result)
      ftp_state_low(data, ftpc, FTP_PBSZ);
  } else {
    result = ftp_state_pwd(data, ftpc);
  }
  return result;
}

c_fn static _Bool ftp_has_ctrl(const char * string) {
  const unsigned char * s = (const unsigned char *)string;
  while (*s) {
    if (*s < 32)
      return 1;
    s++;
  }
  return 0;
}

c_fn static CURLcode ftp_state_user_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, int ftpcode) {
  CURLcode result = CURLE_OK;
  if ((ftpcode == 331) && (ftpc->state == FTP_USER)) {
    result = Curl_pp_sendf(data, &ftpc->pp, "PASS %s", ((data->conn->creds) ? (data->conn->creds)->passwd : ""));
    if (!result)
      ftp_state_low(data, ftpc, FTP_PASS);
  } else
    if (ftpcode / 100 == 2) {
      result = ftp_state_loggedin(data, ftpc);
    } else
      if (ftpcode == 332) {
        const char * account = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ACCOUNT));
        if (!account) {
          Curl_failf(data, "ACCT requested but none available");
          result = CURLE_LOGIN_DENIED;
        } else
          if (ftp_has_ctrl(account)) {
            Curl_failf(data, "Control byte in FTP account");
            result = CURLE_BAD_FUNCTION_ARGUMENT;
          } else {
            result = Curl_pp_sendf(data, &ftpc->pp, "ACCT %s", account);
            if (!result)
              ftp_state_low(data, ftpc, FTP_ACCT);
          }
      } else {
        const char * alt = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ALTERNATIVE_TO_USER));
        if (alt && !ftpc->ftp_trying_alternative) {
          if (ftp_has_ctrl(alt)) {
            Curl_failf(data, "Control byte in FTP alternative-to-user command");
            result = CURLE_BAD_FUNCTION_ARGUMENT;
          } else {
            result = Curl_pp_sendf(data, &ftpc->pp, "%s", alt);
            if (!result) {
              ftpc->ftp_trying_alternative = 1;
              ftp_state_low(data, ftpc, FTP_USER);
            }
          }
        } else {
          Curl_failf(data, "Access denied: %03d", ftpcode);
          result = CURLE_LOGIN_DENIED;
        }
      }
  return result;
}

c_fn static CURLcode ftp_state_acct_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, int ftpcode) {
  CURLcode result = CURLE_OK;
  if (ftpcode != 230) {
    Curl_failf(data, "ACCT rejected by server: %03d", ftpcode);
    result = CURLE_FTP_WEIRD_PASS_REPLY;
  } else
    result = ftp_state_loggedin(data, ftpc);
  return result;
}

c_fn static CURLcode ftp_pwd_resp(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, int ftpcode) {
  struct pingpong * pp = &ftpc->pp;
  CURLcode result;
  if (ftpcode == 257) {
    const char * ptr = curlx_dyn_ptr(&pp->recvbuf) + 4;
    _Bool entry_extracted = 0;
    struct dynbuf out;
    curlx_dyn_init(&out, 1000);
    while (*ptr != '\x0a' && *ptr != '\x00' && *ptr != '"')
      ptr++;
    if ('"' == *ptr) {
      for (ptr++; *ptr; ptr++) {
        if ('"' == *ptr) {
          if ('"' == ptr[1]) {
            result = curlx_dyn_addn(&out, &ptr[1], 1);
            ptr++;
          } else {
            if (curlx_dyn_len(&out))
              entry_extracted = 1;
            break;
          }
        } else {
          if ((((unsigned char)(*ptr) <= 31) || ((*ptr) == 127))) {
            curlx_dyn_free(&out);
            return CURLE_WEIRD_SERVER_REPLY;
          }
          result = curlx_dyn_addn(&out, ptr, 1);
        }
        if (result) {
          curlx_dyn_free(&out);
          return result;
        }
      }
    }
    if (entry_extracted) {
      char * dir = curlx_dyn_ptr(&out);
      if (!ftpc->server_os && dir[0] != '/') {
        result = Curl_pp_sendf(data, &ftpc->pp, "%s", "SYST");
        if (result) {
          curlx_dyn_free(&out);
          return result;
        }
      }
      Curl_cfree(ftpc->entrypath);
      ftpc->entrypath = dir;
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Entry path is '%s'", ftpc->entrypath);
      } while (0);
      Curl_cfree(data->state.most_recent_ftp_entrypath);
      data->state.most_recent_ftp_entrypath = Curl_cstrdup(ftpc->entrypath);
      if (!data->state.most_recent_ftp_entrypath)
        return CURLE_OUT_OF_MEMORY;
      if (!ftpc->server_os && dir[0] != '/') {
        ftp_state_low(data, ftpc, FTP_SYST);
        return CURLE_OK;
      }
    } else {
      curlx_dyn_free(&out);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Failed to figure out path");
      } while (0);
    }
  }
  ftp_state_low(data, ftpc, FTP_STOP);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] protocol connect phase DONE", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  return CURLE_OK;
}

c_global static const char *const ftpauth[2] = { "SSL", "TLS" };

c_fn static CURLcode ftp_wait_resp(struct Curl_easy * data, struct connectdata * conn, struct cf_ftp_ctx * ftpc, int ftpcode) {
  CURLcode result = CURLE_OK;
  if (ftpcode == 230) {
    if (ftpc->use_ssl <= 1L || Curl_conn_is_ssl(conn))
      return ftp_state_user_resp(data, ftpc, ftpcode);
  } else
    if (ftpcode != 220) {
      Curl_failf(data, "Got a %03d ftp-server response when 220 was expected", ftpcode);
      return CURLE_WEIRD_SERVER_REPLY;
    }
  if (ftpc->use_ssl && !Curl_conn_is_ssl(conn)) {
    ftpc->count3 = 0;
    switch ((long)data->set.ftpsslauth) {
    case 0L:
    case 1L:
      ftpc->count2 = 1;
    ftpc->count1 = 0;
    break;
    case 2L:
      ftpc->count2 = -1;
    ftpc->count1 = 1;
    break;
    default:
      Curl_failf(data, "unsupported parameter to CURLOPT_FTPSSLAUTH: %d", (int)data->set.ftpsslauth);
    return CURLE_UNKNOWN_OPTION;
    }
    result = Curl_pp_sendf(data, &ftpc->pp, "AUTH %s", ftpauth[ftpc->count1]);
    if (!result)
      ftp_state_low(data, ftpc, FTP_AUTH);
  } else
    result = ftp_state_user(data, ftpc, conn);
  return result;
}

c_fn static unsigned char ftp_use_ssl(struct connectdata * conn, struct cf_ftp_ctx * ftpc) {
  if (!ftpc->use_ssl && (conn->scheme->flags & (1 << 0)))
    return 3L;
  return ftpc->use_ssl;
}

c_fn static CURLcode ftp_pp_statemachine(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf = Curl_conn_get_first_cf(conn, &Curl_cft_ftp);
  struct cf_ftp_ctx * ftpc = cf ? cf->ctx : ((void *)0);
  struct FTP * ftp = Curl_meta_get(data, "meta:proto:ftp:easy");
  struct pingpong * pp;
  CURLcode result;
  int ftpcode;
  size_t nread = 0;
  if (!ftpc || !ftp)
    return CURLE_FAILED_INIT;
  pp = &ftpc->pp;
  if (pp->sendleft)
    return Curl_pp_flushsend(data, pp);
  result = ftp_readresp(data, ftpc, pp, &ftpcode, &nread);
  if (result || !ftpcode)
    return result;
  switch (ftpc->state) {
  case FTP_WAIT220:
    result = ftp_wait_resp(data, conn, ftpc, ftpcode);
  break;
  case FTP_AUTH:
    if (pp->overflow)
      return CURLE_WEIRD_SERVER_REPLY;
  if ((ftpcode == 234) || (ftpcode == 334)) {
    if (!Curl_conn_is_ssl(conn)) {
      result = Curl_ssl_cf_insert_after(cf, data, Curl_conn_get_origin(conn), Curl_conn_get_destination(conn));
      if (result) {
        return CURLE_USE_SSL_FAILED;
      }
    }
    conn->bits.ftp_use_data_ssl = 0;
    result = ftp_state_user(data, ftpc, conn);
  } else
    if (ftpc->count3 < 1) {
      ftpc->count3++;
      ftpc->count1 += ftpc->count2;
      result = Curl_pp_sendf(data, &ftpc->pp, "AUTH %s", ftpauth[ftpc->count1]);
    } else {
      if (ftpc->use_ssl > 1L)
        result = CURLE_USE_SSL_FAILED;
      else
        result = ftp_state_user(data, ftpc, conn);
    }
  break;
  case FTP_USER:
  case FTP_PASS:
    result = ftp_state_user_resp(data, ftpc, ftpcode);
  break;
  case FTP_ACCT:
    result = ftp_state_acct_resp(data, ftpc, ftpcode);
  break;
  case FTP_PBSZ:
    result = Curl_pp_sendf(data, &ftpc->pp, "PROT %c", ftp_use_ssl(conn, ftpc) == 2L ? 'C' : 'P');
  if (!result)
    ftp_state_low(data, ftpc, FTP_PROT);
  break;
  case FTP_PROT:
    if (ftpcode / 100 == 2)
      conn->bits.ftp_use_data_ssl = (ftp_use_ssl(conn, ftpc) != 2L);
    else
      if (ftp_use_ssl(conn, ftpc) > 2L)
        return CURLE_USE_SSL_FAILED;
  if (data->set.ftp_ccc) {
    result = Curl_pp_sendf(data, &ftpc->pp, "%s", "CCC");
    if (!result)
      ftp_state_low(data, ftpc, FTP_CCC);
  } else
    result = ftp_state_pwd(data, ftpc);
  break;
  case FTP_CCC:
    if (ftpcode < 500) {
      result = Curl_ssl_cfilter_remove(data, (data->set.ftp_ccc == (uint8_t)2L));
      if (result)
        Curl_failf(data, "Failed to clear the command channel (CCC)");
    }
  if (!result)
    result = ftp_state_pwd(data, ftpc);
  break;
  case FTP_PWD:
    result = ftp_pwd_resp(data, ftpc, ftpcode);
  break;
  case FTP_SYST:
    if (ftpcode == 215) {
      const char * ptr = curlx_dyn_ptr(&pp->recvbuf) + 4;
      const char * start;
      char * os;
      while (*ptr == ' ')
        ptr++;
      for (start = ptr; *ptr && *ptr != ' '; ptr++)
        ;
      os = curlx_memdup0(start, ptr - start);
      if (!os)
        return CURLE_OUT_OF_MEMORY;
      if (curl_strequal(os, "OS/400")) {
        result = Curl_pp_sendf(data, &ftpc->pp, "%s", "SITE NAMEFMT 1");
        if (result) {
          Curl_cfree(os);
          return result;
        }
        Curl_cfree(ftpc->server_os);
        ftpc->server_os = os;
        ftp_state_low(data, ftpc, FTP_NAMEFMT);
        break;
      }
      Curl_cfree(ftpc->server_os);
      ftpc->server_os = os;
    } else {
    }
  ftp_state_low(data, ftpc, FTP_STOP);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] protocol connect phase DONE", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  break;
  case FTP_NAMEFMT:
    if (ftpcode == 250) {
      ftp_state_pwd(data, ftpc);
      break;
    }
  ftp_state_low(data, ftpc, FTP_STOP);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] protocol connect phase DONE", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  break;
  case FTP_QUOTE:
  case FTP_POSTQUOTE:
  case FTP_RETR_PREQUOTE:
  case FTP_STOR_PREQUOTE:
  case FTP_LIST_PREQUOTE:
    if ((ftpcode >= 400) && !ftpc->count2) {
      Curl_failf(data, "QUOT command failed with %03d", ftpcode);
      result = CURLE_QUOTE_ERROR;
    } else
      result = ftp_state_quote(data, ftpc, ftp, 0, ftpc->state);
  break;
  case FTP_CWD:
    if (ftpcode / 100 != 2) {
      if (data->set.ftp_create_missing_dirs && ftpc->cwdcount && !ftpc->count2) {
        ftpc->count2++;
        ftpc->count3 = (data->set.ftp_create_missing_dirs == 2) ? 1 : 0;
        result = Curl_pp_sendf(data, &ftpc->pp, "MKD %.*s", pathlen(ftpc, ftpc->cwdcount - 1), pathpiece(ftpc, ftpc->cwdcount - 1));
        if (!result)
          ftp_state_low(data, ftpc, FTP_MKD);
      } else {
        Curl_failf(data, "Server denied you to change to the given directory");
        ftpc->cwdfail = 1;
        result = CURLE_REMOTE_ACCESS_DENIED;
      }
    } else {
      ftpc->count2 = 0;
      if (ftpc->cwdcount >= ftpc->dirdepth)
        result = ftp_state_mdtm(data, ftpc, ftp);
      else {
        ftpc->cwdcount++;
        result = Curl_pp_sendf(data, &ftpc->pp, "CWD %.*s", pathlen(ftpc, ftpc->cwdcount - 1), pathpiece(ftpc, ftpc->cwdcount - 1));
      }
    }
  break;
  case FTP_MKD:
    if ((ftpcode / 100 != 2) && !ftpc->count3.-) {
      Curl_failf(data, "Failed to MKD dir: %03d", ftpcode);
      result = CURLE_REMOTE_ACCESS_DENIED;
    } else {
      ftp_state_low(data, ftpc, FTP_CWD);
      result = Curl_pp_sendf(data, &ftpc->pp, "CWD %.*s", pathlen(ftpc, ftpc->cwdcount - 1), pathpiece(ftpc, ftpc->cwdcount - 1));
    }
  break;
  case FTP_MDTM:
    result = ftp_state_mdtm_resp(data, ftpc, ftp, ftpcode);
  break;
  case FTP_TYPE:
  case FTP_LIST_TYPE:
  case FTP_RETR_TYPE:
  case FTP_STOR_TYPE:
  case FTP_RETR_LIST_TYPE:
    result = ftp_state_type_resp(data, ftpc, ftp, ftpcode, ftpc->state);
  break;
  case FTP_SIZE:
  case FTP_RETR_SIZE:
  case FTP_STOR_SIZE:
    result = ftp_state_size_resp(data, ftpc, ftp, ftpcode, ftpc->state);
  break;
  case FTP_REST:
  case FTP_RETR_REST:
    result = ftp_state_rest_resp(data, ftpc, ftp, ftpcode, ftpc->state);
  break;
  case FTP_PRET:
    if (ftpcode != 200) {
      Curl_failf(data, "PRET command not accepted: %03d", ftpcode);
      return CURLE_FTP_PRET_FAILED;
    }
  result = ftp_state_use_pasv(data, ftpc, conn);
  break;
  case FTP_PASV:
    result = ftp_state_pasv_resp(data, ftpc, ftpcode);
  break;
  case FTP_PORT:
    result = ftp_state_port_resp(data, ftpc, ftp, ftpcode);
  break;
  case FTP_LIST:
  case FTP_RETR:
    result = ftp_state_get_resp(data, ftpc, ftp, ftpcode, ftpc->state);
  break;
  case FTP_STOR:
    result = ftp_state_stor_resp(data, ftpc, ftpcode);
  break;
  case FTP_STOP:
  default:
    ftp_state_low(data, ftpc, FTP_STOP);
  break;
  }
  return result;
}

c_fn static CURLcode ftp_multi_statemach(struct Curl_easy * data, _Bool * done) {
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  return ftpc ? ftp_statemach(data, ftpc, done) : CURLE_FAILED_INIT;
}

c_fn static CURLcode ftp_sendquote(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct Curl_frzn_strs * quote) {
  struct pingpong * pp = &ftpc->pp;
  size_t i;
  for (i = 0; i < ((quote) ? (quote)->n : 0); ++i) {
    const char * cmd = ((quote) && ((i) < (quote)->n) ? (quote)->strs[(i)].str : ((void *)0));
    if (cmd) {
      size_t nread;
      _Bool acceptfail = 0;
      CURLcode result;
      int ftpcode = 0;
      if (cmd[0] == '*') {
        cmd++;
        acceptfail = 1;
      }
      result = Curl_pp_sendf(data, &ftpc->pp, "%s", cmd);
      if (!result) {
        pp->response = *Curl_pgrs_now(data);
        result = getftpresponse(data, &nread, &ftpcode);
      }
      if (result)
        return result;
      if (!acceptfail && (ftpcode >= 400)) {
        Curl_failf(data, "QUOT string not accepted: %s", cmd);
        return CURLE_QUOTE_ERROR;
      }
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode ftp_done_status(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, CURLcode status, _Bool premature) {
  switch (status) {
  case CURLE_BAD_DOWNLOAD_RESUME:
  case CURLE_FTP_WEIRD_PASV_REPLY:
  case CURLE_FTP_PORT_FAILED:
  case CURLE_FTP_ACCEPT_FAILED:
  case CURLE_FTP_ACCEPT_TIMEOUT:
  case CURLE_FTP_COULDNT_SET_TYPE:
  case CURLE_FTP_COULDNT_RETR_FILE:
  case CURLE_PARTIAL_FILE:
  case CURLE_UPLOAD_FAILED:
  case CURLE_REMOTE_ACCESS_DENIED:
  case CURLE_FILESIZE_EXCEEDED:
  case CURLE_REMOTE_FILE_NOT_FOUND:
  case CURLE_WRITE_ERROR:
  case CURLE_OK:
    if (!premature)
      break;
  __c_fallthrough;
  default:
    ftpc->cwdfail = 1;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "FTP ended with bad error code");
  } while (0);
  Curl_conncontrol((data->conn), 1);
  return status;
  }
  return CURLE_OK;
}

c_fn static void ftp_done_wildcard(struct Curl_easy * data, struct cf_ftp_ctx * ftpc) {
  if (data->state.wildcardmatch) {
    if (data->set.chunk_end && ftpc->file) {
      struct Curl_mapi_guard guard;
      Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_chunk_end);
      data->set.chunk_end(data->set.wildcardptr);
      Curl_cbapi_leave(&guard);
      freedirs(ftpc);
    }
    ftpc->known_filesize = -1;
  }
}

c_fn static void ftp_done_path(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, CURLcode result) {
  struct connectdata * conn = data->conn;
  if (result) {
    Curl_conncontrol((conn), 1);
    do {
      Curl_cfree(ftpc->prevpath);
      (ftpc->prevpath) = ((void *)0);
    } while (0);
  } else {
    const char * rawPath = ftpc->rawpath;
    if (rawPath) {
      if ((data->set.ftp_filemethod == FTPFILE_NOCWD) && (rawPath[0] == '/'))
        ;
      else {
        size_t pathLen = strlen(ftpc->rawpath);
        Curl_cfree(ftpc->prevpath);
        if (!ftpc->cwdfail) {
          if (data->set.ftp_filemethod == FTPFILE_NOCWD)
            pathLen = 0;
          else
            pathLen -= ftpc->file ? strlen(ftpc->file) : 0;
          ftpc->prevpath = curlx_memdup0(rawPath, pathLen);
        } else
          ftpc->prevpath = ((void *)0);
      }
    }
    if (ftpc->prevpath)
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Remembering we are in directory \"%s\"", ftpc->prevpath);
      } while (0);
  }
}

c_fn static CURLcode ftp_done_secondary_socket(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, CURLcode result) {
  struct connectdata * conn = data->conn;
  if (ftpc->chain_data.cf) {
    if (!result && ftpc->dont_check && data->req.maxdownload > 0) {
      result = Curl_pp_sendf(data, &ftpc->pp, "%s", "ABOR");
      if (result) {
        Curl_failf(data, "Failure sending ABOR command: %s", curl_easy_strerror(result));
        Curl_conncontrol((conn), 1);
      }
    }
    ftp_close_chain_data(data, ftpc);
  }
  return result;
}

c_fn static CURLcode ftp_done_control_reply(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, CURLcode result, _Bool premature) {
  struct connectdata * conn = data->conn;
  size_t nread;
  int ftpcode;
  if (!result && (ftp->transfer == PPTRANSFER_BODY) && ftpc->pp.pending_resp && !premature) {
    ftpc->pp.response = *Curl_pgrs_now(data);
    result = getftpresponse(data, &nread, &ftpcode);
    if (!nread && (result == CURLE_OPERATION_TIMEDOUT)) {
      Curl_failf(data, "control connection looks dead");
      Curl_conncontrol((conn), 1);
    }
    if (result)
      return result;
    if (ftpc->dont_check && data->req.maxdownload > 0) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "partial download completed, closing connection");
      } while (0);
      Curl_conncontrol((conn), 1);
      return result;
    }
    if (!ftpc->dont_check) {
      switch (ftpcode) {
      case 226:
      case 250:
        break;
      case 552:
        Curl_failf(data, "Exceeded storage allocation");
      result = CURLE_REMOTE_DISK_FULL;
      break;
      default:
        Curl_failf(data, "server did not report OK, got %d", ftpcode);
      result = CURLE_PARTIAL_FILE;
      break;
      }
    }
  }
  return result;
}

c_fn static CURLcode ftp_done_check_partial(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, CURLcode result, _Bool premature) {
  if (result || premature)
    ;
  else
    if (data->state.upload) {
      if ((ftp->transfer == PPTRANSFER_BODY) && (data->state.infilesize != -1) && ((!data->set.crlf && !data->state.prefer_ascii && (data->state.infilesize != data->req.writebytecount)) || ((data->set.crlf || data->state.prefer_ascii) && (data->state.infilesize > data->req.writebytecount)))) {
        Curl_failf(data, "Uploaded unaligned file size (%ld out of %ld bytes)", data->req.writebytecount, data->state.infilesize);
        result = CURLE_PARTIAL_FILE;
      }
    } else {
      if ((data->req.size != -1) && (data->req.size != data->req.bytecount) && (data->req.maxdownload != data->req.bytecount)) {
        Curl_failf(data, "Received only partial file: %ld bytes", data->req.bytecount);
        result = CURLE_PARTIAL_FILE;
      } else
        if (!ftpc->dont_check && !data->req.bytecount && (data->req.size > 0)) {
          Curl_failf(data, "No data was received");
          result = CURLE_FTP_COULDNT_RETR_FILE;
        }
    }
  return result;
}

c_fn static CURLcode ftp_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  struct FTP * ftp = Curl_meta_get(data, "meta:proto:ftp:easy");
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  CURLcode result;
  if (!ftp || !ftpc)
    return CURLE_OK;
  result = ftp_done_status(data, ftpc, status, premature);
  ftp_done_wildcard(data, ftpc);
  ftp_done_path(data, ftpc, result);
  result = ftp_done_secondary_socket(data, ftpc, result);
  result = ftp_done_control_reply(data, ftpc, ftp, result, premature);
  result = ftp_done_check_partial(data, ftpc, ftp, result, premature);
  ftp->transfer = PPTRANSFER_BODY;
  ftpc->dont_check = 0;
  if (!status && !result && !premature && data->set.a.postquote)
    result = ftp_sendquote(data, ftpc, data->set.a.postquote);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] done, result=%d", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"), (int)result);
  } while (0);
  return result;
}

c_fn static CURLcode ftp_nb_type(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool ascii, ftpstate newstate) {
  CURLcode result;
  char want = (char)(ascii ? 'A' : 'I');
  if (ftpc->transfertype == want) {
    ftp_state_low(data, ftpc, newstate);
    return ftp_state_type_resp(data, ftpc, ftp, 200, newstate);
  }
  result = Curl_pp_sendf(data, &ftpc->pp, "TYPE %c", want);
  if (!result) {
    ftp_state_low(data, ftpc, newstate);
    ftpc->transfertype = want;
  }
  return result;
}

c_fn static CURLcode ftp_perform(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool * connected, _Bool * dophase_done) {
  CURLcode result = CURLE_OK;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "[%s] DO phase starts", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
  } while (0);
  if (data->req.no_body) {
    ftp->transfer = PPTRANSFER_INFO;
  }
  *dophase_done = 0;
  result = ftp_state_quote(data, ftpc, ftp, 1, FTP_QUOTE);
  if (result)
    return result;
  result = ftp_statemach(data, ftpc, dophase_done);
  *connected = Curl_cfchain_is_connected(&ftpc->chain_data);
  if (*connected)
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "[FTP] [%s] perform, DATA connection established", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
    } while (0);
  else
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] perform, awaiting DATA connect", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
    } while (0);
  if (*dophase_done)
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] DO phase is complete1", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
    } while (0);
  return result;
}

c_fn static void wc_data_dtor(void * ptr) {
  struct ftp_wc * ftpwc = ptr;
  if (ftpwc && ftpwc->parser)
    Curl_ftp_parselist_data_free(&ftpwc->parser);
  Curl_cfree(ftpwc);
}

c_fn static CURLcode init_wc_data(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  char * last_slash;
  char * path = ftp->path;
  struct WildcardData * wildcard = data->wildcard;
  CURLcode result = CURLE_OK;
  struct ftp_wc * ftpwc = ((void *)0);
  last_slash = strrchr(ftp->path, '/');
  if (last_slash) {
    last_slash++;
    if (last_slash[0] == '\x00') {
      wildcard->state = CURLWC_CLEAN;
      return ftp_parse_url_path(data, ftpc, ftp);
    }
    wildcard->pattern = Curl_cstrdup(last_slash);
    if (!wildcard->pattern)
      return CURLE_OUT_OF_MEMORY;
    last_slash[0] = '\x00';
  } else {
    if (path[0]) {
      wildcard->pattern = Curl_cstrdup(path);
      if (!wildcard->pattern)
        return CURLE_OUT_OF_MEMORY;
      path[0] = '\x00';
    } else {
      wildcard->state = CURLWC_CLEAN;
      return ftp_parse_url_path(data, ftpc, ftp);
    }
  }
  ftpwc = Curl_ccalloc(1, (sizeof(struct ftp_wc)));
  if (!ftpwc) {
    result = CURLE_OUT_OF_MEMORY;
    goto fail;
  }
  ftpwc->parser = Curl_ftp_parselist_data_alloc();
  if (!ftpwc->parser) {
    result = CURLE_OUT_OF_MEMORY;
    goto fail;
  }
  wildcard->ftpwc = ftpwc;
  wildcard->dtor = wc_data_dtor;
  if (data->set.ftp_filemethod == FTPFILE_NOCWD)
    data->set.ftp_filemethod = FTPFILE_MULTICWD;
  result = ftp_parse_url_path(data, ftpc, ftp);
  if (result) {
    goto fail;
  }
  wildcard->path = Curl_cstrdup(ftp->path);
  if (!wildcard->path) {
    result = CURLE_OUT_OF_MEMORY;
    goto fail;
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "Wildcard - Parsing started");
  } while (0);
  return CURLE_OK;
  fail:
  if (ftpwc) {
    Curl_ftp_parselist_data_free(&ftpwc->parser);
    Curl_cfree(ftpwc);
  }
  do {
    Curl_cfree(wildcard->pattern);
    (wildcard->pattern) = ((void *)0);
  } while (0);
  wildcard->dtor = 0;
  wildcard->ftpwc = ((void *)0);
  return result;
}

c_fn static CURLcode wc_statemach(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp) {
  struct WildcardData *const wildcard = data->wildcard;
  CURLcode result = CURLE_OK;
  for (; ; ) {
    switch (wildcard->state) {
    case CURLWC_INIT:
      result = init_wc_data(data, ftpc, ftp);
    if (wildcard->state == CURLWC_CLEAN)
      return result;
    wildcard->state = result ? CURLWC_ERROR : CURLWC_MATCHING;
    return result;
    case CURLWC_MATCHING:
      {
        struct ftp_wc * ftpwc = wildcard->ftpwc;
        wildcard->state = CURLWC_DOWNLOADING;
        if (Curl_ftp_parselist_geterror(ftpwc->parser)) {
          wildcard->state = CURLWC_CLEAN;
          continue;
        }
        if (Curl_llist_count(&wildcard->filelist) == 0) {
          wildcard->state = CURLWC_CLEAN;
          return CURLE_REMOTE_FILE_NOT_FOUND;
        }
        continue;
      }
    case CURLWC_DOWNLOADING:
      {
        struct Curl_llist_node * head = Curl_llist_head(&wildcard->filelist);
        struct curl_fileinfo * finfo = Curl_node_elem(head);
        char * tmp_path;
        char * enc = curl_easy_escape(((void *)0), finfo->filename, 0);
        if (!enc)
          return CURLE_OUT_OF_MEMORY;
        tmp_path = curl_maprintf("%s%s", wildcard->path, enc);
        curl_free(enc);
        if (!tmp_path)
          return CURLE_OUT_OF_MEMORY;
        Curl_cfree(ftp->pathalloc);
        ftp->pathalloc = ftp->path = tmp_path;
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Wildcard - START of \"%s\"", finfo->filename);
        } while (0);
        if (data->set.chunk_bgn) {
          long userresponse;
          struct Curl_mapi_guard guard;
          Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_chunk_bgn);
          userresponse = data->set.chunk_bgn(finfo, data->set.wildcardptr, (int)Curl_llist_count(&wildcard->filelist));
          Curl_cbapi_leave(&guard);
          switch (userresponse) {
          case 2:
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "Wildcard - \"%s\" skipped by user", finfo->filename);
            } while (0);
          wildcard->state = CURLWC_SKIP;
          continue;
          case 1:
            return CURLE_CHUNK_FAILED;
          }
        }
        if (finfo->filetype != CURLFILETYPE_FILE) {
          wildcard->state = CURLWC_SKIP;
          continue;
        }
        if (finfo->flags & (1 << 6))
          ftpc->known_filesize = finfo->size;
        result = ftp_parse_url_path(data, ftpc, ftp);
        if (result)
          return result;
        Curl_node_remove(Curl_llist_head(&wildcard->filelist));
        if (Curl_llist_count(&wildcard->filelist) == 0) {
          wildcard->state = CURLWC_CLEAN;
          return CURLE_OK;
        }
        return result;
      }
    case CURLWC_SKIP:
      {
        if (data->set.chunk_end) {
          struct Curl_mapi_guard guard;
          Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_chunk_end);
          data->set.chunk_end(data->set.wildcardptr);
          Curl_cbapi_leave(&guard);
        }
        Curl_node_remove(Curl_llist_head(&wildcard->filelist));
        wildcard->state = (Curl_llist_count(&wildcard->filelist) == 0) ? CURLWC_CLEAN : CURLWC_DOWNLOADING;
        continue;
      }
    case CURLWC_CLEAN:
      {
        struct ftp_wc * ftpwc = wildcard->ftpwc;
        result = CURLE_OK;
        if (ftpwc)
          result = Curl_ftp_parselist_geterror(ftpwc->parser);
        wildcard->state = result ? CURLWC_ERROR : CURLWC_DONE;
        return result;
      }
    case CURLWC_DONE:
    case CURLWC_ERROR:
    case CURLWC_CLEAR:
      if (wildcard->dtor) {
        wildcard->dtor(wildcard->ftpwc);
        wildcard->ftpwc = ((void *)0);
      }
    return result;
    }
  }
}

c_fn static CURLcode ftp_regular_transfer(struct Curl_easy * data, struct cf_ftp_ctx * ftpc, struct FTP * ftp, _Bool * dophase_done) {
  CURLcode result = CURLE_OK;
  _Bool connected = 0;
  data->req.size = -1;
  Curl_pgrsReset(data);
  result = ftp_perform(data, ftpc, ftp, &connected, dophase_done);
  if (!result) {
    if (!*dophase_done)
      return CURLE_OK;
    result = ftp_dophase_done(data, ftpc, ftp, connected);
    if (result)
      return result;
  } else
    freedirs(ftpc);
  return result;
}

c_fn static CURLcode ftp_do(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  struct FTP * ftp = Curl_meta_get(data, "meta:proto:ftp:easy");
  *done = 0;
  if (!ftpc || !ftp)
    return CURLE_FAILED_INIT;
  ftpc->wait_data_conn = 0;
  {
    struct Curl_cwriter * ftp_lc_writer;
    result = Curl_cwriter_create(&ftp_lc_writer, data, &ftp_cw_lc, CURL_CW_CONTENT_DECODE);
    if (result)
      return result;
    result = Curl_cwriter_add(data, ftp_lc_writer);
    if (result) {
      Curl_cwriter_free(data, ftp_lc_writer);
      return result;
    }
  }
  if (data->state.wildcardmatch) {
    result = wc_statemach(data, ftpc, ftp);
    if (data->wildcard->state == CURLWC_SKIP || data->wildcard->state == CURLWC_DONE) {
      return CURLE_OK;
    }
    if (result)
      return result;
  } else {
    result = ftp_parse_url_path(data, ftpc, ftp);
    if (result)
      return result;
  }
  result = ftp_regular_transfer(data, ftpc, ftp, done);
  return result;
}

c_fn static CURLcode ftp_doing(struct Curl_easy * data, _Bool * dophase_done) {
  struct cf_ftp_ctx * ftpc = ftp_get_cf_ctx(data->conn);
  struct FTP * ftp = Curl_meta_get(data, "meta:proto:ftp:easy");
  CURLcode result;
  if (!ftpc || !ftp)
    return CURLE_FAILED_INIT;
  result = ftp_statemach(data, ftpc, dophase_done);
  if (result)
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
        Curl_trc_ftp(data, "[%s] DO phase failed", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
    } while (0);
  else
    if (*dophase_done) {
      result = ftp_dophase_done(data, ftpc, ftp, 0);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
          Curl_trc_ftp(data, "[%s] DO phase is complete2", ((ftpc) ? ftp_state_names[(ftpc)->state] : "???"));
      } while (0);
    }
  return result;
}

c_fn static void ftp_easy_dtor(const void * key, size_t klen, void * entry) {
  struct FTP * ftp = entry;
  (void)key;
  (void)klen;
  do {
    Curl_cfree(ftp->pathalloc);
    (ftp->pathalloc) = ((void *)0);
  } while (0);
  Curl_cfree(ftp);
}

c_fn static void type_url_check(struct Curl_easy * data, struct FTP * ftp) {
  size_t len = strlen(ftp->path);
  if ((len >= 7) && !memcmp(&ftp->path[len - 7], ";type=", 6)) {
    char * type = &ftp->path[len - 7];
    char command = Curl_raw_toupper(type[6]);
    *type = 0;
    switch (command) {
    case 'A':
      data->state.prefer_ascii = 1;
    break;
    case 'D':
      data->state.list_only = 1;
    break;
    case 'I':
    default:
      data->state.prefer_ascii = 0;
    break;
    }
  }
}

c_fn static void cf_ftp_ctx_free(struct cf_ftp_ctx * ctx, struct Curl_easy * data) {
  if (ctx) {
    Curl_cfchain_cleanup(&ctx->chain_data, data);
    freedirs(ctx);
    Curl_cfree(ctx->account);
    Curl_cfree(ctx->alternative_to_user);
    Curl_cfree(ctx->entrypath);
    Curl_cfree(ctx->prevpath);
    Curl_cfree(ctx->server_os);
    Curl_pp_disconnect(&ctx->pp);
    Curl_cfree(ctx);
  }
}

c_fn static struct cf_ftp_ctx * cf_ftp_ctx_create(struct Curl_easy * data, struct connectdata * conn) {
  struct cf_ftp_ctx * ftpc = Curl_ccalloc(1, (sizeof((*ftpc))));
  if (!ftpc)
    return ((void *)0);
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ACCOUNT))) {
    ftpc->account = Curl_cstrdup(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ACCOUNT)));
    if (!ftpc->account) {
      cf_ftp_ctx_free(ftpc, data);
      return ((void *)0);
    }
  }
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ALTERNATIVE_TO_USER))) {
    ftpc->alternative_to_user = Curl_cstrdup(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ALTERNATIVE_TO_USER)));
    if (!ftpc->alternative_to_user) {
      cf_ftp_ctx_free(ftpc, data);
      return ((void *)0);
    }
  }
  Curl_cfchain_init(&ftpc->chain_data, conn, 0);
  ftpc->known_filesize = -1;
  ftpc->use_ssl = data->set.use_ssl;
  ftpc->ccc = data->set.ftp_ccc;
  Curl_pp_init(&ftpc->pp, Curl_pgrs_now(data));
  do {
    (&ftpc->pp)->statemachine = ftp_pp_statemachine;
    (&ftpc->pp)->endofresp = ftp_endofresp;
  } while (0);
  ftp_state_low(data, ftpc, FTP_WAIT220);
  return ftpc;
}

c_fn static void cf_ftp_destroy(struct Curl_cfilter * cf, struct Curl_easy * data) {
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "destroy");
  } while (0);
  cf_ftp_ctx_free(cf->ctx, data);
}

c_fn static CURLcode cf_ftp_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct cf_ftp_ctx * ctx = cf->ctx;
  CURLcode result;
  do {
  } while (0);
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  result = cf->next->cft->do_connect(cf->next, data, done);
  if (result || !*done)
    return result;
  result = ftp_statemach(data, ctx, done);
  if (!result && *done) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "connected");
    } while (0);
    cf->connected = 1;
  }
  return result;
}

c_fn static CURLcode cf_ftp_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t blen, _Bool eos, size_t * pnwritten) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  CURLcode result;
  if (!cf->connected) {
    result = cf->next ? cf->next->cft->do_send(cf->next, data, buf, blen, eos, pnwritten) : CURLE_SEND_ERROR;
    goto out;
  }
  if (!ftpc->chain_data.cf) {
    result = ftpc->data_shutdown ? CURLE_SEND_ERROR : CURLE_AGAIN;
    goto out;
  }
  data_shutdown:
  *pnwritten = 0;
  if (ftpc->data_shutdown) {
    _Bool done = 0;
    result = Curl_cshutdn_cfchain_try_once(data, &ftpc->chain_data, &done);
    if (!result && !done) {
      result = CURLE_AGAIN;
      goto out;
    }
    Curl_cfchain_reset(&ftpc->chain_data, data);
    *pnwritten = blen;
    result = CURLE_OK;
    goto out;
  } else
    if (!ftpc->chain_data.cf->connected) {
      _Bool connected;
      result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &connected);
      if (result)
        goto out;
      if (!connected) {
        result = CURLE_AGAIN;
        goto out;
      }
    }
  result = ftpc->chain_data.cf->cft->do_send(ftpc->chain_data.cf, data, buf, blen, eos, pnwritten);
  if (result)
    return result;
  else
    if (eos && (*pnwritten == blen)) {
      ftpc->data_shutdown = 1;
      goto data_shutdown;
    }
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "send(len=%zu, eos=%d) -> %d, %zu", blen, eos, (int)result, *pnwritten);
  } while (0);
  return result;
}

c_fn static CURLcode cf_ftp_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t blen, size_t * pnread) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  CURLcode result;
  *pnread = 0;
  if (!cf->connected) {
    result = cf->next ? cf->next->cft->do_recv(cf->next, data, buf, blen, pnread) : CURLE_RECV_ERROR;
    goto out;
  }
  if (!ftpc->chain_data.cf) {
    result = ftpc->data_shutdown ? CURLE_RECV_ERROR : CURLE_AGAIN;
    goto out;
  }
  data_shutdown:
  if (ftpc->data_shutdown) {
    _Bool done = 0;
    result = Curl_cshutdn_cfchain_try_once(data, &ftpc->chain_data, &done);
    if (!result && !done)
      result = CURLE_AGAIN;
    else {
      Curl_cfchain_reset(&ftpc->chain_data, data);
    }
    goto out;
  } else
    if (!ftpc->chain_data.cf->connected) {
      _Bool connected;
      result = Curl_cfchain_connect(data, &ftpc->chain_data, 0, &connected);
      if (result)
        goto out;
      if (!connected) {
        result = CURLE_AGAIN;
        goto out;
      }
    }
  result = ftpc->chain_data.cf->cft->do_recv(ftpc->chain_data.cf, data, buf, blen, pnread);
  if (!result && !*pnread) {
    ftpc->data_shutdown = 1;
    goto data_shutdown;
  }
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "recv(len=%zu) -> %d, %zu", blen, (int)result, *pnread);
  } while (0);
  return result;
}

c_fn static CURLcode cf_ftp_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  CURLcode result;
  (void)data;
  *done = 0;
  if (ftpc && ftpc->chain_data.cf)
    ftp_close_chain_data(data, ftpc);
  if (!cf->connected || !ftpc || data->conn->bits.close || cf->shutdown) {
    *done = 1;
    return CURLE_OK;
  }
  result = ftp_statemach(data, ftpc, done);
  cf->shutdown = (result || *done);
  return result;
}

c_fn static CURLcode cf_ftp_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  CURLcode result = CURLE_OK;
  _Bool want_recv;
  _Bool want_send;
  if (!ftpc)
    return CURLE_OK;
  if (ftpc->chain_data.cf) {
    if (ftpc->chain_data.cf->connected) {
      Curl_pollset_check(data, ps, cf->chain->sock, &want_recv, &want_send);
      if (ftpc->chain_data.sock != (-1)) {
        if (want_send)
          result = Curl_pollset_change(data, ps, ftpc->chain_data.sock, 2, 0);
        if (!result && want_recv)
          result = Curl_pollset_change(data, ps, ftpc->chain_data.sock, 1, 0);
        if (result)
          return result;
      }
    }
    result = Curl_cfchain_adjust_pollset(data, &ftpc->chain_data, ps);
    if (result)
      return result;
  }
  if (cf->chain->sock == (-1))
    return CURLE_OK;
  else
    if (ftpc->pp.sendleft)
      return Curl_pollset_change(data, ps, cf->chain->sock, 1 | 2, 0);
    else
      return Curl_pollset_change(data, ps, cf->chain->sock, 1, 2);
}

c_fn static CURLcode cf_ftp_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  CURLcode result = CURLE_OK;
  if (ftpc->chain_data.cf) {
    result = Curl_conn_cf_cntrl(ftpc->chain_data.cf, data, 0, event, arg1, arg2);
    if (result && (result != CURLE_AGAIN))
      goto out;
    result = CURLE_OK;
  }
  out:
  return result;
}

c_fn static CURLcode cf_ftp_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  if (ftpc->chain_data.cf) {
    switch (query) {
    case 7:
      if (Curl_cfchain_needs_flush(data, &ftpc->chain_data)) {
        *pres1 = 1;
        return CURLE_OK;
      }
    break;
    default:
      break;
    }
  }
  return cf->next ? cf->next->cft->query(cf->next, data, query, pres1, pres2) : CURLE_UNKNOWN_OPTION;
}

c_fn static _Bool cf_ftp_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data) {
  struct cf_ftp_ctx * ftpc = cf->ctx;
  if (ftpc->chain_data.cf && Curl_cfchain_data_pending(((void *)(uintptr_t)(const void *)(data)), &ftpc->chain_data))
    return 1;
  return cf->next ? cf->next->cft->has_data_pending(cf->next, data) : 0;
}

c_global struct Curl_cftype Curl_cft_ftp = {
  "FTP", (1 << 8), 0, cf_ftp_destroy, cf_ftp_connect, cf_ftp_shutdown, cf_ftp_adjust_pollset, cf_ftp_data_pending,
  cf_ftp_send, cf_ftp_recv, cf_ftp_cntrl, Curl_cf_def_conn_is_alive, Curl_cf_def_conn_keep_alive, cf_ftp_query
};

c_fn static struct cf_ftp_ctx * ftp_get_cf_ctx(struct connectdata * conn) {
  struct Curl_cfilter * cf = Curl_conn_get_first_cf(conn, &Curl_cft_ftp);
  return cf ? cf->ctx : ((void *)0);
}

c_fn static CURLcode cf_ftp_ctl_send(struct Curl_easy * data, void * io_user_data, char * buf, size_t blen, _Bool eos, size_t * pnwritten) {
  struct Curl_cfilter * cf = io_user_data;
  if (cf->next) {
    if (!cf->next->connected) {
      _Bool connected;
      CURLcode result = Curl_conn_cf_connect(cf->next, data, &connected);
      if (result)
        return result;
      if (!connected)
        return CURLE_AGAIN;
    }
    return cf->next->cft->do_send(cf->next, data, (uint8_t *)buf, blen, eos, pnwritten);
  }
  *pnwritten = 0;
  return CURLE_RECV_ERROR;
}

c_fn static CURLcode cf_ftp_ctl_recv(struct Curl_easy * data, void * io_user_data, char * buf, size_t blen, size_t * pnread) {
  struct Curl_cfilter * cf = io_user_data;
  if (cf->next) {
    if (!cf->next->connected) {
      _Bool connected;
      CURLcode result = Curl_conn_cf_connect(cf->next, data, &connected);
      if (result)
        return result;
      if (!connected)
        return CURLE_AGAIN;
    }
    return cf->next->cft->do_recv(cf->next, data, buf, blen, pnread);
  }
  *pnread = 0;
  return CURLE_SEND_ERROR;
}

c_fn static CURLcode cf_ftp_ctl_poll(struct Curl_easy * data, void * io_user_data, _Bool want_send, _Bool want_recv, timediff_t timeout_ms) {
  struct Curl_cfilter * cf = io_user_data;
  if (!cf->next)
    return CURLE_FAILED_INIT;
  if (cf->next->cft->has_data_pending(cf->next, data))
    return CURLE_OK;
  else {
    curl_socket_t sock = cf->chain->sock;
    int rc = Curl_socket_check(want_recv ? sock : (-1), want_send ? sock : (-1), timeout_ms);
    if (rc == -1) {
      Curl_failf(data, "select/poll error");
      return want_send ? CURLE_SEND_ERROR : CURLE_RECV_ERROR;
    }
    return rc ? CURLE_OK : CURLE_AGAIN;
  }
}

c_fn static CURLcode cf_ftp_create(struct Curl_cfilter * * pcf, struct Curl_easy * data) {
  struct Curl_cfilter * cf = ((void *)0);
  struct cf_ftp_ctx * ctx;
  CURLcode result;
  (void)data;
  ctx = cf_ftp_ctx_create(data, data->conn);
  if (!ctx) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  result = Curl_cf_create(&cf, &Curl_cft_ftp, ctx);
  if (result)
    goto out;
  Curl_pp_set_io(&ctx->pp, cf_ftp_ctl_send, cf_ftp_ctl_recv, cf_ftp_ctl_poll, cf);
  ctx = ((void *)0);
  out:
  cf_ftp_ctx_free(ctx, data);
  *pcf = result ? ((void *)0) : cf;
  return result;
}

c_fn static CURLcode ftp_setup_connection(struct Curl_easy * data, struct connectdata * conn) {
  struct FTP * ftp;
  CURLcode result = CURLE_OK;
  (void)conn;
  ftp = Curl_ccalloc(1, (sizeof((*ftp))));
  if (!ftp || Curl_meta_set(data, "meta:proto:ftp:easy", ftp, ftp_easy_dtor))
    return CURLE_OUT_OF_MEMORY;
  ftp->path = &data->state.up.path[1];
  type_url_check(data, ftp);
  ftp->transfer = PPTRANSFER_BODY;
  ftp->downloadsize = 0;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ftp)->log_level >= 1))
      Curl_trc_ftp(data, "setup connection -> %d", (int)result);
  } while (0);
  return result;
}

c_fn static CURLcode ftp_setup_filters(struct Curl_easy * data, struct Curl_cfilter * cf_at) {
  struct Curl_cfilter * cf;
  CURLcode result = CURLE_OK;
  if (cf_at->chain->primary) {
    result = cf_ftp_create(&cf, data);
    if (!result)
      Curl_conn_cf_insert_after(cf_at, cf);
  }
  return result;
}

c_fn _Bool Curl_ftp_conn_matches(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf;
  struct cf_ftp_ctx * cftpc;
  if (!(data->state.origin->scheme->family & ((1L << 2) | (1L << 3))))
    return 0;
  cf = Curl_conn_get_first_cf(conn, &Curl_cft_ftp);
  if (!cf || !cf->ctx)
    return 0;
  cftpc = cf->ctx;
  if ((data->set.ftp_ccc != cftpc->ccc) || Curl_timestrcmp(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ACCOUNT)), cftpc->account) || Curl_timestrcmp(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTP_ALTERNATIVE_TO_USER)), cftpc->alternative_to_user))
    return 0;
  switch (data->set.use_ssl) {
  case 1L:
    return (cftpc->use_ssl != 0L);
  default:
    return (data->set.use_ssl == cftpc->use_ssl);
  }
}

c_fn static CURLcode ftp_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  return Curl_pollset_change(data, ps, data->conn->chain.sock, 1, 0);
}

c_global const struct Curl_protocol Curl_protocol_ftp = {
  ftp_setup_connection, ftp_setup_filters, ftp_do, ftp_done, ftp_do_more, 0, ftp_multi_statemach, ftp_doing,
  ftp_pollset, ftp_pollset, ftp_pollset, 0, 0, 0, 0, 0,
  0, 0
};

c_tu_end sourceTU

end Curl.Lib.Ftp
