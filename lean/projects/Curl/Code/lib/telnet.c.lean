import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Telnet

open C99

c_tu_begin sourceTU "lib/telnet.c"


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

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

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

c_proto void curlx_dyn_reset(struct dynbuf * s);

c_proto unsigned char * curlx_dyn_uptr(const struct dynbuf * s);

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

c_global extern const struct Curl_protocol Curl_protocol_telnet;

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void Curl_meta_remove(struct Curl_easy * data, const char * key);

c_proto void * Curl_meta_get(struct Curl_easy * data, const char * key);

c_proto void Curl_xfer_setup_nop(struct Curl_easy * data);

c_proto CURLcode Curl_xfer_send(struct Curl_easy * data, const void * buf, size_t blen, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_xfer_recv(struct Curl_easy * data, char * buf, size_t blen, size_t * pnrcvd);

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

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto void Curl_pgrs_download_inc(struct Curl_easy * data, size_t delta);

c_proto void Curl_pgrs_upload_inc(struct Curl_easy * data, size_t delta);

c_proto CURLcode Curl_pgrsUpdate(struct Curl_easy * data);

c_global static const char *const telnetoptions[40] = {
  "BINARY", "ECHO", "RCP", "SUPPRESS GO AHEAD", "NAME", "STATUS", "TIMING MARK", "RCTE",
  "NAOL", "NAOP", "NAOCRD", "NAOHTS", "NAOHTD", "NAOFFD", "NAOVTS", "NAOVTD",
  "NAOLFD", "EXTEND ASCII", "LOGOUT", "BYTE MACRO", "DE TERMINAL", "SUPDUP", "SUPDUP OUTPUT", "SEND LOCATION",
  "TERM TYPE", "END OF RECORD", "TACACS UID", "OUTPUT MARKING", "TTYLOC", "3270 REGIME", "X3 PAD", "NAWS",
  "TERM SPEED", "LFLOW", "LINEMODE", "XDISPLOC", "OLD-ENVIRON", "AUTHENTICATION", "ENCRYPT", "NEW-ENVIRON"
};

c_global static const char *const telnetcmds[20] = {
  "EOF", "SUSP", "ABORT", "EOR", "SE", "NOP", "DMARK", "BRK",
  "IP", "AO", "AYT", "EC", "EL", "GA", "SB", "WILL",
  "WONT", "DO", "DONT", "IAC"
};

c_proto timediff_t Curl_timeleft_ms(struct Curl_easy * data);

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

c_typedef enum { CURL_TS_DATA = 0, CURL_TS_IAC, CURL_TS_WILL, CURL_TS_WONT, CURL_TS_DO, CURL_TS_DONT, CURL_TS_CR, CURL_TS_SB, CURL_TS_SE } TelnetReceive;

c_struct TELNET {
  int please_negotiate;
  int already_negotiated;
  int us[256];
  int usq[256];
  int us_preferred[256];
  int him[256];
  int himq[256];
  int him_preferred[256];
  int subnegotiation[256];
  const char * subopt_ttype;
  const char * subopt_xdisploc;
  unsigned short subopt_wsx;
  unsigned short subopt_wsy;
  TelnetReceive telrcv_state;
  struct curl_slist * telnet_vars;
  struct dynbuf out;
  unsigned char subbuffer[512];
  unsigned char * subpointer;
  unsigned char * subend;
};

c_fn static void printoption(struct Curl_easy * data, const char * direction, int cmd, int option) {
  if (data->set.verbose) {
    if (cmd == 255) {
      if ((((unsigned int)(option) >= 236) && ((unsigned int)(option) <= 255)))
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "%s IAC %s", direction, telnetcmds[(option) - 236]);
        } while (0);
      else
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "%s IAC %d", direction, option);
        } while (0);
    } else {
      const char * fmt = (cmd == 251) ? "WILL" : (cmd == 252) ? "WONT" : (cmd == 253) ? "DO" : (cmd == 254) ? "DONT" : 0;
      if (fmt) {
        const char * opt;
        if (((option) <= 39))
          opt = telnetoptions[option];
        else
          if (option == 255)
            opt = "EXOPL";
          else
            opt = ((void *)0);
        if (opt)
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "%s %s %s", direction, fmt, opt);
          } while (0);
        else
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "%s %s %d", direction, fmt, option);
          } while (0);
      } else
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "%s %d %d", direction, cmd, option);
        } while (0);
    }
  }
}

c_fn static void telnet_easy_dtor(const void * key, size_t klen, void * entry) {
  struct TELNET * tn = entry;
  (void)key;
  (void)klen;
  curl_slist_free_all(tn->telnet_vars);
  curlx_dyn_free(&tn->out);
  Curl_cfree(tn);
}

c_fn static CURLcode init_telnet(struct Curl_easy * data) {
  struct TELNET * tn;
  tn = Curl_ccalloc(1, (sizeof(struct TELNET)));
  if (!tn)
    return CURLE_OUT_OF_MEMORY;
  curlx_dyn_init(&tn->out, 65535);
  tn->telrcv_state = CURL_TS_DATA;
  (tn)->subpointer = (tn)->subbuffer;
  tn->us_preferred[3] = 1;
  tn->him_preferred[3] = 1;
  tn->us_preferred[0] = 1;
  tn->him_preferred[0] = 1;
  tn->him_preferred[1] = 1;
  tn->subnegotiation[31] = 1;
  return Curl_meta_set(data, "meta:proto:telnet:easy", tn, telnet_easy_dtor);
}

c_fn static void send_negotiation(struct Curl_easy * data, int cmd, int option) {
  unsigned char buf[3];
  size_t nwritten;
  CURLcode result;
  buf[0] = 255;
  buf[1] = (unsigned char)cmd;
  buf[2] = (unsigned char)option;
  result = Curl_xfer_send(data, buf, 3, 0, &nwritten);
  if (result)
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
  printoption(data, "SENT", cmd, option);
}

c_fn static void set_remote_option(struct Curl_easy * data, struct TELNET * tn, int option, int newstate) {
  if (newstate == 1) {
    switch (tn->him[option]) {
    case 0:
      tn->him[option] = 2;
    send_negotiation(data, 253, option);
    break;
    case 1:
      break;
    case 3:
      switch (tn->himq[option]) {
      case 0:
        tn->himq[option] = 1;
      break;
      case 1:
        break;
      }
    break;
    case 2:
      switch (tn->himq[option]) {
      case 0:
        break;
      case 1:
        tn->himq[option] = 0;
      break;
      }
    break;
    }
  } else {
    switch (tn->him[option]) {
    case 0:
      break;
    case 1:
      tn->him[option] = 3;
    send_negotiation(data, 254, option);
    break;
    case 3:
      switch (tn->himq[option]) {
      case 0:
        break;
      case 1:
        tn->himq[option] = 0;
      break;
      }
    break;
    case 2:
      switch (tn->himq[option]) {
      case 0:
        tn->himq[option] = 1;
      break;
      case 1:
        break;
      }
    break;
    }
  }
}

c_fn static void set_local_option(struct Curl_easy * data, struct TELNET * tn, int option, int newstate) {
  if (newstate == 1) {
    switch (tn->us[option]) {
    case 0:
      tn->us[option] = 2;
    send_negotiation(data, 251, option);
    break;
    case 1:
      break;
    case 3:
      switch (tn->usq[option]) {
      case 0:
        tn->usq[option] = 1;
      break;
      case 1:
        break;
      }
    break;
    case 2:
      switch (tn->usq[option]) {
      case 0:
        break;
      case 1:
        tn->usq[option] = 0;
      break;
      }
    break;
    }
  } else {
    switch (tn->us[option]) {
    case 0:
      break;
    case 1:
      tn->us[option] = 3;
    send_negotiation(data, 252, option);
    break;
    case 3:
      switch (tn->usq[option]) {
      case 0:
        break;
      case 1:
        tn->usq[option] = 0;
      break;
      }
    break;
    case 2:
      switch (tn->usq[option]) {
      case 0:
        tn->usq[option] = 1;
      break;
      case 1:
        break;
      }
    break;
    }
  }
}

c_fn static void telnet_negotiate(struct Curl_easy * data, struct TELNET * tn) {
  int i;
  for (i = 0; i < 40; i++) {
    if (i == 1)
      continue;
    if (tn->us_preferred[i] == 1)
      set_local_option(data, tn, i, 1);
    if (tn->him_preferred[i] == 1)
      set_remote_option(data, tn, i, 1);
  }
}

c_fn static void rec_will(struct Curl_easy * data, struct TELNET * tn, int option) {
  switch (tn->him[option]) {
  case 0:
    if (tn->him_preferred[option] == 1) {
      tn->him[option] = 1;
      send_negotiation(data, 253, option);
    } else
      send_negotiation(data, 254, option);
  break;
  case 1:
    break;
  case 3:
    switch (tn->himq[option]) {
    case 0:
      tn->him[option] = 0;
    break;
    case 1:
      tn->him[option] = 1;
    tn->himq[option] = 0;
    break;
    }
  break;
  case 2:
    switch (tn->himq[option]) {
    case 0:
      tn->him[option] = 1;
    break;
    case 1:
      tn->him[option] = 3;
    tn->himq[option] = 0;
    send_negotiation(data, 254, option);
    break;
    }
  break;
  }
}

c_fn static void rec_wont(struct Curl_easy * data, struct TELNET * tn, int option) {
  switch (tn->him[option]) {
  case 0:
    break;
  case 1:
    tn->him[option] = 0;
  send_negotiation(data, 254, option);
  break;
  case 3:
    switch (tn->himq[option]) {
    case 0:
      tn->him[option] = 0;
    break;
    case 1:
      tn->him[option] = 2;
    tn->himq[option] = 0;
    send_negotiation(data, 253, option);
    break;
    }
  break;
  case 2:
    switch (tn->himq[option]) {
    case 0:
      tn->him[option] = 0;
    break;
    case 1:
      tn->him[option] = 0;
    tn->himq[option] = 0;
    break;
    }
  break;
  }
}

c_fn static void printsub(struct Curl_easy * data, int direction, const unsigned char * pointer, size_t length) {
  if (data->set.verbose) {
    unsigned int i = 0;
    if (direction) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "%s IAC SB ", (direction == '<') ? "RCVD" : "SENT");
      } while (0);
      if (length >= 3) {
        int j;
        i = pointer[length - 2];
        j = pointer[length - 1];
        if (i != 255 || j != 240) {
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "(terminated by ");
          } while (0);
          if (((i) <= 39))
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "%s ", telnetoptions[i]);
            } while (0);
          else
            if ((((unsigned int)(i) >= 236) && ((unsigned int)(i) <= 255)))
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "%s ", telnetcmds[(i) - 236]);
              } while (0);
            else
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "%u ", i);
              } while (0);
          if (((j) <= 39))
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "%s", telnetoptions[j]);
            } while (0);
          else
            if ((((unsigned int)(j) >= 236) && ((unsigned int)(j) <= 255)))
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "%s", telnetcmds[(j) - 236]);
              } while (0);
            else
              do {
                if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                  Curl_infof(data, "%d", j);
              } while (0);
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, ", not IAC SE) ");
          } while (0);
        }
      }
      if (length >= 2)
        length -= 2;
      else
        return;
    }
    if (length <= 1) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "(Empty suboption?)");
      } while (0);
      return;
    }
    if (((pointer[0]) <= 39)) {
      switch (pointer[0]) {
      case 24:
      case 35:
      case 39:
      case 31:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "%s", telnetoptions[pointer[0]]);
        } while (0);
      break;
      default:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "%s (unsupported)", telnetoptions[pointer[0]]);
        } while (0);
      break;
      }
    } else
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "%d (unknown)", pointer[0]);
      } while (0);
    switch (pointer[0]) {
    case 31:
      if (length > 4)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Width: %d ; Height: %d", (pointer[1] << 8) | pointer[2], (pointer[3] << 8) | pointer[4]);
        } while (0);
    break;
    default:
      switch (pointer[1]) {
      case 0:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " IS");
        } while (0);
      break;
      case 1:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " SEND");
        } while (0);
      break;
      case 2:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " INFO/REPLY");
        } while (0);
      break;
      case 3:
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " NAME");
        } while (0);
      break;
      }
    switch (pointer[0]) {
    case 24:
    case 35:
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, " \"%.*s\"", (int)((length > 2) ? (length - 2) : 0), &pointer[2]);
      } while (0);
    break;
    case 39:
      if (pointer[1] == 0) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " ");
        } while (0);
        for (i = 3; i < length; i++) {
          switch (pointer[i]) {
          case 0:
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, ", ");
            } while (0);
          break;
          case 1:
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, " = ");
            } while (0);
          break;
          default:
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "%c", pointer[i]);
            } while (0);
          break;
          }
        }
      }
    break;
    default:
      for (i = 2; i < length; i++)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, " %.2x", pointer[i]);
        } while (0);
    break;
    }
    }
  }
}

c_fn static CURLcode send_telnet_data(struct Curl_easy * data, struct TELNET * tn, const char * buffer, ssize_t nread) {
  size_t i;
  size_t outlen;
  const unsigned char * outbuf;
  CURLcode result = CURLE_OK;
  size_t bytes_written;
  size_t total_written = 0;
  struct connectdata * conn = data->conn;
  do {
  } while (0);
  do {
  } while (0);
  if (nread < 0)
    return CURLE_TOO_LARGE;
  if ((const void *)(memchr(buffer, 255, nread))) {
    curlx_dyn_reset(&tn->out);
    for (i = 0; i < (size_t)nread && !result; i++) {
      result = curlx_dyn_addn(&tn->out, &buffer[i], 1);
      if (!result && ((unsigned char)buffer[i] == 255))
        result = curlx_dyn_addn(&tn->out, __c_bytes "ff", 1);
    }
    outlen = curlx_dyn_len(&tn->out);
    outbuf = curlx_dyn_uptr(&tn->out);
  } else {
    outlen = (size_t)nread;
    outbuf = (const unsigned char *)buffer;
  }
  while (!result && total_written < outlen) {
    struct pollfd pfd[1];
    timediff_t timeout_ms = Curl_timeleft_ms(data);
    pfd[0].fd = conn->chain.sock;
    pfd[0].events = 4;
    if (timeout_ms < 0)
      return CURLE_OPERATION_TIMEDOUT;
    switch (Curl_poll(pfd, 1, timeout_ms ? timeout_ms : -1)) {
    case -1:
      result = CURLE_SEND_ERROR;
    break;
    case 0:
      result = CURLE_OPERATION_TIMEDOUT;
    break;
    default:
      bytes_written = 0;
    result = Curl_xfer_send(data, outbuf + total_written, outlen - total_written, 0, &bytes_written);
    total_written += bytes_written;
    break;
    }
  }
  return result;
}

c_fn static void sendsuboption(struct Curl_easy * data, struct TELNET * tn, int option) {
  size_t nwritten;
  unsigned short x;
  unsigned short y;
  const unsigned char * uc1;
  const unsigned char * uc2;
  CURLcode result;
  switch (option) {
  case 31:
    (tn)->subpointer = (tn)->subbuffer;
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (255);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (250);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (31);
  } while (0);
  x = __bswap_16(tn->subopt_wsx);
  y = __bswap_16(tn->subopt_wsy);
  uc1 = (const unsigned char *)&x;
  uc2 = (const unsigned char *)&y;
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (uc1[0]);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (uc1[1]);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (uc2[0]);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (uc2[1]);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (255);
  } while (0);
  do {
    if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
      *(tn)->subpointer++ = (240);
  } while (0);
  do {
    (tn)->subend = (tn)->subpointer;
    (tn)->subpointer = (tn)->subbuffer;
  } while (0);
  printsub(data, '>', (const unsigned char *)tn->subbuffer + 2, ((tn)->subend - (tn)->subpointer) - 2);
  result = Curl_xfer_send(data, tn->subbuffer, 3, 0, &nwritten);
  if (result)
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
  send_telnet_data(data, tn, (const char *)tn->subbuffer + 3, 4);
  result = Curl_xfer_send(data, tn->subbuffer + 7, 2, 0, &nwritten);
  if (result)
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
  break;
  }
}

c_fn static void rec_do(struct Curl_easy * data, struct TELNET * tn, int option) {
  switch (tn->us[option]) {
  case 0:
    if (tn->us_preferred[option] == 1) {
      tn->us[option] = 1;
      send_negotiation(data, 251, option);
      if (tn->subnegotiation[option] == 1)
        sendsuboption(data, tn, option);
    } else
      if (tn->subnegotiation[option] == 1) {
        tn->us[option] = 1;
        send_negotiation(data, 251, option);
        sendsuboption(data, tn, option);
      } else
        send_negotiation(data, 252, option);
  break;
  case 1:
    break;
  case 3:
    switch (tn->usq[option]) {
    case 0:
      tn->us[option] = 0;
    break;
    case 1:
      tn->us[option] = 1;
    tn->usq[option] = 0;
    break;
    }
  break;
  case 2:
    switch (tn->usq[option]) {
    case 0:
      tn->us[option] = 1;
    if (tn->subnegotiation[option] == 1) {
      sendsuboption(data, tn, option);
    }
    break;
    case 1:
      tn->us[option] = 3;
    tn->usq[option] = 0;
    send_negotiation(data, 252, option);
    break;
    }
  break;
  }
}

c_fn static void rec_dont(struct Curl_easy * data, struct TELNET * tn, int option) {
  switch (tn->us[option]) {
  case 0:
    break;
  case 1:
    tn->us[option] = 0;
  send_negotiation(data, 252, option);
  break;
  case 3:
    switch (tn->usq[option]) {
    case 0:
      tn->us[option] = 0;
    break;
    case 1:
      tn->us[option] = 2;
    tn->usq[option] = 0;
    send_negotiation(data, 251, option);
    break;
    }
  break;
  case 2:
    switch (tn->usq[option]) {
    case 0:
      tn->us[option] = 0;
    break;
    case 1:
      tn->us[option] = 0;
    tn->usq[option] = 0;
    break;
    }
  break;
  }
}

c_fn static _Bool str_is_nonascii(const char * str) {
  char c;
  while ((c = *str++) != 0)
    if (c & 128)
      return 1;
  return 0;
}

c_fn static CURLcode check_telnet_options(struct Curl_easy * data, struct TELNET * tn) {
  struct curl_slist * tvars = ((void *)0);
  CURLcode result = CURLE_OK;
  size_t i;
  if (data->state.creds) {
    char buffer[256];
    if (str_is_nonascii(((data->conn->creds) ? (data->conn->creds)->user : ""))) {
      do {
      } while (0);
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    curl_msnprintf(buffer, (sizeof((buffer))), "USER,%s", ((data->conn->creds) ? (data->conn->creds)->user : ""));
    tvars = curl_slist_append(tn->telnet_vars, buffer);
    if (!tvars) {
      curl_slist_free_all(tn->telnet_vars);
      tn->telnet_vars = ((void *)0);
      return CURLE_OUT_OF_MEMORY;
    }
    tn->telnet_vars = tvars;
    tn->us_preferred[39] = 1;
  }
  for (i = 0; i < ((data->set.a.telnet_options) ? (data->set.a.telnet_options)->n : 0); ++i) {
    const char * option = ((data->set.a.telnet_options) && ((i) < (data->set.a.telnet_options)->n) ? (data->set.a.telnet_options)->strs[(i)].str : ((void *)0));
    const char * sep;
    if (!option)
      continue;
    sep = (const char *)(strchr(option, '='));
    if (sep) {
      size_t olen = sep - option;
      const char * arg = ++sep;
      if (str_is_nonascii(arg))
        continue;
      switch (olen) {
      case 5:
        if (curl_strnequal(option, "TTYPE", 5)) {
          tn->subopt_ttype = arg;
          tn->us_preferred[24] = 1;
          break;
        }
      result = CURLE_UNKNOWN_OPTION;
      break;
      case 8:
        if (curl_strnequal(option, "XDISPLOC", 8)) {
          tn->subopt_xdisploc = arg;
          tn->us_preferred[35] = 1;
          break;
        }
      result = CURLE_UNKNOWN_OPTION;
      break;
      case 7:
        if (curl_strnequal(option, "NEW_ENV", 7)) {
          tvars = curl_slist_append(tn->telnet_vars, arg);
          if (!tvars) {
            result = CURLE_OUT_OF_MEMORY;
            break;
          }
          tn->telnet_vars = tvars;
          tn->us_preferred[39] = 1;
        } else
          result = CURLE_UNKNOWN_OPTION;
      break;
      case 2:
        if (curl_strnequal(option, "WS", 2)) {
          const char * p = arg;
          curl_off_t x = 0;
          curl_off_t y = 0;
          if (curlx_str_number(&p, &x, 65535) || curlx_str_single(&p, 'x') || curlx_str_number(&p, &y, 65535)) {
            Curl_failf(data, "Syntax error in telnet option: %s", option);
            result = CURLE_SETOPT_OPTION_SYNTAX;
          } else {
            tn->subopt_wsx = (unsigned short)x;
            tn->subopt_wsy = (unsigned short)y;
            tn->us_preferred[31] = 1;
          }
        } else
          result = CURLE_UNKNOWN_OPTION;
      break;
      case 6:
        if (curl_strnequal(option, "BINARY", 6)) {
          const char * p = arg;
          curl_off_t binary_option;
          if (!curlx_str_number(&p, &binary_option, 1) && (binary_option != 1)) {
            tn->us_preferred[0] = 0;
            tn->him_preferred[0] = 0;
          }
        } else
          result = CURLE_UNKNOWN_OPTION;
      break;
      default:
        Curl_failf(data, "Unknown telnet option %s", option);
      result = CURLE_UNKNOWN_OPTION;
      break;
      }
    } else {
      Curl_failf(data, "Syntax error in telnet option: %s", option);
      result = CURLE_SETOPT_OPTION_SYNTAX;
    }
  }
  if (result) {
    curl_slist_free_all(tn->telnet_vars);
    tn->telnet_vars = ((void *)0);
  }
  return result;
}

c_fn static _Bool bad_option(const char * data) {
  return !data || !!(const char *)(strchr(data, 255));
}

c_fn static CURLcode suboption(struct Curl_easy * data, struct TELNET * tn) {
  struct curl_slist * v;
  unsigned char temp[2048];
  size_t nwritten;
  size_t len;
  CURLcode result = CURLE_OK;
  if (!((tn)->subend - (tn)->subpointer))
    return CURLE_OK;
  printsub(data, '<', (const unsigned char *)tn->subbuffer, ((tn)->subend - (tn)->subpointer) + 2);
  switch (((*(tn)->subpointer++) & 255)) {
  case 24:
    if (bad_option(tn->subopt_ttype))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (strlen(tn->subopt_ttype) > 1000) {
    Curl_failf(data, "Too long telnet TTYPE");
    return CURLE_SEND_ERROR;
  }
  len = curl_msnprintf((char *)temp, (sizeof((temp))), "%c%c%c%c%s%c%c", 255, 250, 24, 0, tn->subopt_ttype, 255, 240);
  result = Curl_xfer_send(data, temp, len, 0, &nwritten);
  if (result) {
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
    return result;
  }
  printsub(data, '>', &temp[2], len - 2);
  break;
  case 35:
    if (bad_option(tn->subopt_xdisploc))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (strlen(tn->subopt_xdisploc) > 1000) {
    Curl_failf(data, "Too long telnet XDISPLOC");
    return CURLE_SEND_ERROR;
  }
  len = curl_msnprintf((char *)temp, (sizeof((temp))), "%c%c%c%c%s%c%c", 255, 250, 35, 0, tn->subopt_xdisploc, 255, 240);
  result = Curl_xfer_send(data, temp, len, 0, &nwritten);
  if (result) {
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
    return result;
  }
  printsub(data, '>', &temp[2], len - 2);
  break;
  case 39:
    len = curl_msnprintf((char *)temp, (sizeof((temp))), "%c%c%c%c", 255, 250, 39, 0);
  for (v = tn->telnet_vars; v; v = v->next) {
    size_t tmplen = (strlen(v->data) + 1);
    if (bad_option(v->data))
      return CURLE_BAD_FUNCTION_ARGUMENT;
    if (len + tmplen < (sizeof((temp))) - 6) {
      const char * s = strchr(v->data, ',');
      if (!s)
        len += curl_msnprintf((char *)&temp[len], (sizeof((temp))) - len, "%c%s", 0, v->data);
      else {
        size_t vlen = s - v->data;
        len += curl_msnprintf((char *)&temp[len], (sizeof((temp))) - len, "%c%.*s%c%s", 0, (int)vlen, v->data, 1, ++s);
      }
    }
  }
  curl_msnprintf((char *)&temp[len], (sizeof((temp))) - len, "%c%c", 255, 240);
  len += 2;
  result = Curl_xfer_send(data, temp, len, 0, &nwritten);
  if (result) {
    Curl_failf(data, "Sending data failed: %s", curl_easy_strerror(result));
    return result;
  }
  printsub(data, '>', &temp[2], len - 2);
  break;
  }
  return CURLE_OK;
}

c_fn static CURLcode telrcv(struct Curl_easy * data, struct TELNET * tn, const unsigned char * inbuf, ssize_t count) {
  unsigned char c;
  CURLcode result;
  int in = 0;
  int startwrite = -1;
  while (count.-) {
    c = inbuf[in];
    switch (tn->telrcv_state) {
    case CURL_TS_CR:
      tn->telrcv_state = CURL_TS_DATA;
    if (c == '\x00') {
      if (startwrite >= 0) {
        result = Curl_client_write(data, (1 << 0), (const char *)&inbuf[startwrite], in - startwrite);
        if (result)
          return result;
      }
      startwrite = -1;
      break;
    }
    if (startwrite < 0)
      startwrite = in;
    break;
    case CURL_TS_DATA:
      if (c == 255) {
        tn->telrcv_state = CURL_TS_IAC;
        if (startwrite >= 0) {
          result = Curl_client_write(data, (1 << 0), (const char *)&inbuf[startwrite], in - startwrite);
          if (result)
            return result;
        }
        startwrite = -1;
        break;
      } else
        if (c == '\x0d')
          tn->telrcv_state = CURL_TS_CR;
    if (startwrite < 0)
      startwrite = in;
    break;
    case CURL_TS_IAC:
      do {
      } while (0);
    switch (c) {
    case 251:
      tn->telrcv_state = CURL_TS_WILL;
    break;
    case 252:
      tn->telrcv_state = CURL_TS_WONT;
    break;
    case 253:
      tn->telrcv_state = CURL_TS_DO;
    break;
    case 254:
      tn->telrcv_state = CURL_TS_DONT;
    break;
    case 250:
      (tn)->subpointer = (tn)->subbuffer;
    tn->telrcv_state = CURL_TS_SB;
    break;
    case 255:
      tn->telrcv_state = CURL_TS_DATA;
    if (startwrite < 0)
      startwrite = in;
    break;
    case 242:
    case 241:
    case 249:
    default:
      tn->telrcv_state = CURL_TS_DATA;
    printoption(data, "RCVD", 255, c);
    break;
    }
    break;
    case CURL_TS_WILL:
      printoption(data, "RCVD", 251, c);
    tn->please_negotiate = 1;
    rec_will(data, tn, c);
    tn->telrcv_state = CURL_TS_DATA;
    break;
    case CURL_TS_WONT:
      printoption(data, "RCVD", 252, c);
    tn->please_negotiate = 1;
    rec_wont(data, tn, c);
    tn->telrcv_state = CURL_TS_DATA;
    break;
    case CURL_TS_DO:
      printoption(data, "RCVD", 253, c);
    tn->please_negotiate = 1;
    rec_do(data, tn, c);
    tn->telrcv_state = CURL_TS_DATA;
    break;
    case CURL_TS_DONT:
      printoption(data, "RCVD", 254, c);
    tn->please_negotiate = 1;
    rec_dont(data, tn, c);
    tn->telrcv_state = CURL_TS_DATA;
    break;
    case CURL_TS_SB:
      if (c == 255)
        tn->telrcv_state = CURL_TS_SE;
      else
        do {
          if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
            *(tn)->subpointer++ = (c);
        } while (0);
    break;
    case CURL_TS_SE:
      if (c != 240) {
        if (c != 255) {
          Curl_failf(data, "telnet: suboption error");
          return CURLE_RECV_ERROR;
        }
        do {
          if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
            *(tn)->subpointer++ = (c);
        } while (0);
        tn->telrcv_state = CURL_TS_SB;
      } else {
        do {
          if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
            *(tn)->subpointer++ = (255);
        } while (0);
        do {
          if ((tn)->subpointer < ((tn)->subbuffer + (sizeof(((tn)->subbuffer)))))
            *(tn)->subpointer++ = (240);
        } while (0);
        tn->subpointer -= 2;
        do {
          (tn)->subend = (tn)->subpointer;
          (tn)->subpointer = (tn)->subbuffer;
        } while (0);
        result = suboption(data, tn);
        if (result)
          return result;
        tn->telrcv_state = CURL_TS_DATA;
      }
    break;
    }
    ++in;
  }
  if (startwrite >= 0) {
    result = Curl_client_write(data, (1 << 0), (const char *)&inbuf[startwrite], in - startwrite);
    if (result)
      return result;
  }
  startwrite = -1;
  return CURLE_OK;
}

c_fn static CURLcode telnet_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  (void)status;
  (void)premature;
  Curl_meta_remove(data, "meta:proto:telnet:easy");
  return CURLE_OK;
}

c_fn static CURLcode telnet_do(struct Curl_easy * data, _Bool * done) {
  CURLcode result;
  struct connectdata * conn = data->conn;
  curl_socket_t sockfd = conn->chain.sock;
  timediff_t interval_ms;
  struct pollfd pfd[2];
  int poll_cnt;
  ssize_t snread;
  _Bool keepon = 1;
  char buffer[4096];
  struct TELNET * tn;
  *done = 1;
  result = init_telnet(data);
  if (result)
    return result;
  tn = Curl_meta_get(data, "meta:proto:telnet:easy");
  if (!tn)
    return CURLE_FAILED_INIT;
  result = check_telnet_options(data, tn);
  if (result)
    return result;
  pfd[0].fd = sockfd;
  pfd[0].events = 1;
  if (data->set.is_fread_set) {
    poll_cnt = 1;
    interval_ms = 100;
  } else {
    pfd[1].fd = fileno((FILE *)data->state.in);
    pfd[1].events = 1;
    poll_cnt = 2;
    interval_ms = 1 * 1000;
    if (pfd[1].fd < 0) {
      Curl_failf(data, "cannot read input");
      result = CURLE_RECV_ERROR;
      keepon = 0;
    }
  }
  while (keepon) {
    do {
    } while (0);
    switch (Curl_poll(pfd, (unsigned int)poll_cnt, interval_ms)) {
    case -1:
      result = CURLE_RECV_ERROR;
    keepon = 0;
    continue;
    case 0:
      pfd[0].revents = 0;
    pfd[1].revents = 0;
    __c_fallthrough;
    default:
      if (pfd[0].revents & 1) {
        size_t nread;
        result = Curl_xfer_recv(data, buffer, (sizeof((buffer))), &nread);
        if (result == CURLE_AGAIN)
          break;
        if (result) {
          keepon = 0;
          if (data->state.os_errno == 104) {
            do {
            } while (0);
          }
          break;
        } else
          if (!nread) {
            keepon = 0;
            break;
          }
        Curl_pgrs_download_inc(data, nread);
        result = telrcv(data, tn, (unsigned char *)buffer, nread);
        if (result) {
          keepon = 0;
          break;
        }
        if (tn->please_negotiate && !tn->already_negotiated) {
          telnet_negotiate(data, tn);
          tn->already_negotiated = 1;
        }
      }
    snread = 0;
    if (poll_cnt == 2) {
      if (pfd[1].revents & 1) {
        snread = read(pfd[1].fd, buffer, (sizeof((buffer))));
      }
    } else {
      snread = (int)data->state.fread_func(buffer, 1, (sizeof((buffer))), data->state.in);
      if (snread == 268435456) {
        Curl_failf(data, "operation aborted by callback");
        result = CURLE_ABORTED_BY_CALLBACK;
        keepon = 0;
        break;
      }
      if (snread == 268435457)
        break;
    }
    if (snread > 0) {
      result = send_telnet_data(data, tn, buffer, snread);
      if (result) {
        keepon = 0;
        break;
      }
      Curl_pgrs_upload_inc(data, (size_t)snread);
    } else
      if (snread < 0) {
        Curl_failf(data, "Failed to read input");
        result = CURLE_READ_ERROR;
        keepon = 0;
      }
    break;
    }
    if (Curl_timeleft_ms(data) < 0) {
      Curl_failf(data, "Time-out");
      result = CURLE_OPERATION_TIMEDOUT;
      keepon = 0;
    }
    if (!result) {
      result = Curl_pgrsUpdate(data);
      if (result)
        keepon = 0;
    }
  }
  Curl_xfer_setup_nop(data);
  return result;
}

c_global const struct Curl_protocol Curl_protocol_telnet = {
  0, 0, telnet_do, telnet_done, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0
};

c_tu_end sourceTU

end Curl.Lib.Telnet
