import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Rtsp

open C99

c_tu_begin sourceTU "lib/rtsp.c"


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

c_typedef unsigned long uintptr_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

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

c_proto _Bool Curl_conn_is_alive(struct Curl_easy * data, struct connectdata * conn, _Bool * input_pending);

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

c_proto void curlx_dyn_init(struct dynbuf * s, size_t toobig);

c_proto void curlx_dyn_free(struct dynbuf * s);

c_proto CURLcode curlx_dyn_addn(struct dynbuf * s, const void * mem, size_t len);

c_proto CURLcode curlx_dyn_addf(struct dynbuf * s, const char * fmt, ...);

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

c_proto void Curl_peer_link(struct Curl_peer * * pdest, struct Curl_peer * src);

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

c_proto CURLcode Curl_req_send(struct Curl_easy * data, struct dynbuf * req, unsigned char httpversion);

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

c_typedef enum { HTTPREQ_GET, HTTPREQ_POST, HTTPREQ_POST_FORM, HTTPREQ_POST_MIME, HTTPREQ_PUT, HTTPREQ_HEAD } Curl_HttpReq;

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

c_proto CURLcode Curl_add_timecondition(struct Curl_easy * data, struct dynbuf * req);

c_proto CURLcode Curl_add_custom_headers(struct Curl_easy * data, int httpversion, struct dynbuf * req);

c_proto CURLcode Curl_http_setup_filters(struct Curl_easy * data, struct Curl_cfilter * cf);

c_proto CURLcode Curl_http_done(struct Curl_easy * data, CURLcode status, _Bool premature);

c_proto CURLcode Curl_http_perform_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_http_follow(struct Curl_easy * data, const char * newurl, followtype type);

c_proto CURLcode Curl_http_write_resp_hds(struct Curl_easy * data, const char * buf, size_t blen, size_t * pconsumed);

c_proto CURLcode Curl_http_output_auth(struct Curl_easy * data, struct connectdata * conn, Curl_HttpReq httpreq, const char * method, const char * path, const char * query, _Bool is_connect);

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

c_proto CURLcode Curl_rtsp_parseheader(struct Curl_easy * data, const char * header);

c_global extern const struct Curl_protocol Curl_protocol_rtsp;

c_proto char * Curl_checkheaders(const struct Curl_easy * data, const char * thisheader, const size_t thislen);

c_proto void Curl_xfer_setup_recv(struct Curl_easy * data, curl_off_t recv_size);

c_proto void Curl_xfer_setup_sendrecv(struct Curl_easy * data, curl_off_t recv_size);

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

c_proto CURLcode Curl_creader_set_null(struct Curl_easy * data);

c_proto CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len);

c_proto CURLcode Curl_creader_set_buf(struct Curl_easy * data, const char * buf, size_t blen);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_meta_get(struct Curl_easy * data, const char * key);

c_proto CURLcode Curl_conn_meta_set(struct connectdata * conn, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_conn_meta_get(struct connectdata * conn, const char * key);

c_proto void Curl_pgrsSetUploadCounter(struct Curl_easy * data, curl_off_t size);

c_proto CURLcode Curl_pgrsUpdate(struct Curl_easy * data);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_typedef enum { RTP_PARSE_SKIP, RTP_PARSE_CHANNEL, RTP_PARSE_LEN, RTP_PARSE_DATA } rtp_parse_st;

c_struct rtsp_conn {
  struct dynbuf buf;
  int rtp_channel;
  size_t rtp_len;
  rtp_parse_st state;
  curl_bit in_header : 1;
};

c_struct RTSP {
  uint32_t CSeq_sent;
  uint32_t CSeq_recv;
};

c_fn static CURLcode rtsp_do_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  return Curl_pollset_change(data, ps, data->conn->chain.sock, 2, 0);
}

c_fn static void rtsp_easy_dtor(const void * key, size_t klen, void * entry) {
  struct RTSP * rtsp = entry;
  (void)key;
  (void)klen;
  Curl_cfree(rtsp);
}

c_fn static void rtsp_conn_dtor(const void * key, size_t klen, void * entry) {
  struct rtsp_conn * rtspc = entry;
  (void)key;
  (void)klen;
  curlx_dyn_free(&rtspc->buf);
  Curl_cfree(rtspc);
}

c_fn static CURLcode rtsp_setup_connection(struct Curl_easy * data, struct connectdata * conn) {
  struct rtsp_conn * rtspc;
  struct RTSP * rtsp;
  if (!(data->state.http_neg.wanted & (1 << 0)) || !(data->state.http_neg.allowed & (1 << 0))) {
    Curl_failf(data, "RTSP is only supported over HTTP/1.x");
    return CURLE_FAILED_INIT;
  }
  data->state.http_neg.accept_09 = 0;
  data->state.http_neg.only_10 = 0;
  data->state.http_neg.wanted = (1 << 0);
  data->state.http_neg.allowed = (1 << 0);
  rtspc = Curl_ccalloc(1, (sizeof((*rtspc))));
  if (!rtspc)
    return CURLE_OUT_OF_MEMORY;
  curlx_dyn_init(&rtspc->buf, 1000000);
  if (Curl_conn_meta_set(conn, "meta:proto:rtsp:conn", rtspc, rtsp_conn_dtor))
    return CURLE_OUT_OF_MEMORY;
  rtsp = Curl_ccalloc(1, (sizeof(struct RTSP)));
  if (!rtsp || Curl_meta_set(data, "meta:proto:rtsp:easy", rtsp, rtsp_easy_dtor))
    return CURLE_OUT_OF_MEMORY;
  return CURLE_OK;
}

c_fn static _Bool rtsp_conn_is_dead(struct Curl_easy * data, struct connectdata * conn) {
  _Bool input_pending;
  return !Curl_conn_is_alive(data, conn, &input_pending);
}

c_fn static CURLcode rtsp_connect(struct Curl_easy * data, _Bool * done) {
  struct rtsp_conn * rtspc = Curl_conn_meta_get(data->conn, "meta:proto:rtsp:conn");
  if (!rtspc)
    return CURLE_FAILED_INIT;
  if (data->state.rtsp_next_client_CSeq == 0)
    data->state.rtsp_next_client_CSeq = 1;
  if (data->state.rtsp_next_server_CSeq == 0)
    data->state.rtsp_next_server_CSeq = 1;
  rtspc->rtp_channel = -1;
  *done = 1;
  return CURLE_OK;
}

c_fn static CURLcode rtsp_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  struct rtsp_conn * rtspc = Curl_conn_meta_get(data->conn, "meta:proto:rtsp:conn");
  struct RTSP * rtsp = Curl_meta_get(data, "meta:proto:rtsp:easy");
  CURLcode result;
  if (!rtspc || !rtsp)
    return CURLE_FAILED_INIT;
  if (data->set.rtspreq == 11L)
    premature = 1;
  result = Curl_http_done(data, status, premature);
  if (!status && !result) {
    uint32_t CSeq_sent = rtsp->CSeq_sent;
    uint32_t CSeq_recv = rtsp->CSeq_recv;
    if ((data->set.rtspreq != 11L) && (CSeq_sent != CSeq_recv)) {
      Curl_failf(data, "The CSeq of this request %u did not match the response %u", CSeq_sent, CSeq_recv);
      return CURLE_RTSP_CSEQ_ERROR;
    }
    if (data->set.rtspreq == 11L && (rtspc->rtp_channel == -1)) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Got an RTP Receive with a CSeq of %u", CSeq_recv);
      } while (0);
    }
    if (data->set.rtspreq == 11L && data->req.eos_written) {
      Curl_failf(data, "Server prematurely closed the RTSP connection.");
      return CURLE_RECV_ERROR;
    }
  }
  return result;
}

c_fn static CURLcode rtsp_setup_body(struct Curl_easy * data, unsigned char rtspreq, struct dynbuf * reqp) {
  CURLcode result;
  if (rtspreq == 3L || 9L == rtspreq || rtspreq == 8L) {
    curl_off_t req_clen;
    if (data->state.upload) {
      req_clen = data->state.infilesize;
      data->state.httpreq = HTTPREQ_PUT;
      result = Curl_creader_set_fread(data, req_clen);
      if (result)
        return result;
    } else {
      if (data->set.postfields) {
        size_t plen = (data->set.postfieldsize >= 0) ? (size_t)data->set.postfieldsize : strlen(data->set.postfields);
        req_clen = (curl_off_t)plen;
        result = Curl_creader_set_buf(data, data->set.postfields, plen);
      } else
        if (data->state.infilesize >= 0) {
          req_clen = data->state.infilesize;
          result = Curl_creader_set_fread(data, req_clen);
        } else {
          req_clen = 0;
          result = Curl_creader_set_null(data);
        }
      if (result)
        return result;
    }
    if (req_clen > 0) {
      if (data->set.crlf) {
        Curl_failf(data, "Cannot do CRLF conversions on upload");
        return CURLE_UPLOAD_FAILED;
      }
      if (!Curl_checkheaders(data, "Content-Length", ((sizeof(("Content-Length"))) - 1))) {
        result = curlx_dyn_addf(reqp, "Content-Length: %ld\x0d\x0a", req_clen);
        if (result)
          return result;
      }
      if (rtspreq == 9L || 8L == rtspreq) {
        if (!Curl_checkheaders(data, "Content-Type", ((sizeof(("Content-Type"))) - 1))) {
          result = curlx_dyn_addn(reqp, "Content-Type: text/parameters\x0d\x0a", ((sizeof(("Content-Type: text/parameters\x0d\x0a"))) - 1));
          if (result)
            return result;
        }
      }
      if (rtspreq == 3L) {
        if (!Curl_checkheaders(data, "Content-Type", ((sizeof(("Content-Type"))) - 1))) {
          result = curlx_dyn_addn(reqp, "Content-Type: application/sdp\x0d\x0a", ((sizeof(("Content-Type: application/sdp\x0d\x0a"))) - 1));
          if (result)
            return result;
        }
      }
    } else
      if (rtspreq == 8L) {
        data->state.httpreq = HTTPREQ_HEAD;
        data->req.no_body = 1;
      }
  } else
    result = Curl_creader_set_null(data);
  return result;
}

c_struct rtspselect {
  const char * method;
  _Bool no_body;
};

c_fn static CURLcode pick_method(struct Curl_easy * data, const unsigned char rtspreq, const char * * p) {
  static const struct rtspselect req[11] = {
    { "OPTIONS", 1 }, { "DESCRIBE", 0 }, { "ANNOUNCE", 1 }, { "SETUP", 1 }, { "PLAY", 1 }, { "PAUSE", 1 }, { "TEARDOWN", 1 }, { "GET_PARAMETER", 0 },
    { "SET_PARAMETER", 1 }, { "RECORD", 1 }, { "", 0 }
  };
  do {
  } while (0);
  if ((rtspreq <= 0L) || (rtspreq >= 12L))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  *p = req[rtspreq - 1].method;
  data->req.no_body = req[rtspreq - 1].no_body;
  return CURLE_OK;
}

c_fn static CURLcode rtsp_header_alloc(const char * header_name, const char * value, char * * target) {
  if (!value)
    return CURLE_OK;
  Curl_cfree(*target);
  *target = curl_maprintf("%s: %s\x0d\x0a", header_name, value);
  if (!*target)
    return CURLE_OUT_OF_MEMORY;
  return CURLE_OK;
}

c_struct rtsp_blocks {
  const char * request;
  const char * session_id;
  const char * accept;
  const char * range;
  const char * stream_uri;
  const char * hd_proxy_auth;
  const char * hd_auth;
  char * referrer;
  char * accept_encoding;
  char * transport;
  curl_bit transport_alloc : 1;
};

c_fn static CURLcode rtsp_setup_request(struct Curl_easy * data, struct rtsp_blocks * b, const unsigned char rtspreq) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  b->session_id = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_SESSION_ID));
  if (!b->session_id)
    b->session_id = data->state.session_id;
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_STREAM_URI)))
    b->stream_uri = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_STREAM_URI));
  else
    b->stream_uri = "*";
  b->transport = Curl_checkheaders(data, "Transport", ((sizeof(("Transport"))) - 1));
  if (rtspreq == 4L && !b->transport) {
    if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_TRANSPORT))) {
      result = rtsp_header_alloc("Transport", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_TRANSPORT)), &b->transport);
      if (result)
        return result;
      b->transport_alloc = 1;
    } else {
      Curl_failf(data, "Refusing to issue an RTSP SETUP without a Transport: header.");
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
  }
  if (rtspreq == 2L) {
    b->accept = Curl_checkheaders(data, "Accept", ((sizeof(("Accept"))) - 1)) ? ((void *)0) : "Accept: application/sdp\x0d\x0a";
    if (!Curl_checkheaders(data, "Accept-Encoding", ((sizeof(("Accept-Encoding"))) - 1)) && Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_ENCODING))) {
      result = rtsp_header_alloc("Accept-Encoding", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_ENCODING)), &b->accept_encoding);
      if (result)
        return result;
    }
  }
  result = Curl_http_output_auth(data, conn, HTTPREQ_GET, b->request, b->stream_uri, ((void *)0), 0);
  if (result)
    return result;
  b->hd_proxy_auth = data->req.hd_proxy_auth;
  b->hd_auth = data->req.hd_auth;
  if (Curl_bufref_ptr(&data->state.referer) && !Curl_checkheaders(data, "Referer", ((sizeof(("Referer"))) - 1))) {
    b->referrer = curl_maprintf("Referer: %s\x0d\x0a", Curl_bufref_ptr(&data->state.referer));
    if (!b->referrer)
      result = CURLE_OUT_OF_MEMORY;
  }
  if (!result && data->state.use_range && ((rtspreq == 5L) || (rtspreq == 6L) || (rtspreq == 10L)) && !Curl_checkheaders(data, "Range", ((sizeof(("Range"))) - 1)) && data->state.range) {
    result = rtsp_header_alloc("Range", data->state.range, &data->state.rangeline);
    if (!result)
      b->range = data->state.rangeline;
  }
  return result;
}

c_fn static CURLcode rtsp_do(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  const unsigned char rtspreq = data->set.rtspreq;
  const char * str;
  struct RTSP * rtsp = Curl_meta_get(data, "meta:proto:rtsp:easy");
  struct dynbuf req_buffer;
  struct rtsp_blocks block;
  memset(&block, 0, (sizeof((block))));
  *done = 1;
  if (!rtsp)
    return CURLE_FAILED_INIT;
  curlx_dyn_init(&req_buffer, (64 * 1024));
  rtsp->CSeq_sent = data->state.rtsp_next_client_CSeq;
  rtsp->CSeq_recv = 0;
  result = pick_method(data, rtspreq, &block.request);
  if (result)
    goto out;
  if (rtspreq == 11L) {
    Curl_xfer_setup_recv(data, -1);
    goto out;
  }
  result = rtsp_setup_request(data, &block, rtspreq);
  if (result)
    goto out;
  if (block.session_id && data->state.rtsp_session_origin && !data->set.allow_auth_to_other_hosts && !Curl_peer_equal(data->state.origin, data->state.rtsp_session_origin))
    block.session_id = ((void *)0);
  if (Curl_checkheaders(data, "CSeq", ((sizeof(("CSeq"))) - 1))) {
    Curl_failf(data, "CSeq cannot be set as a custom header.");
    result = CURLE_RTSP_CSEQ_ERROR;
    goto out;
  }
  if (Curl_checkheaders(data, "Session", ((sizeof(("Session"))) - 1))) {
    Curl_failf(data, "Session ID cannot be set as a custom header.");
    result = CURLE_BAD_FUNCTION_ARGUMENT;
    goto out;
  }
  result = curlx_dyn_addf(&req_buffer, "%s %s RTSP/1.0\x0d\x0aCSeq: %u\x0d\x0a", block.request, block.stream_uri, rtsp->CSeq_sent);
  if (result)
    goto out;
  if (block.session_id) {
    result = curlx_dyn_addf(&req_buffer, "Session: %s\x0d\x0a", block.session_id);
    if (result)
      goto out;
  }
  result = curlx_dyn_addf(&req_buffer, "%s%s%s%s%s", block.transport ? block.transport : "", block.accept ? block.accept : "", block.accept_encoding ? block.accept_encoding : "", block.range ? block.range : "", block.referrer ? block.referrer : "");
  str = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_USERAGENT));
  if (!result && str && *str && !Curl_checkheaders(data, "User-Agent", ((sizeof(("User-Agent"))) - 1)))
    result = curlx_dyn_addf(&req_buffer, "User-Agent: %s\x0d\x0a", str);
  if (!result)
    result = curlx_dyn_addf(&req_buffer, "%s%s", block.hd_proxy_auth ? block.hd_proxy_auth : "", block.hd_auth ? block.hd_auth : "");
  if (result)
    goto out;
  if ((rtspreq == 4L) || (rtspreq == 2L)) {
    result = Curl_add_timecondition(data, &req_buffer);
    if (result)
      goto out;
  }
  result = Curl_add_custom_headers(data, 11, &req_buffer);
  if (result)
    goto out;
  result = rtsp_setup_body(data, rtspreq, &req_buffer);
  if (result)
    goto out;
  result = curlx_dyn_addn(&req_buffer, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
  if (result)
    goto out;
  Curl_xfer_setup_sendrecv(data, -1);
  result = Curl_req_send(data, &req_buffer, 11);
  if (result) {
    Curl_failf(data, "Failed sending RTSP request");
    goto out;
  }
  data->state.rtsp_next_client_CSeq++;
  if (data->req.writebytecount) {
    Curl_pgrsSetUploadCounter(data, data->req.writebytecount);
    result = Curl_pgrsUpdate(data);
  }
  out:
  if (block.transport_alloc)
    Curl_cfree(block.transport);
  Curl_cfree(block.accept_encoding);
  Curl_cfree(block.referrer);
  curlx_dyn_free(&req_buffer);
  return result;
}

c_fn static CURLcode rtp_write_body_junk(struct Curl_easy * data, struct rtsp_conn * rtspc, const char * buf, size_t blen) {
  curl_off_t body_remain;
  _Bool in_body;
  in_body = (data->req.headerline && !rtspc->in_header) && (data->req.size >= 0) && (data->req.bytecount < data->req.size);
  body_remain = in_body ? (data->req.size - data->req.bytecount) : 0;
  do {
  } while (0);
  if (body_remain) {
    if ((curl_off_t)blen > body_remain)
      blen = (size_t)body_remain;
    return Curl_client_write(data, (1 << 0), buf, blen);
  }
  return CURLE_OK;
}

c_fn static CURLcode rtp_client_write(struct Curl_easy * data, const char * ptr, size_t len) {
  struct Curl_mapi_guard guard;
  size_t wrote;
  curl_write_callback writeit;
  void * user_ptr;
  if (len == 0) {
    Curl_failf(data, "Cannot write a 0 size RTP packet.");
    return CURLE_WRITE_ERROR;
  }
  if (data->set.fwrite_rtp) {
    writeit = data->set.fwrite_rtp;
    user_ptr = data->set.rtp_out;
  } else {
    writeit = data->set.fwrite_func;
    user_ptr = data->set.out;
  }
  Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_fwrite_rtp);
  wrote = writeit((char *)((void *)(uintptr_t)(const void *)(ptr)), 1, len, user_ptr);
  Curl_cbapi_leave(&guard);
  if (wrote == 268435457) {
    Curl_failf(data, "Cannot pause RTP");
    return CURLE_WRITE_ERROR;
  }
  if (wrote != len) {
    Curl_failf(data, "Failed writing RTP data");
    return CURLE_WRITE_ERROR;
  }
  return CURLE_OK;
}

c_fn static CURLcode rtsp_filter_rtp(struct Curl_easy * data, struct rtsp_conn * rtspc, const char * buf, size_t blen, size_t * pconsumed) {
  CURLcode result = CURLE_OK;
  size_t skip_len = 0;
  *pconsumed = 0;
  while (blen) {
    _Bool in_body = (data->req.headerline && !rtspc->in_header) && (data->req.size >= 0) && (data->req.bytecount < data->req.size);
    switch (rtspc->state) {
    case RTP_PARSE_SKIP:
      {
        do {
        } while (0);
        while (blen && buf[0] != '$') {
          if (!in_body && buf[0] == 'R' && data->set.rtspreq != 11L) {
            if (!strncmp(buf, "RTSP/", (blen < 5) ? blen : 5)) {
              if (*pconsumed) {
                do {
                } while (0);
              }
              rtspc->state = RTP_PARSE_SKIP;
              rtspc->in_header = 1;
              goto out;
            }
          }
          *pconsumed += 1;
          ++buf;
          .-blen;
          ++skip_len;
        }
        if (blen && buf[0] == '$') {
          if (skip_len) {
            result = rtp_write_body_junk(data, rtspc, buf - skip_len, skip_len);
            skip_len = 0;
            if (result)
              goto out;
          }
          if (curlx_dyn_addn(&rtspc->buf, buf, 1)) {
            result = CURLE_OUT_OF_MEMORY;
            goto out;
          }
          *pconsumed += 1;
          ++buf;
          .-blen;
          rtspc->state = RTP_PARSE_CHANNEL;
        }
        break;
      }
    case RTP_PARSE_CHANNEL:
      {
        int idx = ((unsigned char)buf[0]) / 8;
        int off = ((unsigned char)buf[0]) % 8;
        do {
        } while (0);
        if (!(data->state.rtp_channel_mask[idx] & (1 << off))) {
          rtspc->state = RTP_PARSE_SKIP;
          do {
          } while (0);
          do {
          } while (0);
          if (*pconsumed == 0) {
            result = rtp_write_body_junk(data, rtspc, curlx_dyn_ptr(&rtspc->buf), 1);
            if (result)
              goto out;
          } else {
            skip_len = 1;
          }
          curlx_dyn_free(&rtspc->buf);
          break;
        }
        rtspc->rtp_channel = (unsigned char)buf[0];
        if (curlx_dyn_addn(&rtspc->buf, buf, 1)) {
          result = CURLE_OUT_OF_MEMORY;
          goto out;
        }
        *pconsumed += 1;
        ++buf;
        .-blen;
        rtspc->state = RTP_PARSE_LEN;
        break;
      }
    case RTP_PARSE_LEN:
      {
        size_t rtp_len = curlx_dyn_len(&rtspc->buf);
        const char * rtp_buf;
        do {
        } while (0);
        if (curlx_dyn_addn(&rtspc->buf, buf, 1)) {
          result = CURLE_OUT_OF_MEMORY;
          goto out;
        }
        *pconsumed += 1;
        ++buf;
        .-blen;
        if (rtp_len == 2)
          break;
        rtp_buf = curlx_dyn_ptr(&rtspc->buf);
        rtspc->rtp_len = ((((unsigned int)((unsigned char)((rtp_buf)[2]))) << 8) | ((unsigned int)((unsigned char)((rtp_buf)[3])))) + 4;
        if (rtspc->rtp_len == 4) {
          do {
          } while (0);
          result = rtp_client_write(data, rtp_buf, rtspc->rtp_len);
          curlx_dyn_free(&rtspc->buf);
          rtspc->state = RTP_PARSE_SKIP;
          if (result)
            goto out;
          break;
        }
        rtspc->state = RTP_PARSE_DATA;
        break;
      }
    case RTP_PARSE_DATA:
      {
        size_t rtp_len = curlx_dyn_len(&rtspc->buf);
        size_t needed;
        do {
        } while (0);
        needed = rtspc->rtp_len - rtp_len;
        if (needed <= blen) {
          if (curlx_dyn_addn(&rtspc->buf, buf, needed)) {
            result = CURLE_OUT_OF_MEMORY;
            goto out;
          }
          *pconsumed += needed;
          buf += needed;
          blen -= needed;
          do {
          } while (0);
          result = rtp_client_write(data, curlx_dyn_ptr(&rtspc->buf), rtspc->rtp_len);
          curlx_dyn_free(&rtspc->buf);
          rtspc->state = RTP_PARSE_SKIP;
          if (result)
            goto out;
        } else {
          if (curlx_dyn_addn(&rtspc->buf, buf, blen)) {
            result = CURLE_OUT_OF_MEMORY;
            goto out;
          }
          *pconsumed += blen;
          buf += blen;
          blen = 0;
        }
        break;
      }
    default:
      do {
      } while (0);
    return CURLE_RECV_ERROR;
    }
  }
  out:
  if (!result && skip_len)
    result = rtp_write_body_junk(data, rtspc, buf - skip_len, skip_len);
  return result;
}

c_fn static CURLcode rtsp_rtp_write_resp(struct Curl_easy * data, const char * buf, size_t blen, _Bool is_eos) {
  struct rtsp_conn * rtspc = Curl_conn_meta_get(data->conn, "meta:proto:rtsp:conn");
  CURLcode result = CURLE_OK;
  size_t consumed = 0;
  if (!rtspc)
    return CURLE_FAILED_INIT;
  if (!data->req.header)
    rtspc->in_header = 0;
  if (!blen) {
    goto out;
  }
  do {
  } while (0);
  if (!rtspc->in_header) {
    result = rtsp_filter_rtp(data, rtspc, buf, blen, &consumed);
    if (result)
      goto out;
    buf += consumed;
    blen -= consumed;
    if (blen && !data->req.header)
      do {
      } while (0);
  }
  if (data->req.header && blen) {
    rtspc->in_header = 1;
    result = Curl_http_write_resp_hds(data, buf, blen, &consumed);
    if (result)
      goto out;
    buf += consumed;
    blen -= consumed;
    if (!data->req.header)
      rtspc->in_header = 0;
    if (!rtspc->in_header) {
      if (data->req.size <= -1) {
        data->req.size = 0;
        data->req.download_done = 1;
      }
      result = rtsp_filter_rtp(data, rtspc, buf, blen, &consumed);
      if (result)
        goto out;
      buf += consumed;
      blen -= consumed;
    }
  }
  if (rtspc->state != RTP_PARSE_SKIP)
    data->req.done = 0;
  do {
  } while (0);
  if (!result && (is_eos || blen)) {
    result = Curl_client_write(data, (1 << 0) | (is_eos ? (1 << 7) : 0), buf, blen);
  }
  out:
  if ((data->set.rtspreq == 11L) && (rtspc->state == RTP_PARSE_SKIP)) {
    data->req.download_done = 1;
  }
  return result;
}

c_fn static CURLcode rtsp_rtp_write_resp_hd(struct Curl_easy * data, const char * buf, size_t blen, _Bool is_eos) {
  return rtsp_rtp_write_resp(data, buf, blen, is_eos);
}

c_fn static CURLcode rtsp_parse_transport(struct Curl_easy * data, const char * transport) {
  const char * start;
  const char * end;
  start = transport;
  while (start && *start) {
    curlx_str_passblanks(&start);
    end = (const char *)(strchr(start, ';'));
    if (curl_strnequal(start, "interleaved=", ((sizeof(("interleaved="))) - 1))) {
      curl_off_t chan1;
      curl_off_t chan2;
      curl_off_t chan;
      const char * p = start + 12;
      if (!curlx_str_number(&p, &chan1, 255)) {
        unsigned char * rtp_channel_mask = data->state.rtp_channel_mask;
        chan2 = chan1;
        if (!curlx_str_single(&p, '-') && curlx_str_number(&p, &chan2, 255)) {
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "Unable to read the interleaved parameter from Transport header: [%s]", transport);
          } while (0);
          chan2 = chan1;
        }
        for (chan = chan1; chan <= chan2; chan++) {
          int idx = (int)chan / 8;
          int off = (int)chan % 8;
          rtp_channel_mask[idx] |= (unsigned char)(1 << off);
        }
      } else {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Unable to read the interleaved parameter from Transport header: [%s]", transport);
        } while (0);
      }
      break;
    }
    start = (!end) ? end : (end + 1);
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_rtsp_parseheader(struct Curl_easy * data, const char * header) {
  if (curl_strnequal(header, "CSeq:", ((sizeof(("CSeq:"))) - 1))) {
    curl_off_t CSeq = 0;
    struct RTSP * rtsp = Curl_meta_get(data, "meta:proto:rtsp:easy");
    const char * p = &header[5];
    if (!rtsp)
      return CURLE_FAILED_INIT;
    curlx_str_passblanks(&p);
    if (curlx_str_number(&p, &CSeq, (2147483647 * 2U + 1U))) {
      Curl_failf(data, "Unable to read the CSeq header: [%s]", header);
      return CURLE_RTSP_CSEQ_ERROR;
    }
    data->state.rtsp_CSeq_recv = rtsp->CSeq_recv = (uint32_t)CSeq;
  } else
    if (curl_strnequal(header, "Session:", ((sizeof(("Session:"))) - 1))) {
      const char * start;
      const char * end;
      const char * str;
      size_t idlen;
      start = header + 8;
      curlx_str_passblanks(&start);
      if (!*start) {
        Curl_failf(data, "Got a blank Session ID");
        return CURLE_RTSP_SESSION_ERROR;
      }
      end = start;
      while ((*end > ' ') && (*end != ';'))
        end++;
      idlen = end - start;
      if (!data->state.session_id)
        str = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_RTSP_SESSION_ID));
      else
        str = data->state.session_id;
      if (str) {
        if (strlen(str) != idlen || strncmp(start, str, idlen)) {
          Curl_failf(data, "Got RTSP Session ID Line [%s], but wanted ID [%s]", start, str);
          return CURLE_RTSP_SESSION_ERROR;
        }
      } else {
        void * mem = curlx_memdup0(start, idlen);
        if (!mem)
          return CURLE_OUT_OF_MEMORY;
        data->state.session_id = mem;
        Curl_peer_link(&data->state.rtsp_session_origin, data->state.origin);
      }
    } else
      if (curl_strnequal(header, "Transport:", ((sizeof(("Transport:"))) - 1))) {
        CURLcode result;
        result = rtsp_parse_transport(data, header + 10);
        if (result)
          return result;
      }
  return CURLE_OK;
}

c_global const struct Curl_protocol Curl_protocol_rtsp = {
  rtsp_setup_connection, Curl_http_setup_filters, rtsp_do, rtsp_done, 0, rtsp_connect, 0, 0,
  0, rtsp_do_pollset, 0, Curl_http_perform_pollset, 0, rtsp_rtp_write_resp, rtsp_rtp_write_resp_hd, rtsp_conn_is_dead,
  0, Curl_http_follow
};

c_tu_end sourceTU

end Curl.Lib.Rtsp
