import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Socks

open C99

c_tu_begin sourceTU "lib/socks.c"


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

c_typedef enum { CURLPX_OK, CURLPX_BAD_ADDRESS_TYPE, CURLPX_BAD_VERSION, CURLPX_CLOSED, CURLPX_GSSAPI, CURLPX_GSSAPI_PERMSG, CURLPX_GSSAPI_PROTECTION, CURLPX_IDENTD, CURLPX_IDENTD_DIFFER, CURLPX_LONG_HOSTNAME, CURLPX_LONG_PASSWD, CURLPX_LONG_USER, CURLPX_NO_AUTH, CURLPX_RECV_ADDRESS, CURLPX_RECV_AUTH, CURLPX_RECV_CONNECT, CURLPX_RECV_REQACK, CURLPX_REPLY_ADDRESS_TYPE_NOT_SUPPORTED, CURLPX_REPLY_COMMAND_NOT_SUPPORTED, CURLPX_REPLY_CONNECTION_REFUSED, CURLPX_REPLY_GENERAL_SERVER_FAILURE, CURLPX_REPLY_HOST_UNREACHABLE, CURLPX_REPLY_NETWORK_UNREACHABLE, CURLPX_REPLY_NOT_ALLOWED, CURLPX_REPLY_TTL_EXPIRED, CURLPX_REPLY_UNASSIGNED, CURLPX_REQUEST_FAILED, CURLPX_RESOLVE_HOST, CURLPX_SEND_AUTH, CURLPX_SEND_CONNECT, CURLPX_SEND_REQUEST, CURLPX_UNKNOWN_FAIL, CURLPX_UNKNOWN_MODE, CURLPX_USER_REJECTED, CURLPX_LAST } CURLproxycode;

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

c_proto void Curl_creds_link(struct Curl_creds * * pdest, struct Curl_creds * src);

c_proto void Curl_creds_unlink(struct Curl_creds * * pcreds);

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

c_proto _Bool Curl_cf_def_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data);

c_proto CURLcode Curl_cf_def_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_cf_def_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_cf_def_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2);

c_proto _Bool Curl_cf_def_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending);

c_proto CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto CURLcode Curl_cf_def_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx);

c_proto void Curl_conn_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_cfilter * cf_new);

c_proto void Curl_conn_cf_discard_chain(struct Curl_cfilter * * pcf, struct Curl_easy * data);

c_proto CURLcode Curl_conn_cf_get_ip_info(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * is_ipv6, struct ip_quadruple * ipquad);

c_proto CURLcode Curl_cf_recv_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, size_t maxlen, size_t * pnread);

c_proto CURLcode Curl_cf_send_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, const unsigned char * buf, size_t blen, size_t * pnwritten);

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

c_proto void Curl_bufq_reset(struct bufq * q);

c_proto void Curl_bufq_free(struct bufq * q);

c_proto size_t Curl_bufq_len(const struct bufq * q);

c_proto _Bool Curl_bufq_is_empty(const struct bufq * q);

c_proto CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_cwrite(struct bufq * q, const char * buf, size_t len, size_t * pnwritten);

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

c_proto _Bool Curl_is_ipv4addr(const char * address);

c_proto _Bool Curl_is_ipaddr(const char * address);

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

c_proto uint8_t Curl_resolv_dns_queries(struct Curl_easy * data, uint8_t ip_version);

c_proto void Curl_printable_address(const struct Curl_addrinfo * ai, char * buf, size_t bufsize);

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

c_proto CURLcode Curl_cf_ip_happy_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * origin, struct Curl_peer * peer, uint8_t transport_peer, struct Curl_peer * tunnel_peer, uint8_t tunnel_transport);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto CURLcode Curl_pollset_change(struct Curl_easy * data, struct easy_pollset * ps, curl_socket_t sock, int add_flags, int remove_flags);

c_proto CURLcode Curl_cf_socks_proxy_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * peer, struct Curl_peer * dest, uint8_t ip_version, uint8_t proxy_type, struct Curl_creds * creds);

c_global extern struct Curl_cftype Curl_cft_socks_proxy;

c_proto CURLcode Curl_dns_cf_add_addr_resolve(struct Curl_easy * data, struct Curl_cfilter * cf, struct Curl_peer * peer, uint8_t dns_queries, uint8_t transport);

c_proto CURLcode Curl_dns_cf_addr_result(struct Curl_cfilter * cf, struct Curl_peer * peer);

c_proto const struct Curl_addrinfo * Curl_dns_cf_get_ai(struct Curl_easy * data, struct Curl_cfilter * cf, struct Curl_peer * peer, int ai_family, unsigned int index);

c_proto int curlx_inet_pton(int af, const char * src, void * dst);

c_enum socks_state_t {
  SOCKS_ST_INIT,
  SOCKS4_ST_START,
  SOCKS4_ST_RESOLVING,
  SOCKS4_ST_SEND,
  SOCKS4_ST_RECV,
  SOCKS5_ST_START,
  SOCKS5_ST_REQ0_SEND,
  SOCKS5_ST_RESP0_RECV,
  SOCKS5_ST_GSSAPI_INIT,
  SOCKS5_ST_AUTH_INIT,
  SOCKS5_ST_AUTH_SEND,
  SOCKS5_ST_AUTH_RECV,
  SOCKS5_ST_REQ1_INIT,
  SOCKS5_ST_RESOLVING,
  SOCKS5_ST_REQ1_SEND,
  SOCKS5_ST_RESP1_RECV,
  SOCKS_ST_SUCCESS,
  SOCKS_ST_FAILED
};

c_struct socks_ctx {
  enum socks_state_t state;
  struct bufq iobuf;
  struct Curl_peer * peer;
  struct Curl_peer * dest;
  struct Curl_creds * creds;
  CURLproxycode presult;
  uint8_t ip_version;
  uint8_t ipv_used;
  uint8_t proxy_type;
  unsigned char version;
  curl_bit resolve_local : 1;
  curl_bit socks4a : 1;
  curl_bit socks5_addr_retried : 1;
};

c_fn static void socksstate(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, enum socks_state_t state) {
  enum socks_state_t oldstate = sx->state;
  if (oldstate == state)
    return;
  sx->state = state;
  (void)cf;
  (void)data;
}

c_fn static CURLproxycode socks_failed(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, CURLproxycode presult) {
  socksstate(sx, cf, data, SOCKS_ST_FAILED);
  sx->presult = presult;
  return presult;
}

c_fn static CURLproxycode socks_flush(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  CURLcode result;
  size_t nwritten;
  *done = 0;
  while (!Curl_bufq_is_empty(&sx->iobuf)) {
    result = Curl_cf_send_bufq(cf->next, data, &sx->iobuf, ((void *)0), 0, &nwritten);
    if (result == CURLE_AGAIN)
      return CURLPX_OK;
    else
      if (result) {
        Curl_failf(data, "Failed to send SOCKS request: %s", curl_easy_strerror(result));
        return socks_failed(sx, cf, data, CURLPX_SEND_CONNECT);
      }
  }
  *done = 1;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks_recv(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, size_t min_bytes, _Bool * done) {
  CURLcode result;
  size_t nread;
  *done = 0;
  while (Curl_bufq_len(&sx->iobuf) < min_bytes) {
    result = Curl_cf_recv_bufq(cf->next, data, &sx->iobuf, min_bytes - Curl_bufq_len(&sx->iobuf), &nread);
    if (result == CURLE_AGAIN)
      return CURLPX_OK;
    else
      if (result) {
        Curl_failf(data, "Failed to receive SOCKS response: %s", curl_easy_strerror(result));
        return CURLPX_RECV_CONNECT;
      } else
        if (!nread) {
          if (Curl_bufq_len(&sx->iobuf) < min_bytes) {
            Curl_failf(data, "Failed to receive SOCKS response, proxy closed connection");
            return CURLPX_RECV_CONNECT;
          }
          break;
        }
  }
  *done = 1;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks4_req_add_hd(struct socks_ctx * sx, struct Curl_easy * data) {
  unsigned char buf[4];
  size_t nwritten;
  CURLcode result;
  (void)data;
  buf[0] = 4;
  buf[1] = 1;
  buf[2] = (unsigned char)((sx->dest->port >> 8) & 255U);
  buf[3] = (unsigned char)(sx->dest->port & 255U);
  result = Curl_bufq_write(&sx->iobuf, buf, 4, &nwritten);
  if (result || (nwritten != 4))
    return CURLPX_SEND_REQUEST;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks4_req_add_user(struct socks_ctx * sx, struct Curl_easy * data) {
  CURLcode result;
  size_t nwritten;
  if (sx->creds) {
    size_t plen = strlen(sx->creds->user);
    if (plen > 255) {
      Curl_failf(data, "Too long SOCKS proxy username");
      return CURLPX_LONG_USER;
    }
    result = Curl_bufq_cwrite(&sx->iobuf, sx->creds->user, plen + 1, &nwritten);
    if (result || (nwritten != (plen + 1)))
      return CURLPX_SEND_REQUEST;
  } else {
    unsigned char b = 0;
    result = Curl_bufq_write(&sx->iobuf, &b, 1, &nwritten);
    if (result || (nwritten != 1))
      return CURLPX_SEND_REQUEST;
  }
  return CURLPX_OK;
}

c_fn static CURLproxycode socks4_resolving(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  const struct Curl_addrinfo * ai = ((void *)0);
  CURLcode result;
  size_t nwritten;
  *done = 0;
  result = Curl_dns_cf_addr_result(cf, sx->dest);
  if (result) {
    if (result != CURLE_AGAIN) {
      Curl_failf(data, "error %d resolving SOCKS destination %s:%u", (int)result, sx->dest->hostname, sx->dest->port);
      return CURLPX_RESOLVE_HOST;
    }
    return CURLPX_OK;
  }
  ai = Curl_dns_cf_get_ai(data, cf, sx->dest, 2, 0);
  if (ai) {
    struct sockaddr_in * saddr_in;
    char ipbuf[64];
    sx->ipv_used = 1L;
    Curl_printable_address(ai, ipbuf, (sizeof((ipbuf))));
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SOCKS4 connect to IPv4 %s (locally resolved)", ipbuf);
    } while (0);
    saddr_in = (struct sockaddr_in *)(void *)ai->ai_addr;
    result = Curl_bufq_write(&sx->iobuf, (unsigned char *)&saddr_in->sin_addr.s_addr, 4, &nwritten);
    if (result || (nwritten != 4))
      return CURLPX_SEND_REQUEST;
  } else {
    Curl_failf(data, "SOCKS4 connection to %s not supported", sx->dest->hostname);
    return CURLPX_RESOLVE_HOST;
  }
  *done = 1;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks4_check_resp(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data) {
  const unsigned char * resp;
  size_t rlen;
  if (!Curl_bufq_peek(&sx->iobuf, &resp, &rlen) || rlen < 8) {
    Curl_failf(data, "SOCKS4 reply is incomplete.");
    return CURLPX_RECV_CONNECT;
  }
  do {
  } while (0);
  if (resp[0]) {
    Curl_failf(data, "SOCKS4 reply has wrong version, version should be 0.");
    return CURLPX_BAD_VERSION;
  }
  switch (resp[1]) {
  case 90:
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SOCKS4%s request granted.", sx->socks4a ? "a" : "");
    } while (0);
  Curl_bufq_skip(&sx->iobuf, 8);
  return CURLPX_OK;
  case 91:
    Curl_failf(data, "[SOCKS] cannot complete SOCKS4 connection to %u.%u.%u.%u:%u. (%u), request rejected or failed.", resp[4], resp[5], resp[6], resp[7], (unsigned int)((resp[2] << 8) | resp[3]), resp[1]);
  return CURLPX_REQUEST_FAILED;
  case 92:
    Curl_failf(data, "[SOCKS] cannot complete SOCKS4 connection to %u.%u.%u.%u:%u. (%u), request rejected because SOCKS server cannot connect to identd on the client.", resp[4], resp[5], resp[6], resp[7], (unsigned int)((resp[2] << 8) | resp[3]), resp[1]);
  return CURLPX_IDENTD;
  case 93:
    Curl_failf(data, "[SOCKS] cannot complete SOCKS4 connection to %u.%u.%u.%u:%u. (%u), request rejected because the client program and identd report different user-ids.", resp[4], resp[5], resp[6], resp[7], (unsigned int)((resp[2] << 8) | resp[3]), resp[1]);
  return CURLPX_IDENTD_DIFFER;
  default:
    Curl_failf(data, "[SOCKS] cannot complete SOCKS4 connection to %u.%u.%u.%u:%u. (%u), Unknown.", resp[4], resp[5], resp[6], resp[7], (unsigned int)((resp[2] << 8) | resp[3]), resp[1]);
  return CURLPX_UNKNOWN_FAIL;
  }
}

c_fn static CURLproxycode socks4_connect(struct Curl_cfilter * cf, struct socks_ctx * sx, struct Curl_easy * data) {
  size_t nwritten;
  CURLproxycode presult;
  CURLcode result;
  _Bool done;
  process_state:
  switch (sx->state) {
  case SOCKS_ST_INIT:
    sx->version = 4;
  socksstate(sx, cf, data, SOCKS4_ST_START);
  __c_fallthrough;
  case SOCKS4_ST_START:
    Curl_bufq_reset(&sx->iobuf);
  sx->socks4a = (sx->proxy_type == 6L);
  sx->presult = CURLPX_OK;
  sx->ip_version = 1L;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "SOCKS4%s connecting to %s:%u", sx->socks4a ? "a" : "", sx->dest->hostname, sx->dest->port);
  } while (0);
  presult = socks4_req_add_hd(sx, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  if (!sx->resolve_local) {
    unsigned char buf[4] = { 0, 0, 0, 1 };
    size_t hlen = strlen(sx->dest->hostname) + 1;
    if (hlen > 255) {
      Curl_failf(data, "SOCKS4: too long hostname");
      return socks_failed(sx, cf, data, CURLPX_LONG_HOSTNAME);
    }
    result = Curl_bufq_write(&sx->iobuf, buf, 4, &nwritten);
    if (result || (nwritten != 4))
      return socks_failed(sx, cf, data, CURLPX_SEND_REQUEST);
    presult = socks4_req_add_user(sx, data);
    if (presult)
      return socks_failed(sx, cf, data, presult);
    result = Curl_bufq_cwrite(&sx->iobuf, sx->dest->hostname, hlen, &nwritten);
    if (result || (nwritten != hlen))
      return socks_failed(sx, cf, data, CURLPX_SEND_REQUEST);
    socksstate(sx, cf, data, SOCKS4_ST_SEND);
    goto process_state;
  }
  socksstate(sx, cf, data, SOCKS4_ST_RESOLVING);
  __c_fallthrough;
  case SOCKS4_ST_RESOLVING:
    presult = socks4_resolving(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  if (!done)
    return CURLPX_OK;
  presult = socks4_req_add_user(sx, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  socksstate(sx, cf, data, SOCKS4_ST_SEND);
  __c_fallthrough;
  case SOCKS4_ST_SEND:
    presult = socks_flush(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  socksstate(sx, cf, data, SOCKS4_ST_RECV);
  __c_fallthrough;
  case SOCKS4_ST_RECV:
    presult = socks_recv(sx, cf, data, 8, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  presult = socks4_check_resp(sx, cf, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  socksstate(sx, cf, data, SOCKS_ST_SUCCESS);
  __c_fallthrough;
  case SOCKS_ST_SUCCESS:
    return CURLPX_OK;
  case SOCKS_ST_FAILED:
    do {
    } while (0);
  return sx->presult;
  default:
    do {
    } while (0);
  return socks_failed(sx, cf, data, CURLPX_SEND_REQUEST);
  }
}

c_fn static CURLproxycode socks5_req0_init(struct Curl_cfilter * cf, struct socks_ctx * sx, struct Curl_easy * data) {
  const unsigned char auth = data->set.socks5auth;
  unsigned char req[5];
  unsigned char nauths;
  size_t req_len;
  size_t nwritten;
  CURLcode result;
  if (!sx->resolve_local && strlen(sx->dest->hostname) > 255) {
    Curl_failf(data, "SOCKS5: the destination hostname is too long to be resolved remotely by the proxy.");
    return CURLPX_LONG_HOSTNAME;
  }
  if (auth & ~((((unsigned long)1) << 0) | (((unsigned long)1) << 2)))
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "warning: unsupported value passed to CURLOPT_SOCKS5_AUTH: %u", auth);
    } while (0);
  if (!(auth & (((unsigned long)1) << 0)))
    Curl_creds_unlink(&sx->creds);
  if ((_Bool)(cf)->chain->primary)
    (cf)->chain->conn->bits.socks5_authenticated = 0;
  req[0] = 5;
  nauths = 0;
  if (!data->set.socks5_auth_only) {
    ++nauths;
    req[1 + nauths] = 0;
  }
  if (sx->creds) {
    ++nauths;
    req[1 + nauths] = 2;
  }
  if (!nauths) {
    Curl_failf(data, "SOCKS5: no acceptable authentication method is available.");
    return CURLPX_NO_AUTH;
  }
  req[1] = nauths;
  req_len = 2 + nauths;
  result = Curl_bufq_write(&sx->iobuf, req, req_len, &nwritten);
  if (result || (nwritten != req_len))
    return CURLPX_SEND_REQUEST;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks5_check_resp0(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data) {
  const unsigned char * resp;
  unsigned char auth_mode;
  size_t rlen;
  if (!Curl_bufq_peek(&sx->iobuf, &resp, &rlen) || rlen < 2) {
    Curl_failf(data, "SOCKS5 initial reply is incomplete.");
    return CURLPX_RECV_CONNECT;
  }
  if (resp[0] != 5) {
    Curl_failf(data, "Received invalid version in initial SOCKS5 response.");
    return CURLPX_BAD_VERSION;
  }
  auth_mode = resp[1];
  Curl_bufq_skip(&sx->iobuf, 2);
  switch (auth_mode) {
  case 0:
    if (data->set.socks5_auth_only) {
      Curl_failf(data, "SOCKS5 proxy selected no authentication.");
      return CURLPX_NO_AUTH;
    }
  socksstate(sx, cf, data, SOCKS5_ST_REQ1_INIT);
  return CURLPX_OK;
  case 1:
    if (data->set.socks5auth & (((unsigned long)1) << 2)) {
      if ((_Bool)(cf)->chain->primary)
        (cf)->chain->conn->bits.socks5_authenticated = 1;
      socksstate(sx, cf, data, SOCKS5_ST_GSSAPI_INIT);
      return CURLPX_OK;
    }
  Curl_failf(data, "SOCKS5 GSSAPI per-message authentication is not enabled.");
  return CURLPX_GSSAPI_PERMSG;
  case 2:
    if (data->set.socks5auth & (((unsigned long)1) << 0)) {
      if ((_Bool)(cf)->chain->primary)
        (cf)->chain->conn->bits.socks5_authenticated = 1;
      socksstate(sx, cf, data, SOCKS5_ST_AUTH_INIT);
      return CURLPX_OK;
    }
  Curl_failf(data, "BASIC authentication proposed but not enabled.");
  return CURLPX_NO_AUTH;
  case 255:
    Curl_failf(data, "No authentication method was acceptable.");
  return CURLPX_NO_AUTH;
  default:
    Curl_failf(data, "Unknown SOCKS5 mode attempted to be used by server.");
  return CURLPX_UNKNOWN_MODE;
  }
}

c_fn static CURLproxycode socks5_auth_init(struct Curl_cfilter * cf, struct socks_ctx * sx, struct Curl_easy * data) {
  size_t ulen = 0;
  size_t plen = 0;
  size_t nwritten;
  unsigned char buf[2];
  CURLcode result;
  if (sx->creds) {
    ulen = strlen(sx->creds->user);
    plen = strlen(sx->creds->passwd);
    if (ulen > 255) {
      Curl_failf(data, "Excessive username length for proxy auth");
      return CURLPX_LONG_USER;
    }
    if (plen > 255) {
      Curl_failf(data, "Excessive password length for proxy auth");
      return CURLPX_LONG_PASSWD;
    }
  }
  buf[0] = 1;
  buf[1] = (unsigned char)ulen;
  result = Curl_bufq_write(&sx->iobuf, buf, 2, &nwritten);
  if (result || (nwritten != 2))
    return CURLPX_SEND_REQUEST;
  if (ulen) {
    result = Curl_bufq_cwrite(&sx->iobuf, sx->creds->user, ulen, &nwritten);
    if (result || (nwritten != ulen))
      return CURLPX_SEND_REQUEST;
  }
  buf[0] = (unsigned char)plen;
  result = Curl_bufq_write(&sx->iobuf, buf, 1, &nwritten);
  if (result || (nwritten != 1))
    return CURLPX_SEND_REQUEST;
  if (plen) {
    result = Curl_bufq_cwrite(&sx->iobuf, sx->creds->passwd, plen, &nwritten);
    if (result || (nwritten != plen))
      return CURLPX_SEND_REQUEST;
  }
  socksstate(sx, cf, data, SOCKS5_ST_AUTH_SEND);
  return CURLPX_OK;
}

c_fn static CURLproxycode socks5_check_auth_resp(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data) {
  const unsigned char * resp;
  unsigned char auth_status;
  size_t rlen;
  (void)cf;
  if (!Curl_bufq_peek(&sx->iobuf, &resp, &rlen) || rlen < 2) {
    Curl_failf(data, "SOCKS5 sub-negotiation response incomplete.");
    return CURLPX_RECV_CONNECT;
  }
  auth_status = resp[1];
  if (auth_status) {
    Curl_failf(data, "User was rejected by the SOCKS5 server (%d %d).", resp[0], resp[1]);
    return CURLPX_USER_REJECTED;
  }
  Curl_bufq_skip(&sx->iobuf, 2);
  return CURLPX_OK;
}

c_fn static CURLproxycode socks5_req1_init(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data) {
  unsigned char req[5];
  unsigned char ipbuf[16];
  const unsigned char * destination;
  unsigned char desttype;
  unsigned char destlen;
  unsigned char hdlen;
  size_t nwritten;
  CURLcode result;
  req[0] = 5;
  req[1] = 1;
  req[2] = 0;
  if (sx->resolve_local) {
    result = Curl_bufq_write(&sx->iobuf, req, 3, &nwritten);
    if (result || (nwritten != 3))
      return CURLPX_SEND_REQUEST;
    return CURLPX_OK;
  }
  if (strchr(sx->dest->hostname, ':')) {
    desttype = 4;
    destination = ipbuf;
    destlen = 16;
    if (curlx_inet_pton(10, sx->dest->hostname, ipbuf) != 1)
      return CURLPX_BAD_ADDRESS_TYPE;
  } else
    if (curlx_inet_pton(2, sx->dest->hostname, ipbuf) == 1) {
      desttype = 1;
      destination = ipbuf;
      destlen = 4;
    } else {
      const size_t hostname_len = strlen(sx->dest->hostname);
      do {
      } while (0);
      desttype = 3;
      destination = (const unsigned char *)sx->dest->hostname;
      destlen = (unsigned char)hostname_len;
    }
  req[3] = desttype;
  req[4] = destlen;
  hdlen = (desttype == 3) ? 5 : 4;
  result = Curl_bufq_write(&sx->iobuf, req, hdlen, &nwritten);
  if (result || (nwritten != hdlen))
    return CURLPX_SEND_REQUEST;
  result = Curl_bufq_write(&sx->iobuf, destination, destlen, &nwritten);
  if (result || (nwritten != destlen))
    return CURLPX_SEND_REQUEST;
  req[0] = (unsigned char)((sx->dest->port >> 8) & 255);
  req[1] = (unsigned char)(sx->dest->port & 255);
  result = Curl_bufq_write(&sx->iobuf, req, 2, &nwritten);
  if (result || (nwritten != 2))
    return CURLPX_SEND_REQUEST;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "SOCKS5 connect to %s:%u (remotely resolved)", sx->dest->hostname, sx->dest->port);
  } while (0);
  return CURLPX_OK;
}

c_fn static CURLproxycode socks5_resolving(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  const struct Curl_addrinfo * ai = ((void *)0);
  char dest[46];
  const unsigned char * destination = ((void *)0);
  unsigned char desttype = 1;
  unsigned char destlen = 4;
  unsigned char req[2];
  CURLcode result;
  CURLproxycode presult = CURLPX_OK;
  size_t nwritten;
  *done = 0;
  result = Curl_dns_cf_addr_result(cf, sx->dest);
  if (result) {
    if (result != CURLE_AGAIN) {
      Curl_failf(data, "error %d resolving SOCKS destination %s:%u", (int)result, sx->dest->hostname, sx->dest->port);
      return CURLPX_RESOLVE_HOST;
    }
    return CURLPX_OK;
  }
  if (sx->ip_version != 1L)
    ai = Curl_dns_cf_get_ai(data, cf, sx->dest, 10, 0);
  if (!ai && ((sx->ip_version != 2L) || (!sx->socks5_addr_retried && Curl_is_ipv4addr(sx->dest->hostname))))
    ai = Curl_dns_cf_get_ai(data, cf, sx->dest, 2, 0);
  if (!ai) {
    Curl_failf(data, "Failed to resolve \"%s\" for SOCKS5 connect.", sx->dest->hostname);
    presult = CURLPX_RESOLVE_HOST;
    goto out;
  }
  Curl_printable_address(ai, dest, (sizeof((dest))));
  if (ai->ai_family == 2) {
    struct sockaddr_in * saddr_in;
    desttype = 1;
    destlen = 4;
    saddr_in = (struct sockaddr_in *)(void *)ai->ai_addr;
    destination = (const unsigned char *)&saddr_in->sin_addr.s_addr;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SOCKS5 connect to %s:%u (locally resolved)", dest, sx->dest->port);
    } while (0);
    sx->ipv_used = 1L;
  } else
    if (ai->ai_family == 10) {
      struct sockaddr_in6 * saddr_in6;
      desttype = 4;
      destlen = 16;
      saddr_in6 = (struct sockaddr_in6 *)(void *)ai->ai_addr;
      destination = (const unsigned char *)&saddr_in6->sin6_addr.__in6_u.__u6_addr8;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SOCKS5 connect to [%s]:%u (locally resolved)", dest, sx->dest->port);
      } while (0);
      sx->ipv_used = 2L;
    }
  if (!destination) {
    Curl_failf(data, "SOCKS5 connection to %s not supported", dest);
    presult = CURLPX_RESOLVE_HOST;
    goto out;
  }
  req[0] = desttype;
  result = Curl_bufq_write(&sx->iobuf, req, 1, &nwritten);
  if (result || (nwritten != 1)) {
    presult = CURLPX_SEND_REQUEST;
    goto out;
  }
  result = Curl_bufq_write(&sx->iobuf, destination, destlen, &nwritten);
  if (result || (nwritten != destlen)) {
    presult = CURLPX_SEND_REQUEST;
    goto out;
  }
  req[0] = (unsigned char)((sx->dest->port >> 8) & 255U);
  req[1] = (unsigned char)(sx->dest->port & 255U);
  result = Curl_bufq_write(&sx->iobuf, req, 2, &nwritten);
  if (result || (nwritten != 2)) {
    presult = CURLPX_SEND_REQUEST;
    goto out;
  }
  out:
  *done = (presult == CURLPX_OK);
  return presult;
}

c_fn static CURLproxycode socks5_recv_resp1(struct socks_ctx * sx, struct Curl_cfilter * cf, struct Curl_easy * data, int * sx_code, _Bool * done) {
  const unsigned char * resp;
  size_t rlen;
  size_t resp_len = 8;
  CURLproxycode presult;
  *sx_code = 0;
  presult = socks_recv(sx, cf, data, resp_len, done);
  if (presult)
    return presult;
  else
    if (!*done)
      return CURLPX_OK;
  if (!Curl_bufq_peek(&sx->iobuf, &resp, &rlen) || rlen < resp_len) {
    Curl_failf(data, "SOCKS5 response is incomplete.");
    return CURLPX_RECV_CONNECT;
  }
  if (resp[0] != 5) {
    Curl_failf(data, "SOCKS5 reply has version %d, version should be 5.", resp[0]);
    return CURLPX_BAD_VERSION;
  }
  *sx_code = resp[1];
  switch (resp[3]) {
  case 1:
    resp_len = 4 + 4 + 2;
  break;
  case 3:
    resp_len = 4 + 1 + resp[4] + 2;
  break;
  case 4:
    resp_len = 4 + 16 + 2;
  break;
  default:
    Curl_failf(data, "SOCKS5 reply has wrong address type.");
  return CURLPX_BAD_ADDRESS_TYPE;
  }
  presult = socks_recv(sx, cf, data, resp_len, done);
  if (presult)
    return presult;
  else
    if (!*done)
      return CURLPX_OK;
  if (!Curl_bufq_peek(&sx->iobuf, &resp, &rlen) || rlen < resp_len) {
    Curl_failf(data, "SOCKS5 response is incomplete.");
    return CURLPX_RECV_CONNECT;
  }
  if (*sx_code) {
    CURLproxycode rc = CURLPX_REPLY_UNASSIGNED;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "proxy replied with code=%d", *sx_code);
    } while (0);
    if (*sx_code < 9) {
      static const CURLproxycode lookup[9] = {
        CURLPX_OK, CURLPX_REPLY_GENERAL_SERVER_FAILURE, CURLPX_REPLY_NOT_ALLOWED, CURLPX_REPLY_NETWORK_UNREACHABLE, CURLPX_REPLY_HOST_UNREACHABLE, CURLPX_REPLY_CONNECTION_REFUSED, CURLPX_REPLY_TTL_EXPIRED, CURLPX_REPLY_COMMAND_NOT_SUPPORTED,
        CURLPX_REPLY_ADDRESS_TYPE_NOT_SUPPORTED
      };
      rc = lookup[*sx_code];
    }
    return rc;
  }
  *done = 1;
  return CURLPX_OK;
}

c_fn static CURLproxycode socks5_connect(struct Curl_cfilter * cf, struct socks_ctx * sx, struct Curl_easy * data, _Bool * pretry) {
  CURLproxycode presult;
  _Bool done;
  *pretry = 0;
  process_state:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "socks5_connect, state=%d", (int)sx->state);
  } while (0);
  switch (sx->state) {
  case SOCKS_ST_INIT:
    sx->version = 5;
  Curl_bufq_reset(&sx->iobuf);
  socksstate(sx, cf, data, SOCKS5_ST_START);
  __c_fallthrough;
  case SOCKS5_ST_START:
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
        Curl_trc_cf_infof(data, cf, "SOCKS5: connecting to %s:%u", sx->dest->hostname, sx->dest->port);
    } while (0);
  presult = socks5_req0_init(cf, sx, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  socksstate(sx, cf, data, SOCKS5_ST_REQ0_SEND);
  __c_fallthrough;
  case SOCKS5_ST_REQ0_SEND:
    presult = socks_flush(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  socksstate(sx, cf, data, SOCKS5_ST_RESP0_RECV);
  __c_fallthrough;
  case SOCKS5_ST_RESP0_RECV:
    presult = socks_recv(sx, cf, data, 2, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  presult = socks5_check_resp0(sx, cf, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  goto process_state;
  case SOCKS5_ST_GSSAPI_INIT:
    {
      Curl_failf(data, "SOCKS5 GSSAPI per-message authentication is not supported.");
      return socks_failed(sx, cf, data, CURLPX_GSSAPI_PERMSG);
    }
  case SOCKS5_ST_AUTH_INIT:
    presult = socks5_auth_init(cf, sx, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  socksstate(sx, cf, data, SOCKS5_ST_AUTH_SEND);
  __c_fallthrough;
  case SOCKS5_ST_AUTH_SEND:
    presult = socks_flush(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  socksstate(sx, cf, data, SOCKS5_ST_AUTH_RECV);
  __c_fallthrough;
  case SOCKS5_ST_AUTH_RECV:
    presult = socks_recv(sx, cf, data, 2, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  presult = socks5_check_auth_resp(sx, cf, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  socksstate(sx, cf, data, SOCKS5_ST_REQ1_INIT);
  __c_fallthrough;
  case SOCKS5_ST_REQ1_INIT:
    presult = socks5_req1_init(sx, cf, data);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  if (!sx->resolve_local) {
    socksstate(sx, cf, data, SOCKS5_ST_REQ1_SEND);
    goto process_state;
  }
  socksstate(sx, cf, data, SOCKS5_ST_RESOLVING);
  __c_fallthrough;
  case SOCKS5_ST_RESOLVING:
    presult = socks5_resolving(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  if (!done)
    return CURLPX_OK;
  socksstate(sx, cf, data, SOCKS5_ST_REQ1_SEND);
  __c_fallthrough;
  case SOCKS5_ST_REQ1_SEND:
    presult = socks_flush(sx, cf, data, &done);
  if (presult)
    return socks_failed(sx, cf, data, presult);
  else
    if (!done)
      return CURLPX_OK;
  socksstate(sx, cf, data, SOCKS5_ST_RESP1_RECV);
  __c_fallthrough;
  case SOCKS5_ST_RESP1_RECV:
    {
      int sx_code;
      presult = socks5_recv_resp1(sx, cf, data, &sx_code, &done);
      if ((presult == CURLPX_REPLY_ADDRESS_TYPE_NOT_SUPPORTED) && sx->resolve_local && !sx->socks5_addr_retried && !Curl_is_ipaddr(sx->dest->hostname) && (sx->ip_version == 0L)) {
        uint8_t alt_ipv = (sx->ipv_used == 2L) ? 1L : 2L;
        if (Curl_dns_cf_get_ai(data, cf, sx->dest, (alt_ipv == 2L) ? 10 : 2, 0)) {
          do {
            if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
              Curl_trc_cf_infof(data, cf, "proxy does not support %s, trying the other one", (alt_ipv == 1L) ? "ipv6" : "ipv4");
          } while (0);
          sx->socks5_addr_retried = 1;
          sx->ip_version = alt_ipv;
          *pretry = 1;
          socksstate(sx, cf, data, SOCKS_ST_INIT);
          return presult;
        }
      }
      if (presult) {
        Curl_failf(data, "cannot complete SOCKS5 connection to %s. (%d)", sx->dest->hostname, sx_code);
        return socks_failed(sx, cf, data, presult);
      }
      if (!done)
        return CURLPX_OK;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "SOCKS5 request granted.");
      } while (0);
      socksstate(sx, cf, data, SOCKS_ST_SUCCESS);
      __c_fallthrough;
    }
  case SOCKS_ST_SUCCESS:
    return CURLPX_OK;
  case SOCKS_ST_FAILED:
    do {
    } while (0);
  return sx->presult;
  default:
    do {
    } while (0);
  return socks_failed(sx, cf, data, CURLPX_SEND_REQUEST);
  }
}

c_fn static void socks_proxy_ctx_free(struct socks_ctx * ctx) {
  if (ctx) {
    Curl_peer_unlink(&ctx->peer);
    Curl_peer_unlink(&ctx->dest);
    Curl_creds_unlink(&ctx->creds);
    Curl_bufq_free(&ctx->iobuf);
    Curl_cfree(ctx);
  }
}

c_fn static CURLcode socks_proxy_cf_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  struct socks_ctx * ctx = cf->ctx;
  CURLproxycode pxresult = CURLPX_OK;
  CURLcode result;
  _Bool retry = 0;
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  do_connect:
  result = cf->next->cft->do_connect(cf->next, data, done);
  if (result || !*done)
    return result;
  switch (ctx->proxy_type) {
  case 5L:
  case 7L:
    pxresult = socks5_connect(cf, ctx, data, &retry);
  if (pxresult && retry) {
    Curl_conn_cf_discard_chain(&cf->next, data);
    result = Curl_cf_ip_happy_insert_after(cf, data, ctx->peer, ctx->peer, ctx->peer->unix_socket ? 6 : 3, ((void *)0), 3);
    if (!result) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "opening new connection for retry");
      } while (0);
      goto do_connect;
    }
  }
  break;
  case 4L:
  case 6L:
    pxresult = socks4_connect(cf, ctx, data);
  break;
  default:
    do {
    } while (0);
  result = CURLE_COULDNT_CONNECT;
  goto out;
  }
  if (pxresult) {
    result = CURLE_PROXY;
    data->info.pxcode = (uint8_t)pxresult;
    goto out;
  } else
    if (ctx->state != SOCKS_ST_SUCCESS)
      goto out;
  if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1)))) {
    struct ip_quadruple ipquad;
    _Bool is_ipv6;
    if (!Curl_conn_cf_get_ip_info(cf->next, data, &is_ipv6, &ipquad))
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Opened %sSOCKS connection from %s port %d to %s port %d (via %s port %u)", !(_Bool)(cf)->chain->primary ? "2nd " : "", ipquad.local_ip, ipquad.local_port, ctx->dest->hostname, ctx->dest->port, ipquad.remote_ip, ipquad.remote_port);
      } while (0);
    else
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Opened %sSOCKS connection", !(_Bool)(cf)->chain->primary ? "2nd " : "");
      } while (0);
  }
  cf->connected = 1;
  out:
  *done = (_Bool)cf->connected;
  if (*done || result)
    Curl_creds_unlink(&ctx->creds);
  return result;
}

c_fn static CURLcode socks_cf_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  struct socks_ctx * sx = cf->ctx;
  CURLcode result = CURLE_OK;
  if (!cf->connected && sx) {
    curl_socket_t sock = cf->chain->sock;
    switch (sx->state) {
    case SOCKS4_ST_SEND:
    case SOCKS5_ST_REQ0_SEND:
    case SOCKS5_ST_AUTH_SEND:
    case SOCKS5_ST_REQ1_SEND:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "adjust pollset out (%d)", (int)sx->state);
      } while (0);
    result = Curl_pollset_change(data, ps, sock, 2, 1);
    break;
    default:
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "adjust pollset in (%d)", (int)sx->state);
      } while (0);
    result = Curl_pollset_change(data, ps, sock, 1, 2);
    break;
    }
  }
  return result;
}

c_fn static void socks_proxy_cf_destroy(struct Curl_cfilter * cf, struct Curl_easy * data) {
  (void)data;
  socks_proxy_ctx_free(cf->ctx);
  cf->ctx = ((void *)0);
}

c_fn static CURLcode socks_cf_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2) {
  struct socks_ctx * sx = cf->ctx;
  switch (query) {
  case 11:
    if (sx) {
      *pres1 = sx->dest->port;
      *((const char * *)pres2) = sx->dest->hostname;
      return CURLE_OK;
    }
  break;
  case 15:
    {
      const char * * palpn = pres2;
      do {
      } while (0);
      *palpn = ((void *)0);
      return CURLE_OK;
    }
  default:
    break;
  }
  return cf->next ? cf->next->cft->query(cf->next, data, query, pres1, pres2) : CURLE_UNKNOWN_OPTION;
}

c_global struct Curl_cftype Curl_cft_socks_proxy = {
  "SOCKS", (1 << 0) | (1 << 3), 0, socks_proxy_cf_destroy, socks_proxy_cf_connect, Curl_cf_def_shutdown, socks_cf_adjust_pollset, Curl_cf_def_data_pending,
  Curl_cf_def_send, Curl_cf_def_recv, Curl_cf_def_cntrl, Curl_cf_def_conn_is_alive, Curl_cf_def_conn_keep_alive, socks_cf_query
};

c_fn CURLcode Curl_cf_socks_proxy_insert_after(struct Curl_cfilter * cf_at, struct Curl_easy * data, struct Curl_peer * peer, struct Curl_peer * dest, uint8_t ip_version, uint8_t proxy_type, struct Curl_creds * creds) {
  struct Curl_cfilter * cf;
  struct socks_ctx * ctx;
  _Bool resolve_local = 0;
  uint8_t dns_queries = Curl_resolv_dns_queries(data, ip_version);
  CURLcode result;
  if (!dest)
    return CURLE_FAILED_INIT;
  switch (proxy_type) {
  case 5L:
    resolve_local = 1;
  break;
  case 7L:
    break;
  case 4L:
    resolve_local = 1;
  dns_queries = (uint8_t)(dns_queries & ~(1U << 1));
  break;
  case 6L:
    break;
  default:
    Curl_failf(data, "unknown proxytype %d option given", proxy_type);
  return CURLE_COULDNT_CONNECT;
  }
  ctx = Curl_ccalloc(1, (sizeof((*ctx))));
  if (!ctx) {
    return CURLE_OUT_OF_MEMORY;
  }
  Curl_peer_link(&ctx->peer, peer);
  Curl_peer_link(&ctx->dest, dest);
  ctx->ip_version = ip_version;
  ctx->proxy_type = proxy_type;
  ctx->resolve_local = resolve_local;
  Curl_creds_link(&ctx->creds, creds);
  Curl_bufq_init2(&ctx->iobuf, 1024, 1, (1 << 0));
  result = Curl_cf_create(&cf, &Curl_cft_socks_proxy, ctx);
  if (!result) {
    Curl_conn_cf_insert_after(cf_at, cf);
    if (ctx->resolve_local) {
      result = Curl_dns_cf_add_addr_resolve(data, cf_at, ctx->dest, dns_queries, 3);
    }
  } else
    socks_proxy_ctx_free(ctx);
  return result;
}

c_tu_end sourceTU

end Curl.Lib.Socks
