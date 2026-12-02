import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Ws

open C99

c_tu_begin sourceTU "lib/ws.c"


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

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax);

c_proto curl_off_t curlx_uztoso(size_t uznum);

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

c_struct curl_ws_frame {
  int age;
  int flags;
  curl_off_t offset;
  curl_off_t bytesleft;
  size_t len;
};

c_pp "CURLcode curl_ws_recv(CURL *, void *, size_t, size_t *, const struct curl_ws_frame **) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_ws_recv(CURL * curl, void * buffer, size_t buflen, size_t * recv, const struct curl_ws_frame * * metap);

c_pp "CURLcode curl_ws_send(CURL *, const void *, size_t, size_t *, curl_off_t, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_ws_send(CURL * curl, const void * buffer_arg, size_t buflen, size_t * sent, curl_off_t fragsize, unsigned int flags);

c_pp "CURLcode curl_ws_start_frame(CURL *, unsigned int, curl_off_t) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_ws_start_frame(CURL * curl, unsigned int flags, curl_off_t frame_len);

c_pp "const struct curl_ws_frame * curl_ws_meta(CURL *) __attribute__((visibility(\"default\")));"
c_proto const struct curl_ws_frame * curl_ws_meta(CURL * curl);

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

c_proto CURLcode curlx_dyn_addf(struct dynbuf * s, const char * fmt, ...);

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

c_proto void Curl_bufq_init2(struct bufq * q, size_t chunk_size, size_t max_chunks, int opts);

c_proto void Curl_bufq_reset(struct bufq * q);

c_proto void Curl_bufq_free(struct bufq * q);

c_proto size_t Curl_bufq_len(const struct bufq * q);

c_proto _Bool Curl_bufq_is_empty(const struct bufq * q);

c_proto _Bool Curl_bufq_is_full(const struct bufq * q);

c_proto CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_cread(struct bufq * q, char * buf, size_t len, size_t * pnread);

c_proto _Bool Curl_bufq_peek(struct bufq * q, const uint8_t * * pbuf, size_t * plen);

c_proto void Curl_bufq_skip(struct bufq * q, size_t amount);

c_typedef_fn CURLcode Curl_bufq_reader(void *, uint8_t *, size_t, size_t *);

c_proto CURLcode Curl_bufq_slurp(struct bufq * q, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread);

c_fwd struct UserDefined;

c_enum upgrade101 { UPGR101_NONE, UPGR101_WS, UPGR101_H2, UPGR101_RECEIVED };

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

c_enum {
  HTTPREQ_GET,
  HTTPREQ_POST,
  HTTPREQ_POST_FORM,
  HTTPREQ_POST_MIME,
  HTTPREQ_PUT,
  HTTPREQ_HEAD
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

c_proto CURLcode Curl_http_setup_conn(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_http_setup_filters(struct Curl_easy * data, struct Curl_cfilter * cf);

c_proto CURLcode Curl_http(struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_http_done(struct Curl_easy * data, CURLcode status, _Bool premature);

c_proto CURLcode Curl_http_doing_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_http_perform_pollset(struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_http_write_resp(struct Curl_easy * data, const char * buf, size_t blen, _Bool is_eos);

c_proto CURLcode Curl_http_write_resp_hd(struct Curl_easy * data, const char * hd, size_t hdlen, _Bool is_eos);

c_proto CURLcode Curl_http_follow(struct Curl_easy * data, const char * newurl, followtype type);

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

c_global extern const struct Curl_protocol Curl_protocol_ws;

c_proto CURLcode Curl_ws_request(struct Curl_easy * data, struct dynbuf * req);

c_proto CURLcode Curl_ws_accept(struct Curl_easy * data, const char * mem, size_t nread);

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_conn_meta_set(struct connectdata * conn, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_conn_meta_get(struct connectdata * conn, const char * key);

c_proto CURLcode Curl_rand_bytes(struct Curl_easy * data, unsigned char * rnd, size_t num);

c_proto CURLcode curlx_base64_encode(const uint8_t * inputbuff, size_t insize, char * * outptr, size_t * outlen);

c_proto CURLcode Curl_cf_recvbuf_add(struct Curl_easy * data, const uint8_t * buf, size_t blen);

c_proto timediff_t Curl_timeleft_ms(struct Curl_easy * data);

c_proto curl_socket_t Curl_getconnectinfo(struct Curl_easy * data, struct connectdata * * connp);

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

c_proto struct Curl_cwriter * Curl_cwriter_get_by_type(struct Curl_easy * data, const struct Curl_cwtype * cwt);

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

c_proto _Bool Curl_creader_def_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_def_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset);

c_proto CURLcode Curl_creader_def_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode);

c_proto _Bool Curl_creader_def_is_paused(struct Curl_easy * data, struct Curl_creader * reader);

c_proto void Curl_creader_def_done(struct Curl_easy * data, struct Curl_creader * reader, int premature);

c_proto CURLcode Curl_creader_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos);

c_proto void Curl_creader_clear_eos(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_create(struct Curl_creader * * preader, struct Curl_easy * data, const struct Curl_crtype * crt, Curl_creader_phase phase);

c_proto void Curl_creader_free(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_add(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_write(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_read(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_ws;

c_proto void Curl_trc_ws(struct Curl_easy * data, const char * fmt, ...);

c_global extern struct curl_trc_feat Curl_trc_feat_read;

c_global extern struct curl_trc_feat Curl_trc_feat_write;

c_proto CURLcode Curl_senddata(struct Curl_easy * data, const void * buffer, size_t buflen, size_t * n);

c_proto CURLcode Curl_connect_only_attach(struct Curl_easy * data);

c_proto char * Curl_checkheaders(const struct Curl_easy * data, const char * thisheader, const size_t thislen);

c_proto CURLcode Curl_xfer_send(struct Curl_easy * data, const void * buf, size_t blen, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_easy_recv(struct Curl_easy * data, void * buffer, size_t buflen, size_t * n);

c_proto int Curl_socket_check(curl_socket_t readfd, curl_socket_t writefd, timediff_t timeout_ms);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_enum ws_dec_state { WS_DEC_INIT, WS_DEC_HEAD, WS_DEC_PAYLOAD };

c_struct ws_decoder {
  int frame_age;
  int frame_flags;
  curl_off_t payload_offset;
  curl_off_t payload_len;
  uint8_t head[10];
  int head_len;
  int head_total;
  enum ws_dec_state state;
  int cont_flags;
  curl_bit seen_close : 1;
};

c_struct ws_encoder {
  curl_off_t payload_len;
  curl_off_t payload_remain;
  unsigned int xori;
  unsigned int maskpool_left;
  uint8_t mask[4];
  uint8_t firstbyte;
  curl_bit contfragment : 1;
  uint8_t maskpool[256];
};

c_struct ws_cntrl_frame {
  unsigned int type;
  size_t payload_len;
  uint8_t payload[125];
};

c_struct websocket {
  struct Curl_easy * data;
  struct ws_decoder dec;
  struct ws_encoder enc;
  struct bufq recvbuf;
  struct bufq sendbuf;
  struct curl_ws_frame recvframe;
  struct ws_cntrl_frame pending;
  uint8_t ping[125];
  size_t sendbuf_payload;
  curl_off_t sendbuf_out;
  curl_off_t data_end;
  curl_bit using_reader : 1;
  curl_bit send_unreported : 1;
};

c_fn static const char * ws_frame_name_of_op(uint8_t firstbyte) {
  switch (firstbyte & 15) {
  case 0:
    return "CONT";
  case 1:
    return "TEXT";
  case 2:
    return "BIN";
  case 8:
    return "CLOSE";
  case 9:
    return "PING";
  case 10:
    return "PONG";
  default:
    return "???";
  }
}

c_fn static int ws_frame_firstbyte2flags(struct Curl_easy * data, uint8_t firstbyte, int cont_flags) {
  switch (firstbyte) {
  case 0:
    if (!(cont_flags & (1 << 2))) {
      Curl_failf(data, "[WS] no ongoing fragmented message to resume");
      return 0;
    }
  return cont_flags | (1 << 2);
  case (0 | 128):
    if (!(cont_flags & (1 << 2))) {
      Curl_failf(data, "[WS] no ongoing fragmented message to resume");
      return 0;
    }
  return cont_flags & ~(1 << 2);
  case 1:
    if (cont_flags & (1 << 2)) {
      Curl_failf(data, "[WS] fragmented message interrupted by new TEXT msg");
      return 0;
    }
  return (1 << 0) | (1 << 2);
  case (1 | 128):
    if (cont_flags & (1 << 2)) {
      Curl_failf(data, "[WS] fragmented message interrupted by new TEXT msg");
      return 0;
    }
  return (1 << 0);
  case 2:
    if (cont_flags & (1 << 2)) {
      Curl_failf(data, "[WS] fragmented message interrupted by new BINARY msg");
      return 0;
    }
  return (1 << 1) | (1 << 2);
  case (2 | 128):
    if (cont_flags & (1 << 2)) {
      Curl_failf(data, "[WS] fragmented message interrupted by new BINARY msg");
      return 0;
    }
  return (1 << 1);
  case 8:
    Curl_failf(data, "[WS] invalid fragmented CLOSE frame");
  return 0;
  case (8 | 128):
    return (1 << 3);
  case 9:
    Curl_failf(data, "[WS] invalid fragmented PING frame");
  return 0;
  case (9 | 128):
    return (1 << 4);
  case 10:
    Curl_failf(data, "[WS] invalid fragmented PONG frame");
  return 0;
  case (10 | 128):
    return (1 << 6);
  default:
    if (firstbyte & (64 | 32 | 16))
      Curl_failf(data, "[WS] invalid reserved bits: %02x", firstbyte);
    else
      Curl_failf(data, "[WS] invalid opcode: %02x", firstbyte);
  return 0;
  }
}

c_fn static CURLcode ws_frame_flags2firstbyte(struct Curl_easy * data, unsigned int flags, _Bool contfragment, uint8_t * pfirstbyte) {
  *pfirstbyte = 0;
  switch (flags & ~(1 << 5)) {
  case 0:
    if (contfragment) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "no flags given; interpreting as continuation fragment for compatibility");
      } while (0);
      *pfirstbyte = (0 | 128);
      return CURLE_OK;
    }
  Curl_failf(data, "[WS] no flags given");
  return CURLE_BAD_FUNCTION_ARGUMENT;
  case (1 << 2):
    if (contfragment) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "[WS] setting CURLWS_CONT flag without message type is supported for compatibility but highly discouraged");
      } while (0);
      *pfirstbyte = 0;
      return CURLE_OK;
    }
  Curl_failf(data, "[WS] No ongoing fragmented message to continue");
  return CURLE_BAD_FUNCTION_ARGUMENT;
  case (1 << 0):
    *pfirstbyte = contfragment ? (0 | 128) : (1 | 128);
  return CURLE_OK;
  case ((1 << 0) | (1 << 2)):
    *pfirstbyte = contfragment ? 0 : 1;
  return CURLE_OK;
  case (1 << 1):
    *pfirstbyte = contfragment ? (0 | 128) : (2 | 128);
  return CURLE_OK;
  case ((1 << 1) | (1 << 2)):
    *pfirstbyte = contfragment ? 0 : 2;
  return CURLE_OK;
  case (1 << 3):
    *pfirstbyte = 8 | 128;
  return CURLE_OK;
  case ((1 << 3) | (1 << 2)):
    Curl_failf(data, "[WS] CLOSE frame must not be fragmented");
  return CURLE_BAD_FUNCTION_ARGUMENT;
  case (1 << 4):
    *pfirstbyte = 9 | 128;
  return CURLE_OK;
  case ((1 << 4) | (1 << 2)):
    Curl_failf(data, "[WS] PING frame must not be fragmented");
  return CURLE_BAD_FUNCTION_ARGUMENT;
  case (1 << 6):
    *pfirstbyte = 10 | 128;
  return CURLE_OK;
  case ((1 << 6) | (1 << 2)):
    Curl_failf(data, "[WS] PONG frame must not be fragmented");
  return CURLE_BAD_FUNCTION_ARGUMENT;
  default:
    Curl_failf(data, "[WS] unknown flags: %x", flags);
  return CURLE_BAD_FUNCTION_ARGUMENT;
  }
}

c_fn static void ws_dec_info(struct ws_decoder * dec, struct Curl_easy * data, const char * msg) {
  do {
  } while (0);
  switch (dec->head_len) {
  case 0:
    break;
  case 1:
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "decoded %s [%s%s]", msg, ws_frame_name_of_op(dec->head[0]), (dec->head[0] & 128) ? "" : " NON-FINAL");
    } while (0);
  break;
  default:
    if (dec->head_len < dec->head_total) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "decoded %s [%s%s](%d/%d)", msg, ws_frame_name_of_op(dec->head[0]), (dec->head[0] & 128) ? "" : " NON-FINAL", dec->head_len, dec->head_total);
      } while (0);
    } else {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "decoded %s [%s%s payload=%ld/%ld]", msg, ws_frame_name_of_op(dec->head[0]), (dec->head[0] & 128) ? "" : " NON-FINAL", dec->payload_offset, dec->payload_len);
      } while (0);
    }
  break;
  }
}

c_proto static CURLcode ws_send_raw_blocking(struct Curl_easy * data, struct websocket * ws, const char * buffer, size_t buflen);

c_typedef_fn CURLcode ws_write_payload(const uint8_t *, size_t, int, int, curl_off_t, curl_off_t, void *, size_t *);

c_fn static void ws_dec_next_frame(struct ws_decoder * dec) {
  dec->frame_age = 0;
  dec->frame_flags = 0;
  dec->payload_offset = 0;
  dec->payload_len = 0;
  dec->head_len = dec->head_total = 0;
  dec->state = WS_DEC_INIT;
}

c_fn static void ws_dec_reset(struct ws_decoder * dec) {
  dec->frame_age = 0;
  dec->frame_flags = 0;
  dec->payload_offset = 0;
  dec->payload_len = 0;
  dec->head_len = dec->head_total = 0;
  dec->state = WS_DEC_INIT;
  dec->cont_flags = 0;
  dec->seen_close = 0;
}

c_fn static void ws_dec_init(struct ws_decoder * dec) {
  ws_dec_reset(dec);
}

c_fn static CURLcode ws_dec_read_head(struct ws_decoder * dec, struct Curl_easy * data, struct bufq * inraw) {
  const uint8_t * inbuf;
  size_t inlen;
  while (Curl_bufq_peek(inraw, &inbuf, &inlen)) {
    if (dec->head_len == 0) {
      dec->head[0] = *inbuf;
      Curl_bufq_skip(inraw, 1);
      dec->frame_flags = ws_frame_firstbyte2flags(data, dec->head[0], dec->cont_flags);
      if (!dec->frame_flags) {
        ws_dec_reset(dec);
        return CURLE_RECV_ERROR;
      }
      if (dec->frame_flags & ((1 << 0) | (1 << 1))) {
        dec->cont_flags = dec->frame_flags;
      }
      dec->head_len = 1;
      continue;
    } else
      if (dec->head_len == 1) {
        dec->head[1] = *inbuf;
        Curl_bufq_skip(inraw, 1);
        dec->head_len = 2;
        if (dec->head[1] & 128) {
          Curl_failf(data, "[WS] masked input frame");
          ws_dec_reset(dec);
          return CURLE_RECV_ERROR;
        }
        if (dec->frame_flags & (1 << 4) && dec->head[1] > 125) {
          Curl_failf(data, "[WS] received PING frame is too big");
          ws_dec_reset(dec);
          return CURLE_RECV_ERROR;
        }
        if (dec->frame_flags & (1 << 6) && dec->head[1] > 125) {
          Curl_failf(data, "[WS] received PONG frame is too big");
          ws_dec_reset(dec);
          return CURLE_RECV_ERROR;
        }
        if ((dec->frame_flags & (1 << 3)) && (dec->head[1] > 125)) {
          Curl_failf(data, "[WS] received CLOSE frame is too big");
          ws_dec_reset(dec);
          return CURLE_RECV_ERROR;
        }
        if (dec->head[1] == 126) {
          dec->head_total = 4;
          continue;
        } else
          if (dec->head[1] == 127) {
            dec->head_total = 10;
            continue;
          } else {
            dec->head_total = 2;
          }
      }
    if (dec->head_len < dec->head_total) {
      dec->head[dec->head_len] = *inbuf;
      Curl_bufq_skip(inraw, 1);
      ++dec->head_len;
      if (dec->head_len < dec->head_total) {
        continue;
      }
    }
    do {
    } while (0);
    switch (dec->head_total) {
    case 2:
      dec->payload_len = dec->head[1];
    break;
    case 4:
      dec->payload_len = (dec->head[2] << 8) | dec->head[3];
    break;
    case 10:
      if (dec->head[2] > 127) {
        Curl_failf(data, "[WS] frame length longer than 63 bits not supported");
        return CURLE_RECV_ERROR;
      }
    dec->payload_len = (curl_off_t)dec->head[2] << 56 | (curl_off_t)dec->head[3] << 48 | (curl_off_t)dec->head[4] << 40 | (curl_off_t)dec->head[5] << 32 | (curl_off_t)dec->head[6] << 24 | (curl_off_t)dec->head[7] << 16 | (curl_off_t)dec->head[8] << 8 | dec->head[9];
    break;
    default:
      do {
      } while (0);
    Curl_failf(data, "[WS] unexpected frame header length");
    return CURLE_RECV_ERROR;
    }
    dec->frame_age = 0;
    dec->payload_offset = 0;
    ws_dec_info(dec, data, "head");
    return CURLE_OK;
  }
  return CURLE_AGAIN;
}

c_fn static CURLcode ws_dec_pass_payload(struct ws_decoder * dec, struct Curl_easy * data, struct bufq * inraw, ws_write_payload * write_cb, void * write_ctx) {
  const uint8_t * inbuf;
  size_t inlen;
  size_t nwritten;
  CURLcode result;
  size_t remain = curlx_sotouz_range(dec->payload_len - dec->payload_offset, 0, (18446744073709551615UL));
  while (remain && Curl_bufq_peek(inraw, &inbuf, &inlen) && !((_Bool)(data)->req.writer.paused)) {
    if (inlen > remain)
      inlen = remain;
    result = write_cb(inbuf, inlen, dec->frame_age, dec->frame_flags, dec->payload_offset, dec->payload_len, write_ctx, &nwritten);
    if (result)
      return result;
    Curl_bufq_skip(inraw, nwritten);
    dec->payload_offset += nwritten;
    remain = curlx_sotouz_range(dec->payload_len - dec->payload_offset, 0, (18446744073709551615UL));
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "passed %zu bytes payload, %zu remain", nwritten, remain);
    } while (0);
  }
  return remain ? CURLE_AGAIN : CURLE_OK;
}

c_fn static CURLcode ws_dec_pass(struct ws_decoder * dec, struct Curl_easy * data, struct bufq * inraw, ws_write_payload * write_cb, void * write_ctx) {
  CURLcode result;
  if (Curl_bufq_is_empty(inraw))
    return CURLE_AGAIN;
  switch (dec->state) {
  case WS_DEC_INIT:
    ws_dec_next_frame(dec);
  dec->state = WS_DEC_HEAD;
  __c_fallthrough;
  case WS_DEC_HEAD:
    result = ws_dec_read_head(dec, data, inraw);
  if (result) {
    if (result != CURLE_AGAIN) {
      Curl_failf(data, "[WS] decode frame error %d", (int)result);
      break;
    }
    do {
    } while (0);
    break;
  }
  dec->state = WS_DEC_PAYLOAD;
  if (dec->payload_len == 0) {
    size_t nwritten;
    const uint8_t tmp = '\x00';
    result = write_cb(&tmp, 0, dec->frame_age, dec->frame_flags, 0, 0, write_ctx, &nwritten);
    if (result)
      return result;
    dec->state = WS_DEC_INIT;
    break;
  }
  __c_fallthrough;
  case WS_DEC_PAYLOAD:
    result = ws_dec_pass_payload(dec, data, inraw, write_cb, write_ctx);
  ws_dec_info(dec, data, "passing");
  if (result)
    return result;
  dec->state = WS_DEC_INIT;
  break;
  default:
    result = CURLE_FAILED_INIT;
  }
  if (!result && (dec->state == WS_DEC_INIT) && (dec->frame_flags & (1 << 3)))
    dec->seen_close = 1;
  return result;
}

c_fn static void update_meta(struct websocket * ws, int frame_age, int frame_flags, curl_off_t payload_offset, curl_off_t payload_len, size_t cur_len) {
  curl_off_t bytesleft = (payload_len - payload_offset - cur_len);
  ws->recvframe.age = frame_age;
  ws->recvframe.flags = frame_flags;
  ws->recvframe.offset = payload_offset;
  ws->recvframe.len = cur_len;
  ws->recvframe.bytesleft = bytesleft;
}

c_struct ws_cw_ctx {
  struct Curl_cwriter super;
  struct bufq buf;
  CURLcode result;
  struct curl_ws_frame recvframe;
};

c_fn static CURLcode ws_cw_init(struct Curl_easy * data, struct Curl_cwriter * writer) {
  struct ws_cw_ctx * ctx = writer->ctx;
  (void)data;
  ctx->result = CURLE_OK;
  Curl_bufq_init2(&ctx->buf, 65535, 1, (1 << 0));
  return CURLE_OK;
}

c_fn static void ws_cw_close(struct Curl_easy * data, struct Curl_cwriter * writer) {
  struct ws_cw_ctx * ctx = writer->ctx;
  (void)data;
  Curl_bufq_free(&ctx->buf);
}

c_struct ws_cw_dec_ctx {
  struct Curl_easy * data;
  struct websocket * ws;
  struct ws_cw_ctx * cw_ctx;
  struct Curl_cwriter * next_writer;
  int cw_type;
};

c_proto static CURLcode ws_flush(struct Curl_easy * data, struct websocket * ws, _Bool blocking);

c_proto static CURLcode ws_enc_add_pending(struct Curl_easy * data, struct websocket * ws);

c_fn static CURLcode ws_enc_add_cntrl(struct Curl_easy * data, struct websocket * ws, const uint8_t * payload, size_t plen, unsigned int frame_type) {
  (void)data;
  do {
  } while (0);
  if (plen > 125)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  ws->pending.type = frame_type;
  ws->pending.payload_len = plen;
  memcpy(ws->pending.payload, payload, plen);
  return CURLE_OK;
}

c_fn static curl_off_t ws_payload_remain(curl_off_t payload_total, curl_off_t payload_offset, size_t payload_buffered) {
  curl_off_t buffered;
  curl_off_t remain = payload_total - payload_offset;
  if ((payload_total < 0) || (payload_offset < 0) || (remain < 0))
    return -1;
  buffered = curlx_uztoso(payload_buffered);
  if (remain < buffered)
    return -1;
  return remain - buffered;
}

c_fn static CURLcode ws_auto_pong(struct Curl_easy * data, struct websocket * ws, const uint8_t * buf, size_t buflen, curl_off_t payload_offset, curl_off_t payload_len, curl_off_t remain) {
  if ((payload_len > 125) || (buflen > (size_t)(payload_len - payload_offset)))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (buflen)
    memcpy(ws->ping + (size_t)payload_offset, buf, buflen);
  if (remain)
    return CURLE_OK;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
      Curl_trc_ws(data, "auto PONG to [PING payload=%ld]", payload_len);
  } while (0);
  return ws_enc_add_cntrl(data, ws, ws->ping, (size_t)payload_len, (1 << 6));
}

c_fn static CURLcode ws_cw_dec_next(const uint8_t * buf, size_t buflen, int frame_age, int frame_flags, curl_off_t payload_offset, curl_off_t payload_len, void * user_data, size_t * pnwritten) {
  struct ws_cw_dec_ctx * ctx = user_data;
  struct Curl_easy * data = ctx->data;
  struct websocket * ws = ctx->ws;
  _Bool auto_pong = !data->set.ws_raw_mode && !data->set.ws_no_auto_pong;
  curl_off_t remain;
  CURLcode result;
  size_t passlen;
  (void)frame_age;
  *pnwritten = 0;
  remain = ws_payload_remain(payload_len, payload_offset, buflen);
  if (remain < 0) {
    do {
    } while (0);
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  passlen = buflen;
  if (auto_pong && (frame_flags & (1 << 4))) {
    result = ws_auto_pong(data, ws, buf, buflen, payload_offset, payload_len, remain);
    if (result)
      return result;
  } else
    if (buflen || !remain) {
      passlen = ((buflen) < ((size_t)16384) ? (buflen) : ((size_t)16384));
      update_meta(ws, frame_age, frame_flags, payload_offset, payload_len, passlen);
      ctx->cw_ctx->recvframe = ws->recvframe;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
          Curl_trc_write(data, "[WS] pass %zu decoded bytes", passlen);
      } while (0);
      result = ((ctx->next_writer) ? (ctx->next_writer)->cwt->do_write((data), (ctx->next_writer), ((ctx->cw_type | (1 << 8))), ((const char *)buf), (passlen)) : CURLE_WRITE_ERROR);
      if (result)
        return result;
    }
  *pnwritten = passlen;
  return CURLE_OK;
}

c_fn static CURLcode ws_cw_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t nbytes) {
  struct ws_cw_ctx * ctx = writer->ctx;
  struct websocket * ws;
  CURLcode result = CURLE_OK;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
      Curl_trc_write(data, "[WS] write(len=%zu, type=%d)", nbytes, type);
  } while (0);
  if (!(type & (1 << 0)) || data->set.ws_raw_mode)
    return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (nbytes)) : CURLE_WRITE_ERROR);
  if (ctx->result) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
        Curl_trc_write(data, "[WS] failing write due to earlier error");
    } while (0);
    return ctx->result;
  }
  ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
  if (!ws) {
    Curl_failf(data, "[WS] not a websocket transfer");
    return CURLE_FAILED_INIT;
  }
  if (nbytes) {
    size_t nwritten;
    result = Curl_bufq_write(&ctx->buf, (const uint8_t *)buf, nbytes, &nwritten);
    if (result) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "[WS] error adding data to buffer %d", (int)result);
      } while (0);
      return result;
    }
  }
  result = ((writer->next) ? (writer->next)->cwt->do_flush((data), (writer->next), (0)) : CURLE_WRITE_ERROR);
  if (result)
    goto out;
  while (!Curl_bufq_is_empty(&ctx->buf) && !((_Bool)(data)->req.writer.paused)) {
    struct ws_cw_dec_ctx pass_ctx;
    pass_ctx.data = data;
    pass_ctx.ws = ws;
    pass_ctx.cw_ctx = ctx;
    pass_ctx.next_writer = writer->next;
    pass_ctx.cw_type = type;
    result = ws_dec_pass(&ws->dec, data, &ctx->buf, ws_cw_dec_next, &pass_ctx);
    if (result == CURLE_AGAIN) {
      result = CURLE_OK;
      goto out;
    } else
      if (result) {
        Curl_failf(data, "[WS] decode payload error %d", (int)result);
        Curl_bufq_reset(&ctx->buf);
        goto out;
      }
  }
  out:
  if (!result && !ws->using_reader) {
    result = ws_flush(data, ws, Curl_api_is_in_callback(data));
    if (result == CURLE_AGAIN)
      result = CURLE_OK;
  }
  if (!result && (type & (1 << 7)) && (!Curl_bufq_is_empty(&ctx->buf) || (ws->dec.state != WS_DEC_INIT))) {
    Curl_failf(data, "[WS] decode ended with incomplete frame");
    result = CURLE_RECV_ERROR;
  }
  if (!result && ws->dec.seen_close && !ws->pending.type && Curl_bufq_is_empty(&ctx->buf) && Curl_bufq_is_empty(&ws->sendbuf)) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "seen CLOSE from server, stop receiving");
    } while (0);
    ((data)->req.io_flags &= (uint8_t)~(1 << 0));
  }
  return result;
}

c_fn static CURLcode ws_cw_flush(struct Curl_easy * data, struct Curl_cwriter * writer, _Bool eos) {
  CURLcode result = CURLE_OK;
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
      Curl_trc_write(data, "[ws] flush");
  } while (0);
  if (!data->set.ws_raw_mode) {
    struct ws_cw_ctx * ctx = writer->ctx;
    struct websocket * ws;
    if (ctx->result) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
          Curl_trc_write(data, "[WS] failing flush due to earlier error");
      } while (0);
      return ctx->result;
    }
    result = ((writer->next) ? (writer->next)->cwt->do_flush((data), (writer->next), (0)) : CURLE_WRITE_ERROR);
    if (result)
      goto out;
    ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
    if (!ws) {
      Curl_failf(data, "[WS] not a websocket transfer");
      return CURLE_FAILED_INIT;
    }
    while (!Curl_bufq_is_empty(&ctx->buf) && !((_Bool)(data)->req.writer.paused)) {
      struct ws_cw_dec_ctx pass_ctx;
      pass_ctx.data = data;
      pass_ctx.ws = ws;
      pass_ctx.cw_ctx = ctx;
      pass_ctx.next_writer = writer->next;
      pass_ctx.cw_type = (1 << 0);
      result = ws_dec_pass(&ws->dec, data, &ctx->buf, ws_cw_dec_next, &pass_ctx);
      if (result == CURLE_AGAIN) {
        result = CURLE_OK;
        goto out;
      } else
        if (result) {
          Curl_failf(data, "[WS] decode payload error %d", (int)result);
          ctx->result = result;
          Curl_bufq_reset(&ctx->buf);
          goto out;
        }
    }
  }
  out:
  if (!result)
    result = ((writer->next) ? (writer->next)->cwt->do_flush((data), (writer->next), (eos)) : CURLE_WRITE_ERROR);
  return result;
}

c_global static const struct Curl_cwtype ws_cw_decode = { "ws-decode", ((void *)0), 0, ws_cw_init, ws_cw_write, ws_cw_flush, ws_cw_close, (sizeof(struct ws_cw_ctx)) };

c_fn static void ws_enc_info(struct ws_encoder * enc, struct Curl_easy * data, const char * msg) {
  do {
  } while (0);
  do {
  } while (0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
      Curl_trc_ws(data, "WS-ENC: %s [%s%s payload=%ld/%ld]", msg, ws_frame_name_of_op(enc->firstbyte), (enc->firstbyte & 128) ? "" : " NON-FIN", enc->payload_len - enc->payload_remain, enc->payload_len);
  } while (0);
}

c_fn static void ws_enc_reset(struct ws_encoder * enc) {
  enc->payload_remain = 0;
  enc->xori = 0;
  enc->contfragment = 0;
}

c_fn static void ws_enc_init(struct ws_encoder * enc) {
  ws_enc_reset(enc);
  enc->maskpool_left = 0;
}

c_fn static CURLcode ws_enc_add_frame(struct Curl_easy * data, struct ws_encoder * enc, unsigned int flags, curl_off_t payload_len, struct bufq * out) {
  uint8_t firstb = 0;
  uint8_t head[14];
  CURLcode result;
  size_t hlen;
  size_t nwritten;
  if (payload_len < 0) {
    Curl_failf(data, "[WS] starting new frame with negative payload length %ld", payload_len);
    return CURLE_SEND_ERROR;
  }
  if (enc->payload_remain > 0) {
    Curl_failf(data, "[WS] starting new frame with %ld bytes from last one remaining to be sent", enc->payload_remain);
    return CURLE_SEND_ERROR;
  }
  result = ws_frame_flags2firstbyte(data, flags, (_Bool)enc->contfragment, &firstb);
  if (result)
    return result;
  if (flags & ((1 << 0) | (1 << 1))) {
    enc->contfragment = (curl_bit)((flags & (1 << 2)) ? 1 : 0);
  }
  if (flags & (1 << 4) && payload_len > 125) {
    Curl_failf(data, "[WS] given PING frame is too big");
    return CURLE_TOO_LARGE;
  }
  if (flags & (1 << 6) && payload_len > 125) {
    Curl_failf(data, "[WS] given PONG frame is too big");
    return CURLE_TOO_LARGE;
  }
  if (flags & (1 << 3) && payload_len > 125) {
    Curl_failf(data, "[WS] given CLOSE frame is too big");
    return CURLE_TOO_LARGE;
  }
  head[0] = enc->firstbyte = firstb;
  if (payload_len > 65535) {
    head[1] = 127 | 128;
    head[2] = (uint8_t)((payload_len >> 56) & 255);
    head[3] = (uint8_t)((payload_len >> 48) & 255);
    head[4] = (uint8_t)((payload_len >> 40) & 255);
    head[5] = (uint8_t)((payload_len >> 32) & 255);
    head[6] = (uint8_t)((payload_len >> 24) & 255);
    head[7] = (uint8_t)((payload_len >> 16) & 255);
    head[8] = (uint8_t)((payload_len >> 8) & 255);
    head[9] = (uint8_t)(payload_len & 255);
    hlen = 10;
  } else
    if (payload_len >= 126) {
      head[1] = 126 | 128;
      head[2] = (uint8_t)((payload_len >> 8) & 255);
      head[3] = (uint8_t)(payload_len & 255);
      hlen = 4;
    } else {
      head[1] = (uint8_t)payload_len | 128;
      hlen = 2;
    }
  enc->payload_remain = enc->payload_len = payload_len;
  ws_enc_info(enc, data, "sending");
  if (enc->maskpool_left < (sizeof((enc->mask)))) {
    result = Curl_rand_bytes(data, enc->maskpool, (sizeof((enc->maskpool))));
    if (result)
      return result;
    enc->maskpool_left = (sizeof((enc->maskpool)));
  }
  memcpy(enc->mask, &enc->maskpool[(sizeof((enc->maskpool))) - enc->maskpool_left], (sizeof((enc->mask))));
  enc->maskpool_left -= (unsigned int)(sizeof((enc->mask)));
  memcpy(&head[hlen], &enc->mask, 4);
  hlen += 4;
  enc->xori = 0;
  result = Curl_bufq_write(out, head, hlen, &nwritten);
  if (result)
    return result;
  if (nwritten != hlen) {
    do {
    } while (0);
    return CURLE_SEND_ERROR;
  }
  return CURLE_OK;
}

c_fn static CURLcode ws_enc_write_head(struct Curl_easy * data, struct websocket * ws, struct ws_encoder * enc, unsigned int flags, curl_off_t payload_len, struct bufq * out) {
  CURLcode result;
  if (ws->pending.type) {
    result = ws_enc_add_pending(data, ws);
    if ((result == CURLE_AGAIN) && !enc->payload_remain) {
      result = ws_flush(data, ws, Curl_api_is_in_callback(data));
      if (!result)
        result = ws_enc_add_pending(data, ws);
    }
    if (result)
      return result;
  }
  result = ws_enc_add_frame(data, enc, flags, payload_len, out);
  if (!result)
    ws->data_end = ws->sendbuf_out + (curl_off_t)Curl_bufq_len(out);
  return result;
}

c_proto static CURLcode ws_enc_mask_write(const uint8_t * mask, unsigned int * pxori, const uint8_t * buf, size_t len, struct bufq * out, size_t * pnwritten);

c_fn static CURLcode ws_enc_mask_write(const uint8_t * mask, unsigned int * pxori, const uint8_t * buf, size_t len, struct bufq * out, size_t * pnwritten) {
  CURLcode result;
  size_t i;
  size_t done = 0;
  *pnwritten = 0;
  while (done < len) {
    uint8_t tmp[1024];
    uint8_t mask8[8];
    uint64_t m;
    size_t n = ((len - done) < ((sizeof((tmp)))) ? (len - done) : ((sizeof((tmp)))));
    size_t nwritten;
    for (i = 0; i < 8; i++)
      mask8[i] = mask[(*pxori + i) & 3];
    memcpy(&m, mask8, 8);
    for (i = 0; i + 8 <= n; i += 8) {
      uint64_t v;
      memcpy(&v, &buf[done + i], 8);
      v ^= m;
      memcpy(&tmp[i], &v, 8);
    }
    for (; i < n; i++)
      tmp[i] = buf[done + i] ^ mask8[i & 7];
    result = Curl_bufq_write(out, tmp, n, &nwritten);
    if (result) {
      if ((result != CURLE_AGAIN) || !done)
        return result;
      break;
    }
    done += nwritten;
    *pxori = (*pxori + (unsigned int)nwritten) & 3;
    if (nwritten < n)
      break;
  }
  *pnwritten = done;
  return CURLE_OK;
}

c_fn static CURLcode ws_enc_write_payload(struct ws_encoder * enc, struct Curl_easy * data, const uint8_t * buf, size_t buflen, struct bufq * out, size_t * pnwritten) {
  CURLcode result;
  size_t len;
  size_t remain;
  *pnwritten = 0;
  if (Curl_bufq_is_full(out))
    return CURLE_AGAIN;
  len = buflen;
  remain = curlx_sotouz_range(enc->payload_remain, 0, (18446744073709551615UL));
  if (remain < len)
    len = remain;
  result = ws_enc_mask_write(enc->mask, &enc->xori, buf, len, out, pnwritten);
  if (result)
    return result;
  enc->payload_remain -= (curl_off_t)*pnwritten;
  ws_enc_info(enc, data, "buffered");
  return CURLE_OK;
}

c_fn static CURLcode ws_enc_add_pending(struct Curl_easy * data, struct websocket * ws) {
  CURLcode result;
  size_t n;
  if (!ws->pending.type)
    return CURLE_OK;
  if (ws->enc.payload_remain)
    return CURLE_AGAIN;
  if (Curl_bufq_is_full(&ws->sendbuf))
    return CURLE_AGAIN;
  result = ws_enc_add_frame(data, &ws->enc, ws->pending.type, (curl_off_t)ws->pending.payload_len, &ws->sendbuf);
  if (result) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "ws_enc_cntrl(), error adding head: %d", (int)result);
    } while (0);
    goto out;
  }
  result = ws_enc_mask_write(ws->enc.mask, &ws->enc.xori, ws->pending.payload, ws->pending.payload_len, &ws->sendbuf, &n);
  if (result) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "ws_enc_cntrl(), error adding payload: %d", (int)result);
    } while (0);
    goto out;
  }
  ws->enc.payload_remain -= (curl_off_t)n;
  if (n != ws->pending.payload_len) {
    do {
    } while (0);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "ws_enc_cntrl(), error added only %zu/%zu payload,", n, ws->pending.payload_len);
    } while (0);
    result = CURLE_SEND_ERROR;
    goto out;
  }
  do {
  } while (0);
  memset(&ws->pending, 0, (sizeof((ws->pending))));
  out:
  return result;
}

c_fn static size_t ws_payload_unsent(struct websocket * ws) {
  curl_off_t left = ws->data_end - ws->sendbuf_out;
  if (left <= 0)
    return 0;
  if (left > (curl_off_t)ws->sendbuf_payload)
    return ws->sendbuf_payload;
  return (size_t)left;
}

c_fn static CURLcode ws_enc_send(struct Curl_easy * data, struct websocket * ws, const uint8_t * buffer, size_t buflen, curl_off_t fragsize, unsigned int flags, size_t * pnsent) {
  size_t n;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  *pnsent = 0;
  if (ws->enc.payload_remain || ws->sendbuf_payload || (ws->data_end > ws->sendbuf_out) || ws->send_unreported) {
    if (buflen < ws->sendbuf_payload) {
      Curl_failf(data, "[WS] curl_ws_send() called with smaller 'buflen' than bytes already buffered in previous call, %zu vs %zu", buflen, ws->sendbuf_payload);
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
    if ((curl_off_t)buflen > (ws->enc.payload_remain + (curl_off_t)ws->sendbuf_payload)) {
      Curl_failf(data, "[WS] unaligned frame size (sending %zu instead of %ld)", buflen, (curl_off_t)(ws->enc.payload_remain + ws->sendbuf_payload));
      return CURLE_BAD_FUNCTION_ARGUMENT;
    }
  } else {
    result = ws_flush(data, ws, Curl_api_is_in_callback(data));
    if (result)
      return result;
    result = ws_enc_write_head(data, ws, &ws->enc, flags, (flags & (1 << 5)) ? fragsize : (curl_off_t)buflen, &ws->sendbuf);
    if (result) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "curl_ws_send(), error writing frame head %d", (int)result);
      } while (0);
      return result;
    }
    ws->send_unreported = 1;
  }
  while (!Curl_bufq_is_empty(&ws->sendbuf) || ws->sendbuf_payload || (buflen > ws->sendbuf_payload)) {
    if (buflen > ws->sendbuf_payload) {
      size_t prev_len = Curl_bufq_len(&ws->sendbuf);
      size_t len;
      result = ws_enc_write_payload(&ws->enc, data, buffer + ws->sendbuf_payload, buflen - ws->sendbuf_payload, &ws->sendbuf, &n);
      if (result && (result != CURLE_AGAIN))
        return result;
      len = Curl_bufq_len(&ws->sendbuf);
      ws->sendbuf_payload += len - prev_len;
      ws->data_end = ws->sendbuf_out + (curl_off_t)len;
      if (!ws->sendbuf_payload) {
        return CURLE_AGAIN;
      }
    }
    result = ws_flush(data, ws, Curl_api_is_in_callback(data));
    if (!result && ws->sendbuf_payload > 0) {
      *pnsent += ws->sendbuf_payload;
      buffer += ws->sendbuf_payload;
      buflen -= ws->sendbuf_payload;
      ws->sendbuf_payload = 0;
    } else
      if (result == CURLE_AGAIN) {
        size_t unsent = ws_payload_unsent(ws);
        if (ws->sendbuf_payload > unsent) {
          size_t flushed = ws->sendbuf_payload - unsent;
          *pnsent += flushed;
          ws->sendbuf_payload -= flushed;
          ws->send_unreported = 0;
          return CURLE_OK;
        } else {
          do {
            if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
              Curl_trc_ws(data, "EAGAIN flushing sendbuf, payload_encoded: %zu/%zu", ws->sendbuf_payload, buflen);
          } while (0);
          do {
          } while (0);
          return CURLE_AGAIN;
        }
      } else {
        if (!result)
          ws->send_unreported = 0;
        return result;
      }
  }
  ws->send_unreported = 0;
  return CURLE_OK;
}

c_struct cr_ws_ctx {
  struct Curl_creader super;
  curl_bit read_eos : 1;
  curl_bit eos : 1;
};

c_fn static CURLcode cr_ws_init(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return CURLE_OK;
}

c_fn static void cr_ws_close(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
}

c_fn static CURLcode cr_ws_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  struct cr_ws_ctx * ctx = reader->ctx;
  CURLcode result = CURLE_OK;
  size_t nread;
  size_t n;
  struct websocket * ws;
  _Bool eos;
  *pnread = 0;
  if (ctx->eos) {
    *peos = 1;
    return CURLE_OK;
  }
  ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
  if (!ws) {
    Curl_failf(data, "[WS] not a websocket transfer");
    return CURLE_FAILED_INIT;
  }
  if (Curl_bufq_is_empty(&ws->sendbuf)) {
    if (ctx->read_eos) {
      ctx->eos = 1;
      *peos = 1;
      return CURLE_OK;
    }
    if (ws->enc.payload_remain) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "current frame, %ld remaining", ws->enc.payload_remain);
      } while (0);
      blen = curlx_sotouz_range(ws->enc.payload_remain, 0, blen);
    }
    result = Curl_creader_read(data, reader->next, buf, blen, &nread, &eos);
    if (result)
      return result;
    ctx->read_eos = eos;
    if (!Curl_bufq_is_empty(&ws->sendbuf)) {
      ctx->read_eos = 0;
      Curl_creader_clear_eos(data, reader->next);
    } else
      if (!nread) {
        if (ctx->read_eos)
          ctx->eos = 1;
        *pnread = nread;
        *peos = (_Bool)ctx->eos;
        goto out;
      }
    if (!ws->enc.payload_remain && Curl_bufq_is_empty(&ws->sendbuf)) {
      result = ws_enc_write_head(data, ws, &ws->enc, (1 << 1), nread, &ws->sendbuf);
      if (result)
        goto out;
    }
    result = ws_enc_write_payload(&ws->enc, data, (uint8_t *)buf, nread, &ws->sendbuf, &n);
    if (result)
      goto out;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "cr_ws_read, added %zu payload, len=%zu", nread, n);
    } while (0);
  }
  do {
  } while (0);
  *peos = 0;
  result = Curl_bufq_cread(&ws->sendbuf, buf, blen, pnread);
  if (!result)
    ws->sendbuf_out += (curl_off_t)*pnread;
  if (!result && ctx->read_eos && Curl_bufq_is_empty(&ws->sendbuf)) {
    ctx->eos = 1;
    *peos = 1;
  }
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_ws_read(len=%zu) -> %d, nread=%zu, eos=%d", blen, (int)result, *pnread, *peos);
  } while (0);
  return result;
}

c_fn static curl_off_t cr_ws_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return -1;
}

c_global static const struct Curl_crtype ws_cr_encode = {
  "ws-encode", cr_ws_init, cr_ws_read, cr_ws_close, Curl_creader_def_needs_rewind, cr_ws_total_length, Curl_creader_def_resume_from, Curl_creader_def_cntrl,
  Curl_creader_def_is_paused, Curl_creader_def_done, (sizeof(struct cr_ws_ctx))
};

c_struct wsfield {
  const char * name;
  const char * val;
};

c_fn CURLcode Curl_ws_request(struct Curl_easy * data, struct dynbuf * req) {
  unsigned int i;
  CURLcode result = CURLE_OK;
  uint8_t rand[16];
  char * randstr;
  size_t randlen;
  char keyval[40];
  struct SingleRequest * k = &data->req;
  struct wsfield heads[3] = { { "Upgrade", "websocket" }, { "Sec-WebSocket-Version", "13" }, { "Sec-WebSocket-Key", ((void *)0) } };
  heads[2].val = &keyval[0];
  result = Curl_rand_bytes(data, rand, (sizeof((rand))));
  if (result)
    return result;
  result = curlx_base64_encode(rand, (sizeof((rand))), &randstr, &randlen);
  if (result)
    return result;
  do {
  } while (0);
  if (randlen >= (sizeof((keyval)))) {
    Curl_cfree(randstr);
    return CURLE_FAILED_INIT;
  }
  curlx_strcopy(keyval, (sizeof((keyval))), randstr, randlen);
  Curl_cfree(randstr);
  for (i = 0; !result && (i < ((sizeof((heads))) / (sizeof(((heads)[0]))))); i++) {
    if (!Curl_checkheaders(data, heads[i].name, strlen(heads[i].name))) {
      result = curlx_dyn_addf(req, "%s: %s\x0d\x0a", heads[i].name, heads[i].val);
    }
  }
  data->state.http_hd_upgrade = 1;
  k->upgr101 = UPGR101_WS;
  data->conn->bits.upgrade_in_progress = 1;
  return result;
}

c_fn static void ws_conn_dtor(const void * key, size_t klen, void * entry) {
  struct websocket * ws = entry;
  (void)key;
  (void)klen;
  Curl_bufq_free(&ws->recvbuf);
  Curl_bufq_free(&ws->sendbuf);
  Curl_cfree(ws);
}

c_fn CURLcode Curl_ws_accept(struct Curl_easy * data, const char * mem, size_t nread) {
  struct SingleRequest * k = &data->req;
  struct websocket * ws;
  struct Curl_cwriter * ws_dec_writer = ((void *)0);
  struct Curl_creader * ws_enc_reader = ((void *)0);
  CURLcode result;
  do {
  } while (0);
  data->state.still_connecting = 0;
  ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
  if (!ws) {
    size_t chunk_size = 65535;
    ws = Curl_ccalloc(1, (sizeof((*ws))));
    if (!ws)
      return CURLE_OUT_OF_MEMORY;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "WS, using chunk size %zu", chunk_size);
    } while (0);
    Curl_bufq_init2(&ws->recvbuf, chunk_size, 2, (1 << 0));
    Curl_bufq_init2(&ws->sendbuf, chunk_size, 2, (1 << 0));
    ws_dec_init(&ws->dec);
    ws_enc_init(&ws->enc);
    result = Curl_conn_meta_set(data->conn, "meta:proto:ws:conn", ws, ws_conn_dtor);
    if (result)
      return result;
  } else {
    Curl_bufq_reset(&ws->recvbuf);
    ws_dec_reset(&ws->dec);
    ws_enc_reset(&ws->enc);
  }
  do {
    if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
      Curl_infof(data, "[WS] Received 101, switch to WebSocket");
  } while (0);
  result = Curl_cwriter_create(&ws_dec_writer, data, &ws_cw_decode, CURL_CW_CONTENT_DECODE);
  if (result)
    goto out;
  result = Curl_cwriter_add(data, ws_dec_writer);
  if (result)
    goto out;
  ws_dec_writer = ((void *)0);
  k->header = 0;
  if (data->set.connect_only) {
    if (nread) {
      result = Curl_cf_recvbuf_add(data, (const uint8_t *)mem, nread);
      if (result)
        goto out;
    }
    ((data)->req.io_flags &= (uint8_t)~(1 << 0));
  } else {
    if (data->set.method == HTTPREQ_PUT) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "UPLOAD set, add ws-encode reader");
      } while (0);
      result = Curl_creader_set_fread(data, -1);
      if (result)
        goto out;
      if (!data->set.ws_raw_mode) {
        result = Curl_creader_create(&ws_enc_reader, data, &ws_cr_encode, CURL_CR_CONTENT_ENCODE);
        if (result)
          goto out;
        result = Curl_creader_add(data, ws_enc_reader);
        if (result)
          goto out;
        ws_enc_reader = ((void *)0);
        ws->using_reader = 1;
      }
      data->req.eos_read = 0;
      data->req.upload_done = 0;
      ((data)->req.io_flags |= (1 << 1));
    }
    if (nread) {
      result = Curl_client_write(data, (1 << 0), mem, nread);
      if (result)
        goto out;
    }
  }
  k->upgr101 = UPGR101_RECEIVED;
  k->header = 0;
  out:
  if (ws_dec_writer)
    Curl_cwriter_free(data, ws_dec_writer);
  if (ws_enc_reader)
    Curl_creader_free(data, ws_enc_reader);
  if (result)
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "Curl_ws_accept() failed -> %d", (int)result);
    } while (0);
  else
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "websocket established, %s mode", data->set.connect_only ? "connect-only" : "callback");
    } while (0);
  return result;
}

c_struct ws_collect {
  struct Curl_easy * data;
  struct websocket * ws;
  uint8_t * buffer;
  size_t buflen;
  size_t bufidx;
  int frame_age;
  int frame_flags;
  curl_off_t payload_offset;
  curl_off_t payload_len;
  _Bool written;
};

c_fn static CURLcode ws_client_collect(const uint8_t * buf, size_t buflen, int frame_age, int frame_flags, curl_off_t payload_offset, curl_off_t payload_len, void * userp, size_t * pnwritten) {
  struct ws_collect * ctx = userp;
  struct Curl_easy * data = ctx->data;
  _Bool auto_pong = !data->set.ws_raw_mode && !data->set.ws_no_auto_pong;
  curl_off_t remain;
  CURLcode result = CURLE_OK;
  *pnwritten = 0;
  remain = ws_payload_remain(payload_len, payload_offset, buflen);
  if (remain < 0) {
    do {
    } while (0);
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  if (!ctx->bufidx) {
    ctx->frame_age = frame_age;
    ctx->frame_flags = frame_flags;
    ctx->payload_offset = payload_offset;
    ctx->payload_len = payload_len;
  }
  if (auto_pong && (frame_flags & (1 << 4))) {
    result = ws_auto_pong(data, ctx->ws, buf, buflen, payload_offset, payload_len, remain);
    if (result)
      return result;
    *pnwritten = buflen;
  } else {
    size_t write_len;
    ctx->written = 1;
    do {
    } while (0);
    write_len = ((buflen) < (ctx->buflen - ctx->bufidx) ? (buflen) : (ctx->buflen - ctx->bufidx));
    if (!write_len) {
      if (!buflen)
        return CURLE_OK;
      return CURLE_AGAIN;
    }
    memcpy(ctx->buffer + ctx->bufidx, buf, write_len);
    ctx->bufidx += write_len;
    *pnwritten = write_len;
  }
  return result;
}

c_fn static CURLcode nw_in_recv(void * reader_ctx, uint8_t * buf, size_t buflen, size_t * pnread) {
  struct Curl_easy * data = reader_ctx;
  return Curl_easy_recv(data, buf, buflen, pnread);
}

c_fn CURLcode curl_ws_recv(CURL * curl, void * buffer, size_t buflen, size_t * recv, const struct curl_ws_frame * * metap) {
  struct Curl_eapi_guard guard;
  CURLcode result = CURLE_OK;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_ws_recv, &result) && (curl)) {
    struct Curl_easy * data = curl;
    struct connectdata * conn;
    struct websocket * ws;
    struct ws_collect ctx;
    if (!recv || !metap || (buflen && !buffer)) {
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    *recv = 0;
    *metap = ((void *)0);
    conn = data->conn;
    if (!conn) {
      if (!data->set.connect_only) {
        Curl_failf(data, "[WS] CONNECT_ONLY is required");
        result = CURLE_UNSUPPORTED_PROTOCOL;
        goto out;
      }
      Curl_getconnectinfo(data, &conn);
      if (!conn) {
        Curl_failf(data, "[WS] connection not found");
        result = CURLE_BAD_FUNCTION_ARGUMENT;
        goto out;
      }
    }
    ws = Curl_conn_meta_get(conn, "meta:proto:ws:conn");
    if (!ws) {
      Curl_failf(data, "[WS] connection is not setup for websocket");
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    memset(&ctx, 0, (sizeof((ctx))));
    ctx.data = data;
    ctx.ws = ws;
    ctx.buffer = buffer;
    ctx.buflen = buflen;
    while (1) {
      if (Curl_bufq_is_empty(&ws->recvbuf)) {
        size_t n;
        result = Curl_bufq_slurp(&ws->recvbuf, nw_in_recv, data, &n);
        if (result)
          goto out;
        else
          if (n == 0) {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "[WS] connection expectedly closed?");
            } while (0);
            result = CURLE_GOT_NOTHING;
            goto out;
          }
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
            Curl_trc_ws(data, "curl_ws_recv, added %zu bytes from network", Curl_bufq_len(&ws->recvbuf));
        } while (0);
      }
      result = ws_dec_pass(&ws->dec, data, &ws->recvbuf, ws_client_collect, &ctx);
      if (result == CURLE_AGAIN) {
        if (!ctx.written) {
          ws_dec_info(&ws->dec, data, "need more input");
          continue;
        }
        break;
      } else
        if (result) {
          goto out;
        } else
          if (ctx.written) {
            break;
          }
    }
    update_meta(ws, ctx.frame_age, ctx.frame_flags, ctx.payload_offset, ctx.payload_len, ctx.bufidx);
    *metap = &ws->recvframe;
    *recv = ws->recvframe.len;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "curl_ws_recv(len=%zu) -> %zu bytes (frame at %ld, %ld left)", buflen, *recv, ws->recvframe.offset, ws->recvframe.bytesleft);
    } while (0);
    if (!data->set.ws_raw_mode && !ws->using_reader && ws->pending.type) {
      CURLcode r2 = ws_enc_add_pending(data, ws);
      if (!r2)
        (void)ws_flush(data, ws, Curl_api_is_in_callback(data));
    }
    result = CURLE_OK;
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_fn static CURLcode ws_flush(struct Curl_easy * data, struct websocket * ws, _Bool blocking) {
  CURLcode result;
  if (Curl_bufq_len(&ws->sendbuf) < ws->sendbuf.chunk_size) {
    result = ws_enc_add_pending(data, ws);
    if (result && (result != CURLE_AGAIN))
      return result;
  }
  if (!Curl_bufq_is_empty(&ws->sendbuf)) {
    const uint8_t * out;
    size_t outlen;
    size_t n;
    while (Curl_bufq_peek(&ws->sendbuf, &out, &outlen)) {
      if (blocking) {
        result = ws_send_raw_blocking(data, ws, (const char *)out, outlen);
        n = result ? 0 : outlen;
      } else
        if (data->set.connect_only || Curl_api_is_in_callback(data))
          result = Curl_senddata(data, out, outlen, &n);
        else {
          result = Curl_xfer_send(data, out, outlen, 0, &n);
          if (!result && !n && outlen)
            result = CURLE_AGAIN;
        }
      if (result == CURLE_AGAIN) {
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
            Curl_trc_ws(data, "flush EAGAIN, %zu bytes remain in buffer", Curl_bufq_len(&ws->sendbuf));
        } while (0);
        return result;
      } else
        if (result) {
          Curl_failf(data, "[WS] flush, write error %d", (int)result);
          return result;
        } else {
          do {
            if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
              Curl_trc_ws(data, "flushed %zu bytes", n);
          } while (0);
          Curl_bufq_skip(&ws->sendbuf, n);
          ws->sendbuf_out += (curl_off_t)n;
        }
    }
    if (ws->pending.type && !ws->enc.payload_remain)
      return ws_flush(data, ws, blocking);
  }
  return CURLE_OK;
}

c_fn static CURLcode ws_send_raw_blocking(struct Curl_easy * data, struct websocket * ws, const char * buffer, size_t buflen) {
  CURLcode result = CURLE_OK;
  size_t nwritten;
  if (!data)
    return result;
  (void)ws;
  while (buflen) {
    result = Curl_xfer_send(data, buffer, buflen, 0, &nwritten);
    if (result)
      return result;
    do {
    } while (0);
    buffer += nwritten;
    buflen -= nwritten;
    if (buflen) {
      curl_socket_t sock = data->conn->chain.sock;
      timediff_t left_ms;
      int ev;
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "ws_send_raw_blocking() partial, %zu left to send", buflen);
      } while (0);
      left_ms = Curl_timeleft_ms(data);
      if (left_ms < 0) {
        Curl_failf(data, "[WS] Timeout waiting for socket becoming writable");
        return CURLE_SEND_ERROR;
      }
      if (sock == (-1))
        return CURLE_SEND_ERROR;
      ev = Curl_socket_check((-1), sock, left_ms ? left_ms : 500);
      if (ev < 0) {
        Curl_failf(data, "[WS] Error while waiting for socket becoming writable");
        return CURLE_SEND_ERROR;
      }
    }
  }
  return result;
}

c_fn static CURLcode ws_send_raw(struct Curl_easy * data, const void * buffer, size_t buflen, size_t * pnwritten) {
  struct websocket * ws;
  CURLcode result;
  ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
  if (!ws) {
    Curl_failf(data, "[WS] Not a websocket transfer");
    return CURLE_SEND_ERROR;
  }
  if (!buflen)
    return CURLE_OK;
  if (Curl_api_is_in_callback(data)) {
    result = ws_flush(data, ws, 1);
    if (result)
      return result;
    result = ws_send_raw_blocking(data, ws, buffer, buflen);
    if (!result)
      *pnwritten = buflen;
  } else {
    result = ws_flush(data, ws, 0);
    if (result)
      return result;
    result = Curl_senddata(data, buffer, buflen, pnwritten);
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
      Curl_trc_ws(data, "ws_send_raw(len=%zu) -> %d, %zu", buflen, (int)result, *pnwritten);
  } while (0);
  return result;
}

c_fn CURLcode curl_ws_send(CURL * curl, const void * buffer_arg, size_t buflen, size_t * sent, curl_off_t fragsize, unsigned int flags) {
  struct Curl_eapi_guard guard;
  CURLcode result = CURLE_OK;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_ws_send, &result) && (curl)) {
    struct websocket * ws;
    const uint8_t * buffer = buffer_arg;
    struct Curl_easy * data = curl;
    size_t ndummy;
    size_t * pnsent = sent ? sent : &ndummy;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "curl_ws_send(len=%zu, fragsize=%ld, flags=%x), raw=%d", buflen, fragsize, flags, data->set.ws_raw_mode);
    } while (0);
    *pnsent = 0;
    if (!buffer && buflen) {
      Curl_failf(data, "[WS] buffer is NULL when buflen is not");
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
    if (!data->conn && data->set.connect_only) {
      result = Curl_connect_only_attach(data);
      if (result)
        goto out;
    }
    if (!data->conn) {
      Curl_failf(data, "[WS] No associated connection");
      result = CURLE_SEND_ERROR;
      goto out;
    }
    ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
    if (!ws) {
      Curl_failf(data, "[WS] Not a websocket transfer");
      result = CURLE_SEND_ERROR;
      goto out;
    }
    if (data->set.ws_raw_mode) {
      result = ws_flush(data, ws, 0);
      if (result)
        goto out;
      if (!buffer) {
        Curl_failf(data, "[WS] buffer is NULL in raw mode");
        result = CURLE_BAD_FUNCTION_ARGUMENT;
        goto out;
      }
      if (!sent) {
        Curl_failf(data, "[WS] sent is NULL in raw mode");
        result = CURLE_BAD_FUNCTION_ARGUMENT;
        goto out;
      }
      if (fragsize || flags) {
        Curl_failf(data, "[WS] fragsize and flags must be zero in raw mode");
        result = CURLE_BAD_FUNCTION_ARGUMENT;
        goto out;
      }
      result = ws_send_raw(data, buffer, buflen, pnsent);
      goto out;
    }
    result = ws_enc_send(data, ws, buffer, buflen, fragsize, flags, pnsent);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "curl_ws_send(len=%zu, fragsize=%ld, flags=%x, raw=%d) -> %d, %zu", buflen, fragsize, flags, data->set.ws_raw_mode, (int)result, *pnsent);
    } while (0);
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_fn static CURLcode ws_setup_conn(struct Curl_easy * data, struct connectdata * conn) {
  (void)conn;
  data->state.http_neg.accept_09 = 0;
  data->state.http_neg.only_10 = 0;
  data->state.http_neg.wanted = (1 << 0);
  data->state.http_neg.allowed = (1 << 0);
  data->state.still_connecting = !data->set.connect_only || data->set.connect_only_ws;
  return Curl_http_setup_conn(data, conn);
}

c_fn const struct curl_ws_frame * curl_ws_meta(CURL * curl) {
  struct Curl_easy * data = curl;
  if (((data) && ((data)->magic == 3235830701U)) && Curl_api_is_in_callback(data) && data->conn && !data->set.ws_raw_mode) {
    struct Curl_cwriter * writer = data->set.connect_only ? ((void *)0) : Curl_cwriter_get_by_type(data, &ws_cw_decode);
    struct websocket * ws;
    if (writer)
      return &((struct ws_cw_ctx *)writer->ctx)->recvframe;
    ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
    if (ws)
      return &ws->recvframe;
  }
  return ((void *)0);
}

c_fn CURLcode curl_ws_start_frame(CURL * curl, unsigned int flags, curl_off_t frame_len) {
  struct Curl_eapi_guard guard;
  CURLcode result = CURLE_OK;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_ws_start_frame, &result) && (curl)) {
    struct Curl_easy * data = curl;
    struct websocket * ws;
    if (data->set.ws_raw_mode) {
      Curl_failf(data, "cannot curl_ws_start_frame() with CURLWS_RAW_MODE enabled");
      result = CURLE_FAILED_INIT;
      goto out;
    }
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
        Curl_trc_ws(data, "curl_ws_start_frame(flags=%x, frame_len=%ld", flags, frame_len);
    } while (0);
    if (!data->conn) {
      Curl_failf(data, "[WS] No associated connection");
      result = CURLE_SEND_ERROR;
      goto out;
    }
    ws = Curl_conn_meta_get(data->conn, "meta:proto:ws:conn");
    if (!ws) {
      Curl_failf(data, "[WS] Not a websocket transfer");
      result = CURLE_SEND_ERROR;
      goto out;
    }
    if (ws->enc.payload_remain) {
      Curl_failf(data, "[WS] previous frame not finished");
      result = CURLE_SEND_ERROR;
      goto out;
    }
    result = ws_enc_write_head(data, ws, &ws->enc, flags, frame_len, &ws->sendbuf);
    if (result)
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_ws)->log_level >= 1))
          Curl_trc_ws(data, "curl_start_frame(), error adding frame head %d", (int)result);
      } while (0);
  }
  out:
  Curl_eapi_leave(&guard);
  return result;
}

c_global const struct Curl_protocol Curl_protocol_ws = {
  ws_setup_conn, Curl_http_setup_filters, Curl_http, Curl_http_done, 0, 0, 0, 0,
  0, Curl_http_doing_pollset, 0, Curl_http_perform_pollset, 0, Curl_http_write_resp, Curl_http_write_resp_hd, 0,
  0, Curl_http_follow
};

c_tu_end sourceTU

end Curl.Lib.Ws
