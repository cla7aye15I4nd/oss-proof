import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Cfilters

open C99

c_tu_begin sourceTU "lib/cfilters.c"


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

c_proto CURLcode Curl_cf_def_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps);

c_proto _Bool Curl_cf_def_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data);

c_proto CURLcode Curl_cf_def_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_cf_def_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_cf_def_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2);

c_proto _Bool Curl_cf_def_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending);

c_proto CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto CURLcode Curl_cf_def_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2);

c_proto CURLcode Curl_cf_def_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_cf_def_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx);

c_proto void Curl_conn_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_cfilter * cf_new);

c_proto void Curl_cfchain_init(struct Curl_cfchain * chain, struct connectdata * conn, _Bool primary);

c_proto void Curl_cfchain_init_child(struct Curl_cfchain * chain, struct Curl_cfchain * parent);

c_proto void Curl_cfchain_cleanup(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto void Curl_cfchain_reset(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto void Curl_cfchain_add(struct Curl_cfchain * chain, struct Curl_cfilter * cf);

c_proto void Curl_cfchain_merge(struct Curl_cfchain * dest, struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_cf_discard(struct Curl_cfilter * * pcf, struct Curl_easy * data);

c_proto void Curl_conn_cf_discard_chain(struct Curl_cfilter * * pcf, struct Curl_easy * data);

c_proto CURLcode Curl_conn_cf_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done);

c_proto CURLcode Curl_conn_cf_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_conn_cf_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_conn_cf_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool ignore_result, int event, int arg1, void * arg2);

c_proto CURLcode Curl_conn_cf_get_ip_info(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * is_ipv6, struct ip_quadruple * ipquad);

c_proto _Bool Curl_conn_cf_is_ip_connected(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto unsigned char Curl_conn_cf_get_transport(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto int Curl_socktype_for_transport(uint8_t transport);

c_proto int Curl_protocol_for_transport(uint8_t transport);

c_proto const char * Curl_conn_cf_get_alpn_negotiated(struct Curl_cfilter * cf, struct Curl_easy * data);

c_proto _Bool Curl_conn_is_connected(struct connectdata * conn);

c_proto _Bool Curl_cfchain_is_connected(struct Curl_cfchain * chain);

c_proto _Bool Curl_cfchain_is_ip_connected(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_is_ssl(struct connectdata * conn);

c_proto _Bool Curl_cfchain_is_ssl(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_is_tunneling(struct connectdata * conn);

c_proto _Bool Curl_conn_get_ssl_info(struct Curl_easy * data, struct connectdata * conn, int query, struct curl_tlssessioninfo * info);

c_proto CURLcode Curl_conn_get_ip_info(struct Curl_easy * data, struct connectdata * conn, _Bool * is_ipv6, struct ip_quadruple * ipquad);

c_proto _Bool Curl_conn_is_multiplex(struct connectdata * conn);

c_proto _Bool Curl_cfchain_wants_maintenance(struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_has_safe_eos(struct connectdata * conn);

c_proto uint8_t Curl_conn_http_version(struct Curl_easy * data, struct connectdata * conn);

c_proto uint8_t Curl_conn_cf_http_version(struct Curl_easy * data, struct Curl_cfilter * cf);

c_proto unsigned char Curl_conn_get_transport(struct Curl_easy * data, struct connectdata * conn);

c_proto void Curl_conn_cntrl_update_info(struct Curl_easy * data, struct connectdata * conn);

c_proto void Curl_cfchain_cntrl_report_stats(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto void Curl_cfchain_remove_setup_filters(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto _Bool Curl_conn_data_pending(struct Curl_easy * data);

c_proto _Bool Curl_cfchain_data_pending(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto _Bool Curl_cfchain_needs_flush(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto CURLcode Curl_cfchain_flush(struct Curl_easy * data, struct Curl_cfchain * chain);

c_proto CURLcode Curl_conn_do_maintenance(struct Curl_easy * data);

c_proto struct Curl_cfilter * Curl_conn_get_first_cf(struct connectdata * conn, const struct Curl_cftype * cft);

c_fwd struct Curl_sockaddr_ex;

c_proto const struct Curl_sockaddr_ex * Curl_conn_get_remote_addr(struct Curl_easy * data);

c_proto CURLcode Curl_conn_cf_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps);

c_proto CURLcode Curl_cfchain_adjust_pollset(struct Curl_easy * data, struct Curl_cfchain * chain, struct easy_pollset * ps);

c_proto CURLcode Curl_conn_adjust_pollset(struct Curl_easy * data, struct connectdata * conn, struct easy_pollset * ps);

c_proto int Curl_conn_cf_poll(struct Curl_cfilter * cf, struct Curl_easy * data, timediff_t timeout_ms);

c_proto CURLcode Curl_cf_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_cf_send(struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_cf_recv_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, size_t maxlen, size_t * pnread);

c_proto CURLcode Curl_cf_send_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, const unsigned char * buf, size_t blen, size_t * pnwritten);

c_proto CURLcode Curl_conn_ev_data_setup(struct Curl_easy * data);

c_proto void Curl_conn_ev_data_done(struct Curl_easy * data, _Bool premature);

c_proto CURLcode Curl_conn_ev_data_pause(struct Curl_easy * data, _Bool do_pause);

c_proto _Bool Curl_conn_is_alive(struct Curl_easy * data, struct connectdata * conn, _Bool * input_pending);

c_proto CURLcode Curl_conn_keep_alive(struct Curl_easy * data, struct connectdata * conn);

c_proto void Curl_conn_get_current_host(struct Curl_easy * data, const char * * phost, int * pport);

c_proto size_t Curl_conn_get_max_concurrent(struct Curl_easy * data, struct connectdata * conn);

c_proto int Curl_conn_get_stream_error(struct Curl_easy * data, struct connectdata * conn);

c_proto void Curl_cfchain_trc(struct Curl_easy * data, struct Curl_cfilter * cf_report, struct Curl_cfchain * chain, const char * info);

c_proto CURLcode Curl_conn_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_conn_send(struct Curl_easy * data, const void * buf, size_t len, _Bool eos, size_t * pnwritten);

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

c_typedef_fn CURLcode Curl_bufq_writer(void *, const uint8_t *, size_t, size_t *);

c_proto CURLcode Curl_bufq_pass(struct bufq * q, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten);

c_typedef_fn CURLcode Curl_bufq_reader(void *, uint8_t *, size_t, size_t *);

c_proto CURLcode Curl_bufq_sipn(struct bufq * q, size_t max_len, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread);

c_proto CURLcode Curl_bufq_write_pass(struct bufq * q, const uint8_t * buf, size_t len, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten);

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

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_cf_infof(struct Curl_easy * data, const struct Curl_cfilter * cf, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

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

c_proto int Curl_pollset_poll(struct Curl_easy * data, struct easy_pollset * ps, timediff_t timeout_ms);

c_fn CURLcode Curl_cf_def_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  CURLcode result;
  if (cf->connected) {
    *done = 1;
    return CURLE_OK;
  }
  if (cf->next) {
    result = cf->next->cft->do_connect(cf->next, data, done);
    if (result || !*done)
      return result;
  }
  cf->connected = 1;
  *done = 1;
  return CURLE_OK;
}

c_fn CURLcode Curl_cf_def_shutdown(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  (void)cf;
  (void)data;
  *done = 1;
  return CURLE_OK;
}

c_fn CURLcode Curl_cf_def_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  (void)cf;
  (void)data;
  (void)ps;
  return CURLE_OK;
}

c_fn _Bool Curl_cf_def_data_pending(struct Curl_cfilter * cf, const struct Curl_easy * data) {
  return cf->next ? cf->next->cft->has_data_pending(cf->next, data) : 0;
}

c_fn CURLcode Curl_cf_def_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten) {
  if (cf->next)
    return cf->next->cft->do_send(cf->next, data, buf, len, eos, pnwritten);
  *pnwritten = 0;
  return CURLE_RECV_ERROR;
}

c_fn CURLcode Curl_cf_def_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  if (cf->next)
    return cf->next->cft->do_recv(cf->next, data, buf, len, pnread);
  *pnread = 0;
  return CURLE_SEND_ERROR;
}

c_fn _Bool Curl_cf_def_conn_is_alive(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * input_pending) {
  return cf->next ? cf->next->cft->is_alive(cf->next, data, input_pending) : 0;
}

c_fn CURLcode Curl_cf_def_conn_keep_alive(struct Curl_cfilter * cf, struct Curl_easy * data) {
  return cf->next ? cf->next->cft->keep_alive(cf->next, data) : CURLE_OK;
}

c_fn CURLcode Curl_cf_def_query(struct Curl_cfilter * cf, struct Curl_easy * data, int query, int * pres1, void * pres2) {
  return cf->next ? cf->next->cft->query(cf->next, data, query, pres1, pres2) : CURLE_UNKNOWN_OPTION;
}

c_fn void Curl_cfchain_trc(struct Curl_easy * data, struct Curl_cfilter * cf_report, struct Curl_cfchain * chain, const char * info) {
  if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1) && chain) {
    struct Curl_cfilter * cf = chain->cf;
    if (cf) {
      char msg[256];
      char * buf;
      int blen;
      int n;
      buf = msg;
      blen = (sizeof((msg))) - 1;
      n = curl_msnprintf(buf, blen, "%s [CHAIN%s]%s", info, chain->primary ? "" : "-1", chain->parent ? "..." : "");
      buf += n;
      blen -= n;
      for (; cf && blen; cf = cf->next) {
        n = curl_msnprintf(buf, blen, "[%s%s]", cf->connected ? "" : "!", cf->cft->name);
        buf += n;
        blen -= n;
      }
      if (chain->sock != (-1)) {
        n = curl_msnprintf(buf, blen, "<fd=%d>", chain->sock);
        blen -= n;
      }
      if (cf_report)
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf_report) && (cf_report)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf_report, "%s%s", msg, blen ? "" : "...");
        } while (0);
      else
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "%s%s", msg, blen ? "" : "...");
        } while (0);
    } else {
      if (cf_report)
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf_report) && (cf_report)->cft->log_level >= 1))
            Curl_trc_cf_infof(data, cf_report, "%s [%d][-]", info, chain->primary ? 0 : 1);
        } while (0);
      else
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
            Curl_trc_multi(data, "%s [%d][-]", info, chain->primary ? 0 : 1);
        } while (0);
    }
  }
}

c_fn void Curl_conn_cf_discard_chain(struct Curl_cfilter * * pcf, struct Curl_easy * data) {
  struct Curl_cfilter * cfn;
  struct Curl_cfilter * cf = *pcf;
  if (cf) {
    *pcf = ((void *)0);
    while (cf) {
      cfn = cf->next;
      cf->next = ((void *)0);
      cf->cft->destroy(cf, data);
      Curl_cfree(cf);
      cf = cfn;
    }
  }
}

c_fn CURLcode Curl_cf_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  struct Curl_cfilter * cf;
  do {
  } while (0);
  do {
  } while (0);
  cf = data->conn->chain.cf;
  while (cf && !cf->connected)
    cf = cf->next;
  if (cf)
    return cf->cft->do_recv(cf, data, buf, len, pnread);
  Curl_failf(data, "recv: no filter connected");
  do {
  } while (0);
  *pnread = 0;
  return CURLE_FAILED_INIT;
}

c_fn CURLcode Curl_cf_send(struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten) {
  struct Curl_cfilter * cf;
  do {
  } while (0);
  do {
  } while (0);
  cf = data->conn->chain.cf;
  while (cf && !cf->connected)
    cf = cf->next;
  if (cf) {
    return cf->cft->do_send(cf, data, buf, len, eos, pnwritten);
  }
  Curl_failf(data, "send: no filter connected");
  do {
  } while (0);
  *pnwritten = 0;
  return CURLE_FAILED_INIT;
}

c_struct cf_io_ctx {
  struct Curl_easy * data;
  struct Curl_cfilter * cf;
};

c_fn static CURLcode cf_bufq_reader(void * writer_ctx, unsigned char * buf, size_t blen, size_t * pnread) {
  struct cf_io_ctx * io = writer_ctx;
  return Curl_conn_cf_recv(io->cf, io->data, (char *)buf, blen, pnread);
}

c_fn CURLcode Curl_cf_recv_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, size_t maxlen, size_t * pnread) {
  struct cf_io_ctx io;
  if (!cf || !data) {
    *pnread = 0;
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  io.data = data;
  io.cf = cf;
  return Curl_bufq_sipn(bufq, maxlen, cf_bufq_reader, &io, pnread);
}

c_fn static CURLcode cf_bufq_writer(void * writer_ctx, const uint8_t * buf, size_t buflen, size_t * pnwritten) {
  struct cf_io_ctx * io = writer_ctx;
  return Curl_conn_cf_send(io->cf, io->data, buf, buflen, 0, pnwritten);
}

c_fn CURLcode Curl_cf_send_bufq(struct Curl_cfilter * cf, struct Curl_easy * data, struct bufq * bufq, const unsigned char * buf, size_t blen, size_t * pnwritten) {
  struct cf_io_ctx io;
  if (!cf || !data) {
    *pnwritten = 0;
    return CURLE_BAD_FUNCTION_ARGUMENT;
  }
  io.data = data;
  io.cf = cf;
  if (buf && blen)
    return Curl_bufq_write_pass(bufq, buf, blen, cf_bufq_writer, &io, pnwritten);
  else
    return Curl_bufq_pass(bufq, cf_bufq_writer, &io, pnwritten);
}

c_fn CURLcode Curl_cf_create(struct Curl_cfilter * * pcf, const struct Curl_cftype * cft, void * ctx) {
  struct Curl_cfilter * cf;
  CURLcode result = CURLE_OUT_OF_MEMORY;
  do {
  } while (0);
  cf = Curl_ccalloc(1, (sizeof((*cf))));
  if (!cf)
    goto out;
  cf->cft = cft;
  cf->ctx = ctx;
  result = CURLE_OK;
  out:
  *pcf = cf;
  return result;
}

c_fn void Curl_cfchain_init(struct Curl_cfchain * chain, struct connectdata * conn, _Bool primary) {
  chain->cf = ((void *)0);
  chain->parent = ((void *)0);
  chain->conn = conn;
  chain->sock = (-1);
  chain->shutdown_start_ms = -1;
  chain->primary = primary;
  chain->ipv6 = 0;
}

c_fn void Curl_cfchain_init_child(struct Curl_cfchain * chain, struct Curl_cfchain * parent) {
  chain->cf = ((void *)0);
  chain->parent = parent;
  chain->conn = parent->conn;
  chain->sock = (-1);
  chain->shutdown_start_ms = parent->shutdown_start_ms;
  chain->primary = parent->primary;
  chain->ipv6 = 0;
}

c_fn void Curl_cfchain_reset(struct Curl_cfchain * chain, struct Curl_easy * data) {
  Curl_conn_cf_discard_chain(&chain->cf, data);
  chain->sock = (-1);
  chain->shutdown_start_ms = -1;
  chain->ipv6 = 0;
}

c_fn void Curl_cfchain_cleanup(struct Curl_cfchain * chain, struct Curl_easy * data) {
  Curl_cfchain_reset(chain, data);
  chain->conn = ((void *)0);
  chain->parent = ((void *)0);
}

c_fn void Curl_cfchain_add(struct Curl_cfchain * chain, struct Curl_cfilter * cf) {
  if (cf) {
    do {
    } while (0);
    cf->next = chain->cf;
    chain->cf = cf;
    cf->chain = chain;
  }
}

c_fn void Curl_cfchain_merge(struct Curl_cfchain * dest, struct Curl_cfchain * chain) {
  struct Curl_cfilter * * panchor = &dest->cf;
  struct Curl_cfilter * cf = chain->cf;
  while (*panchor)
    panchor = &(*panchor)->next;
  *panchor = cf;
  for (; cf; cf = cf->next)
    cf->chain = dest;
  chain->cf = ((void *)0);
  if (chain->sock != (-1)) {
    do {
    } while (0);
    dest->sock = chain->sock;
    dest->ipv6 = chain->ipv6;
  }
}

c_fn void Curl_conn_cf_insert_after(struct Curl_cfilter * cf_at, struct Curl_cfilter * cf_new) {
  struct Curl_cfilter * tail;
  struct Curl_cfilter * * pnext;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  tail = cf_at->next;
  cf_at->next = cf_new;
  do {
    cf_new->chain = cf_at->chain;
    pnext = &cf_new->next;
    cf_new = cf_new->next;
  } while (cf_new);
  *pnext = tail;
}

c_fn _Bool Curl_conn_cf_discard(struct Curl_cfilter * * pcf, struct Curl_easy * data) {
  struct Curl_cfilter * cf = pcf ? *pcf : ((void *)0);
  _Bool found = 0;
  if (cf) {
    if (cf->chain) {
      struct Curl_cfilter * * pprev = &cf->chain->cf;
      while (*pprev) {
        if (*pprev == *pcf) {
          *pprev = (*pcf)->next;
          cf->next = ((void *)0);
          found = 1;
          break;
        }
        pprev = &(*pprev)->next;
      }
    }
    Curl_conn_cf_discard_chain(pcf, data);
  }
  return found;
}

c_fn CURLcode Curl_conn_cf_connect(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * done) {
  if (cf)
    return cf->cft->do_connect(cf, data, done);
  return CURLE_FAILED_INIT;
}

c_fn CURLcode Curl_conn_cf_send(struct Curl_cfilter * cf, struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten) {
  if (cf)
    return cf->cft->do_send(cf, data, buf, len, eos, pnwritten);
  *pnwritten = 0;
  return CURLE_SEND_ERROR;
}

c_fn CURLcode Curl_conn_cf_recv(struct Curl_cfilter * cf, struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  if (cf)
    return cf->cft->do_recv(cf, data, buf, len, pnread);
  *pnread = 0;
  return CURLE_RECV_ERROR;
}

c_fn static CURLcode cf_cntrl_all(struct connectdata * conn, struct Curl_easy * data, _Bool ignore_result, int event, int arg1, void * arg2) {
  return Curl_conn_cf_cntrl(conn->chain.cf, data, ignore_result, event, arg1, arg2);
}

c_fn _Bool Curl_conn_cf_is_ip_connected(struct Curl_cfilter * cf, struct Curl_easy * data) {
  if (cf) {
    int value = 0;
    if (!cf->cft->query(cf, data, 16, &value, ((void *)0)))
      return !!value;
  }
  return 0;
}

c_fn void Curl_conn_cntrl_update_info(struct Curl_easy * data, struct connectdata * conn) {
  cf_cntrl_all(conn, data, 1, (256 + 0), 0, ((void *)0));
}

c_fn void Curl_cfchain_cntrl_report_stats(struct Curl_easy * data, struct Curl_cfchain * chain) {
  (void)Curl_conn_cf_cntrl(chain->cf, data, 1, (256 + 3), 0, ((void *)0));
}

c_fn void Curl_cfchain_remove_setup_filters(struct Curl_easy * data, struct Curl_cfchain * chain) {
  struct Curl_cfilter * * anchor = &chain->cf;
  while (*anchor) {
    struct Curl_cfilter * cf = *anchor;
    if (cf->connected && (cf->cft->flags & (1 << 5))) {
      *anchor = cf->next;
      cf->next = ((void *)0);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
          Curl_trc_cf_infof(data, cf, "removing connected setup filter");
      } while (0);
      cf->cft->destroy(cf, data);
      Curl_cfree(cf);
    } else
      anchor = &cf->next;
  }
}

c_fn _Bool Curl_cfchain_is_connected(struct Curl_cfchain * chain) {
  if (chain->cf)
    return (_Bool)chain->cf->connected;
  else
    if (chain->conn->scheme->flags & (1 << 4))
      return 1;
  return 0;
}

c_fn _Bool Curl_conn_is_connected(struct connectdata * conn) {
  return Curl_cfchain_is_connected(&conn->chain);
}

c_fn _Bool Curl_cfchain_is_ip_connected(struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf = chain->cf;
  while (cf) {
    if (cf->connected)
      return 1;
    if (cf->cft->flags & (1 << 0))
      return 0;
    cf = cf->next;
  }
  return 0;
}

c_fn static _Bool cf_is_tunneling(struct Curl_cfilter * cf) {
  for (; cf; cf = cf->next) {
    if ((cf->cft->flags & (1 << 3)))
      return 1;
  }
  return 0;
}

c_fn _Bool Curl_conn_is_tunneling(struct connectdata * conn) {
  return conn ? cf_is_tunneling(conn->chain.cf) : 0;
}

c_fn static _Bool cf_is_ssl(struct Curl_cfilter * cf) {
  for (; cf; cf = cf->next) {
    if ((cf->cft->flags & (1 << 1)) && !(cf->cft->flags & (1 << 3)))
      return 1;
    if (cf->cft->flags & (1 << 0))
      return 0;
  }
  return 0;
}

c_fn _Bool Curl_cfchain_is_ssl(struct Curl_cfchain * chain) {
  return cf_is_ssl(chain->cf);
}

c_fn _Bool Curl_conn_is_ssl(struct connectdata * conn) {
  return conn ? Curl_cfchain_is_ssl(&conn->chain) : 0;
}

c_fn _Bool Curl_conn_get_ssl_info(struct Curl_easy * data, struct connectdata * conn, int query, struct curl_tlssessioninfo * info) {
  if (Curl_conn_is_ssl(conn)) {
    struct Curl_cfilter * cf = conn->chain.cf;
    CURLcode result = cf ? cf->cft->query(cf, data, query, ((void *)0), (void *)info) : CURLE_UNKNOWN_OPTION;
    return !result;
  }
  return 0;
}

c_fn CURLcode Curl_conn_get_ip_info(struct Curl_easy * data, struct connectdata * conn, _Bool * is_ipv6, struct ip_quadruple * ipquad) {
  struct Curl_cfilter * cf = conn ? conn->chain.cf : ((void *)0);
  return Curl_conn_cf_get_ip_info(cf, data, is_ipv6, ipquad);
}

c_fn static _Bool cfchain_is_multiplex(struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf;
  for (cf = chain->cf; cf; cf = cf->next) {
    if (cf->cft->flags & (1 << 2))
      return 1;
    if (cf->cft->flags & ((1 << 0) | (1 << 1)))
      return 0;
  }
  return 0;
}

c_fn _Bool Curl_conn_is_multiplex(struct connectdata * conn) {
  return cfchain_is_multiplex(&conn->chain);
}

c_fn _Bool Curl_cfchain_wants_maintenance(struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf;
  for (cf = chain->cf; cf; cf = cf->next) {
    if (cf->cft->flags & (1 << 7))
      return 1;
  }
  return 0;
}

c_fn _Bool Curl_conn_has_safe_eos(struct connectdata * conn) {
  struct Curl_cfilter * cf;
  for (cf = conn->chain.cf; cf; cf = cf->next) {
    if (cf->cft->flags & (1 << 8))
      return 1;
    if (cf->cft->flags & ((1 << 0) | (1 << 1)))
      return 0;
  }
  return 0;
}

c_fn unsigned char Curl_conn_get_transport(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf = conn->chain.cf;
  return Curl_conn_cf_get_transport(cf, data);
}

c_fn int Curl_socktype_for_transport(uint8_t transport) {
  switch (transport) {
  case 3:
    return SOCK_STREAM;
  case 6:
    return SOCK_STREAM;
  default:
    return SOCK_DGRAM;
  }
}

c_fn int Curl_protocol_for_transport(uint8_t transport) {
  switch (transport) {
  case 3:
    return IPPROTO_TCP;
  case 6:
    return IPPROTO_IP;
  default:
    return IPPROTO_UDP;
  }
}

c_fn uint8_t Curl_conn_cf_http_version(struct Curl_easy * data, struct Curl_cfilter * cf) {
  CURLcode result = CURLE_UNKNOWN_OPTION;
  uint8_t v = 0;
  for (; cf; cf = cf->next) {
    if (cf->cft->flags & (1 << 4)) {
      int value = 0;
      result = cf->cft->query(cf, data, 9, &value, ((void *)0));
      if (!result && ((value < 0) || (value > 255)))
        result = CURLE_FAILED_INIT;
      else
        v = (uint8_t)value;
      break;
    }
    if (cf->cft->flags & ((1 << 0) | (1 << 1)))
      break;
  }
  return (uint8_t)(result ? 0 : v);
}

c_fn uint8_t Curl_conn_http_version(struct Curl_easy * data, struct connectdata * conn) {
  return Curl_conn_cf_http_version(data, conn->chain.cf);
}

c_fn _Bool Curl_cfchain_data_pending(struct Curl_easy * data, struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf = chain->cf;
  while (cf && !cf->connected)
    cf = cf->next;
  return cf ? cf->cft->has_data_pending(cf, data) : 0;
}

c_fn _Bool Curl_conn_data_pending(struct Curl_easy * data) {
  return data->conn ? Curl_cfchain_data_pending(data, &data->conn->chain) : 0;
}

c_fn _Bool Curl_cfchain_needs_flush(struct Curl_easy * data, struct Curl_cfchain * chain) {
  struct Curl_cfilter * cf = chain->cf;
  int pending = 0;
  CURLcode result = cf ? cf->cft->query(cf, data, 7, &pending, ((void *)0)) : CURLE_UNKNOWN_OPTION;
  return (result || !pending) ? 0 : 1;
}

c_fn CURLcode Curl_conn_cf_adjust_pollset(struct Curl_cfilter * cf, struct Curl_easy * data, struct easy_pollset * ps) {
  CURLcode result = CURLE_OK;
  for (; cf && !result; cf = cf->next) {
    if (cf->shutdown)
      continue;
    if (cf->connected || (cf->cft->flags & (1 << 6)) || !cf->next || cf->next->connected)
      result = cf->cft->adjust_pollset(cf, data, ps);
  }
  return result;
}

c_fn CURLcode Curl_cfchain_adjust_pollset(struct Curl_easy * data, struct Curl_cfchain * chain, struct easy_pollset * ps) {
  if (chain->cf && (!!ps->n || !chain->cf->connected || ((chain)->shutdown_start_ms >= 0))) {
    return Curl_conn_cf_adjust_pollset(chain->cf, data, ps);
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_conn_adjust_pollset(struct Curl_easy * data, struct connectdata * conn, struct easy_pollset * ps) {
  do {
  } while (0);
  do {
  } while (0);
  return Curl_cfchain_adjust_pollset(data, &conn->chain, ps);
}

c_fn int Curl_conn_cf_poll(struct Curl_cfilter * cf, struct Curl_easy * data, timediff_t timeout_ms) {
  struct easy_pollset ps;
  int rc;
  CURLcode result;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  Curl_pollset_init(&ps);
  result = Curl_conn_cf_adjust_pollset(cf, data, &ps);
  if (!result)
    rc = Curl_pollset_poll(data, &ps, timeout_ms);
  else
    rc = -1;
  Curl_pollset_cleanup(&ps);
  return rc;
}

c_fn void Curl_conn_get_current_host(struct Curl_easy * data, const char * * phost, int * pport) {
  struct Curl_cfilter * cf;
  struct Curl_cfilter * cf_proxy = ((void *)0);
  int portarg = -1;
  if (!data->conn) {
    do {
    } while (0);
    *phost = "";
    if (pport)
      *pport = -1;
    return;
  }
  cf = data->conn->chain.cf;
  while (cf && !cf->connected) {
    if ((cf->cft->flags & ((1 << 0) | (1 << 3))) == ((1 << 0) | (1 << 3)))
      cf_proxy = cf;
    cf = cf->next;
  }
  if (!cf_proxy || cf_proxy->cft->query(cf_proxy, data, 11, &portarg, ((void *)(uintptr_t)(const void *)(phost)))) {
    *phost = data->conn->origin->hostname;
    portarg = data->conn->origin->port;
  }
  if (pport)
    *pport = portarg;
}

c_fn CURLcode Curl_cf_def_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, int event, int arg1, void * arg2) {
  (void)cf;
  (void)data;
  (void)event;
  (void)arg1;
  (void)arg2;
  return CURLE_OK;
}

c_fn CURLcode Curl_conn_cf_cntrl(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool ignore_result, int event, int arg1, void * arg2) {
  CURLcode result = CURLE_OK;
  for (; cf; cf = cf->next) {
    if (cf->cft->cntrl == Curl_cf_def_cntrl)
      continue;
    result = cf->cft->cntrl(cf, data, event, arg1, arg2);
    if (!ignore_result && result)
      break;
  }
  return result;
}

c_fn unsigned char Curl_conn_cf_get_transport(struct Curl_cfilter * cf, struct Curl_easy * data) {
  int transport = 0;
  if (cf && !cf->cft->query(cf, data, 14, &transport, ((void *)0)))
    return (unsigned char)transport;
  return (unsigned char)(data->conn ? data->conn->transport_wanted : 0);
}

c_fn const char * Curl_conn_cf_get_alpn_negotiated(struct Curl_cfilter * cf, struct Curl_easy * data) {
  const char * alpn = ((void *)0);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (cf) && (cf)->cft->log_level >= 1))
      Curl_trc_cf_infof(data, cf, "query ALPN");
  } while (0);
  if (cf && !cf->cft->query(cf, data, 15, ((void *)0), ((void *)(uintptr_t)(const void *)(&alpn))))
    return alpn;
  return ((void *)0);
}

c_fn static const struct Curl_sockaddr_ex * cf_get_remote_addr(struct Curl_cfilter * cf, struct Curl_easy * data) {
  const struct Curl_sockaddr_ex * remote_addr = ((void *)0);
  if (cf && !cf->cft->query(cf, data, 10, ((void *)0), ((void *)(uintptr_t)(const void *)(&remote_addr))))
    return remote_addr;
  return ((void *)0);
}

c_fn CURLcode Curl_conn_cf_get_ip_info(struct Curl_cfilter * cf, struct Curl_easy * data, _Bool * is_ipv6, struct ip_quadruple * ipquad) {
  CURLcode result = CURLE_UNKNOWN_OPTION;
  if (cf) {
    int ipv6 = 0;
    result = cf->cft->query(cf, data, 8, &ipv6, ipquad);
    *is_ipv6 = !!ipv6;
  }
  return result;
}

c_fn struct Curl_cfilter * Curl_conn_get_first_cf(struct connectdata * conn, const struct Curl_cftype * cft) {
  if (conn) {
    struct Curl_cfilter * cf;
    for (cf = conn->chain.cf; cf; cf = cf->next) {
      if (cf->cft == cft)
        return cf;
    }
  }
  return ((void *)0);
}

c_fn const struct Curl_sockaddr_ex * Curl_conn_get_remote_addr(struct Curl_easy * data) {
  struct Curl_cfilter * cf = data->conn ? data->conn->chain.cf : ((void *)0);
  return cf ? cf_get_remote_addr(cf, data) : ((void *)0);
}

c_fn CURLcode Curl_conn_ev_data_setup(struct Curl_easy * data) {
  return cf_cntrl_all(data->conn, data, 0, 4, 0, ((void *)0));
}

c_fn CURLcode Curl_cfchain_flush(struct Curl_easy * data, struct Curl_cfchain * chain) {
  return Curl_conn_cf_cntrl(chain->cf, data, 0, (256 + 2), 0, ((void *)0));
}

c_fn CURLcode Curl_conn_do_maintenance(struct Curl_easy * data) {
  return Curl_conn_cf_cntrl(data->conn->chain.cf, data, 0, (256 + 4), 0, ((void *)0));
}

c_fn void Curl_conn_ev_data_done(struct Curl_easy * data, _Bool premature) {
  cf_cntrl_all(data->conn, data, 1, 7, premature, ((void *)0));
}

c_fn CURLcode Curl_conn_ev_data_pause(struct Curl_easy * data, _Bool do_pause) {
  return cf_cntrl_all(data->conn, data, 0, 6, do_pause, ((void *)0));
}

c_fn _Bool Curl_conn_is_alive(struct Curl_easy * data, struct connectdata * conn, _Bool * input_pending) {
  struct Curl_cfilter * cf = conn->chain.cf;
  return cf && !(cf)->chain->conn->bits.close && cf->cft->is_alive(cf, data, input_pending);
}

c_fn CURLcode Curl_conn_keep_alive(struct Curl_easy * data, struct connectdata * conn) {
  if (conn->chain.cf)
    return conn->chain.cf->cft->keep_alive(conn->chain.cf, data);
  return CURLE_OK;
}

c_fn size_t Curl_conn_get_max_concurrent(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfilter * cf;
  CURLcode result;
  int n = -1;
  cf = conn->chain.cf;
  result = cf ? cf->cft->query(cf, data, 1, &n, ((void *)0)) : CURLE_UNKNOWN_OPTION;
  return (result || n < 0) ? 1 : (size_t)n;
}

c_fn int Curl_conn_get_stream_error(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_cfchain * chain;
  CURLcode result;
  int n = 0;
  chain = &conn->chain;
  result = chain->cf ? chain->cf->cft->query(chain->cf, data, 6, &n, ((void *)0)) : CURLE_UNKNOWN_OPTION;
  return (result || n < 0) ? 0 : n;
}

c_fn CURLcode Curl_conn_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread) {
  do {
  } while (0);
  do {
  } while (0);
  if (data && data->conn && data->conn->do_recv)
    return data->conn->do_recv(data, buf, len, pnread);
  *pnread = 0;
  return CURLE_FAILED_INIT;
}

c_fn CURLcode Curl_conn_send(struct Curl_easy * data, const void * buf, size_t len, _Bool eos, size_t * pnwritten) {
  size_t write_len = len;
  do {
  } while (0);
  do {
  } while (0);
  if (data && data->conn && data->conn->do_send) {
    CURLcode result = data->conn->do_send(data, buf, write_len, eos, pnwritten);
    if (!result && (*pnwritten > write_len)) {
      do {
      } while (0);
      *pnwritten = 0;
      return CURLE_SEND_ERROR;
    }
    return result;
  }
  *pnwritten = 0;
  return CURLE_FAILED_INIT;
}

c_tu_end sourceTU

end Curl.Lib.Cfilters
