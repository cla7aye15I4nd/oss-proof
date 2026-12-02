import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Sendf

open C99

c_tu_begin sourceTU "lib/sendf.c"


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

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz(curl_off_t sonum);

c_proto size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax);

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

c_enum { CURLIOCMD_NOP, CURLIOCMD_RESTARTREAD, CURLIOCMD_LAST };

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

c_proto void Curl_bufq_free(struct bufq * q);

c_proto _Bool Curl_bufq_is_empty(const struct bufq * q);

c_proto CURLcode Curl_bufq_cwrite(struct bufq * q, const char * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_cread(struct bufq * q, char * buf, size_t len, size_t * pnread);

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

c_proto void Curl_rlimit_start(struct Curl_rlimit * r, const struct curltime * pts, int64_t total_tokens);

c_proto _Bool Curl_rlimit_active(struct Curl_rlimit * r);

c_proto int64_t Curl_rlimit_avail(struct Curl_rlimit * r, const struct curltime * pts);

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

c_global extern const struct Curl_cwtype Curl_cwt_out;

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

c_proto CURLcode Curl_client_write(struct Curl_easy * data, int type, const char * buf, size_t len);

c_proto CURLcode Curl_client_flush(struct Curl_easy * data, _Bool eos);

c_proto void Curl_client_cleanup(struct Curl_easy * data);

c_proto void Curl_client_reset(struct Curl_easy * data);

c_proto CURLcode Curl_client_start(struct Curl_easy * data);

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

c_proto size_t Curl_cwriter_count(struct Curl_easy * data, Curl_cwriter_phase phase);

c_proto CURLcode Curl_cwriter_add(struct Curl_easy * data, struct Curl_cwriter * writer);

c_proto struct Curl_cwriter * Curl_cwriter_get_by_type(struct Curl_easy * data, const struct Curl_cwtype * cwt);

c_proto struct Curl_cwriter * Curl_cwriter_get_by_name(struct Curl_easy * data, const char * name);

c_proto CURLcode Curl_cwriter_unpause(struct Curl_easy * data, _Bool flush);

c_proto CURLcode Curl_cwriter_def_init(struct Curl_easy * data, struct Curl_cwriter * writer);

c_proto CURLcode Curl_cwriter_def_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t nbytes);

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

c_proto CURLcode Curl_creader_def_init(struct Curl_easy * data, struct Curl_creader * reader);

c_proto void Curl_creader_def_close(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_def_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos);

c_proto _Bool Curl_creader_def_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader);

c_proto curl_off_t Curl_creader_def_total_length(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_def_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset);

c_proto CURLcode Curl_creader_def_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode);

c_proto _Bool Curl_creader_def_is_paused(struct Curl_easy * data, struct Curl_creader * reader);

c_proto void Curl_creader_def_done(struct Curl_easy * data, struct Curl_creader * reader, int premature);

c_proto CURLcode Curl_creader_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos);

c_proto void Curl_creader_clear_eos(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_create(struct Curl_creader * * preader, struct Curl_easy * data, const struct Curl_crtype * crt, Curl_creader_phase phase);

c_proto void Curl_creader_free(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_add(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_set(struct Curl_easy * data, struct Curl_creader * r);

c_proto CURLcode Curl_client_read(struct Curl_easy * data, char * buf, size_t blen, size_t * nread, _Bool * eos);

c_proto _Bool Curl_creader_needs_rewind(struct Curl_easy * data);

c_proto _Bool Curl_creader_will_rewind(struct Curl_easy * data);

c_proto void Curl_creader_set_rewind(struct Curl_easy * data, _Bool enable);

c_proto curl_off_t Curl_creader_total_length(struct Curl_easy * data);

c_proto curl_off_t Curl_creader_client_length(struct Curl_easy * data);

c_proto CURLcode Curl_creader_unpause(struct Curl_easy * data);

c_proto _Bool Curl_creader_is_paused(struct Curl_easy * data);

c_proto void Curl_creader_done(struct Curl_easy * data, int premature);

c_proto struct Curl_creader * Curl_creader_get_by_type(struct Curl_easy * data, const struct Curl_crtype * crt);

c_proto CURLcode Curl_creader_set_null(struct Curl_easy * data);

c_proto CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len);

c_proto CURLcode Curl_creader_set_buf(struct Curl_easy * data, const char * buf, size_t blen);

c_proto void Curl_debug(struct Curl_easy * data, curl_infotype type, const char * ptr, size_t size);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_write(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_read(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_read;

c_global extern struct curl_trc_feat Curl_trc_feat_write;

c_proto CURLcode Curl_xfer_pause_send(struct Curl_easy * data, _Bool enable);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_global extern const struct Curl_cwtype Curl_cwt_pause;

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrs_download_inc(struct Curl_easy * data, size_t delta);

c_proto void Curl_pgrsTime(struct Curl_easy * data, timerid timer);

c_fn static void cl_reset_writer(struct Curl_easy * data) {
  struct Curl_cwriter * writer = data->req.writer.stack;
  while (writer) {
    data->req.writer.stack = writer->next;
    writer->cwt->do_close(data, writer);
    Curl_cfree(writer);
    writer = data->req.writer.stack;
  }
  data->req.writer.paused = 0;
}

c_fn static void cl_reset_reader(struct Curl_easy * data) {
  struct Curl_creader * reader = data->req.reader.stack;
  data->req.reader_started = 0;
  while (reader) {
    data->req.reader.stack = reader->next;
    reader->crt->do_close(data, reader);
    Curl_cfree(reader);
    reader = data->req.reader.stack;
  }
}

c_fn void Curl_client_cleanup(struct Curl_easy * data) {
  cl_reset_reader(data);
  cl_reset_writer(data);
  data->req.bytecount = 0;
  data->req.headerline = 0;
}

c_fn void Curl_client_reset(struct Curl_easy * data) {
  if (data->req.rewind_read) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "client_reset, will rewind reader");
    } while (0);
  } else {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "client_reset, clear readers");
    } while (0);
    cl_reset_reader(data);
  }
  cl_reset_writer(data);
  data->req.bytecount = 0;
  data->req.headerline = 0;
}

c_fn CURLcode Curl_client_start(struct Curl_easy * data) {
  if (data->req.rewind_read) {
    struct Curl_creader * r = data->req.reader.stack;
    CURLcode result = CURLE_OK;
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "client start, rewind readers");
    } while (0);
    while (r) {
      result = r->crt->cntrl(data, r, CURL_CRCNTRL_REWIND);
      if (result) {
        Curl_failf(data, "rewind of client reader '%s' failed: %d", r->crt->name, (int)result);
        return result;
      }
      r = r->next;
    }
    data->req.rewind_read = 0;
    cl_reset_reader(data);
  }
  return CURLE_OK;
}

c_fn _Bool Curl_creader_will_rewind(struct Curl_easy * data) {
  return (_Bool)data->req.rewind_read;
}

c_fn void Curl_creader_set_rewind(struct Curl_easy * data, _Bool enable) {
  data->req.rewind_read = !!enable;
}

c_fn CURLcode Curl_cwriter_def_init(struct Curl_easy * data, struct Curl_cwriter * writer) {
  (void)data;
  (void)writer;
  return CURLE_OK;
}

c_fn CURLcode Curl_cwriter_def_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t nbytes) {
  return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (nbytes)) : CURLE_WRITE_ERROR);
}

c_fn CURLcode Curl_cwriter_def_flush(struct Curl_easy * data, struct Curl_cwriter * writer, _Bool eos) {
  return ((writer->next) ? (writer->next)->cwt->do_flush((data), (writer->next), (eos)) : CURLE_WRITE_ERROR);
}

c_fn void Curl_cwriter_def_close(struct Curl_easy * data, struct Curl_cwriter * writer) {
  (void)data;
  (void)writer;
}

c_fn static size_t get_max_body_write_len(struct Curl_easy * data, curl_off_t limit) {
  if (limit != -1) {
    return curlx_sotouz_range(limit - data->req.bytecount, 0, (18446744073709551615UL));
  }
  return (18446744073709551615UL);
}

c_struct cw_download_ctx {
  struct Curl_cwriter super;
  curl_bit started_response : 1;
  curl_bit started_body : 1;
};

c_fn static CURLcode cw_download_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t nbytes) {
  struct cw_download_ctx * ctx = writer->ctx;
  CURLcode result;
  size_t nwrite;
  size_t excess_len = 0;
  _Bool is_connect = !!(type & (1 << 4));
  if (!ctx->started_response && !(type & (1 << 4)) && (!(type & (1 << 1)) || data->req.upload_done)) {
    Curl_pgrsTime(data, TIMER_STARTTRANSFER);
    ctx->started_response = 1;
  }
  if (!(type & (1 << 0))) {
    if (is_connect && data->set.suppress_connect_headers)
      return CURLE_OK;
    result = ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (nbytes)) : CURLE_WRITE_ERROR);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
        Curl_trc_write(data, "download_write header(type=%x, blen=%zu) -> %d", (unsigned int)type, nbytes, (int)result);
    } while (0);
    return result;
  }
  if (!ctx->started_body && !(type & ((1 << 1) | (1 << 4)))) {
    Curl_rlimit_start(&data->progress.dl.rlimit, Curl_pgrs_now(data), data->req.size);
    ctx->started_body = 1;
  }
  if (data->req.no_body && nbytes > 0) {
    Curl_conncontrol((data->conn), 2);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
        Curl_trc_write(data, "download_write body(type=%x, blen=%zu), did not want a BODY", (unsigned int)type, nbytes);
    } while (0);
    data->req.download_done = 1;
    if (data->info.header_size)
      return CURLE_OK;
    return CURLE_WEIRD_SERVER_REPLY;
  }
  nwrite = nbytes;
  if (data->req.maxdownload != -1) {
    size_t wmax = get_max_body_write_len(data, data->req.maxdownload);
    if (nwrite > wmax) {
      excess_len = nbytes - wmax;
      nwrite = wmax;
    }
    if (nwrite == wmax) {
      data->req.download_done = 1;
    }
    if ((type & (1 << 7)) && !data->req.no_body && (data->req.size > data->req.bytecount)) {
      Curl_failf(data, "end of response with %ld bytes missing", data->req.size - data->req.bytecount);
      return CURLE_PARTIAL_FILE;
    }
  }
  if (data->set.max_filesize && !data->req.ignorebody) {
    size_t wmax = get_max_body_write_len(data, data->set.max_filesize);
    if (nwrite > wmax) {
      nwrite = wmax;
    }
  }
  if (!data->req.ignorebody && (nwrite || (type & (1 << 7)))) {
    result = ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (nwrite)) : CURLE_WRITE_ERROR);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
        Curl_trc_write(data, "download_write body(type=%x, blen=%zu) -> %d", (unsigned int)type, nbytes, (int)result);
    } while (0);
    if (result)
      return result;
  }
  if (nwrite) {
    data->req.bytecount += nwrite;
    Curl_pgrs_download_inc(data, nwrite);
  }
  if (excess_len) {
    if (!data->req.ignorebody) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Excess found writing body: excess = %zu, size = %ld, maxdownload = %ld, bytecount = %ld", excess_len, data->req.size, data->req.maxdownload, data->req.bytecount);
      } while (0);
      Curl_conncontrol((data->conn), 1);
    }
  } else
    if ((nwrite < nbytes) && !data->req.ignorebody) {
      Curl_failf(data, "Exceeded the maximum allowed file size (%ld) with %ld bytes", data->set.max_filesize, data->req.bytecount);
      return CURLE_FILESIZE_EXCEEDED;
    }
  return CURLE_OK;
}

c_global static const struct Curl_cwtype cw_download = { "protocol", ((void *)0), 0, Curl_cwriter_def_init, cw_download_write, Curl_cwriter_def_flush, Curl_cwriter_def_close, (sizeof(struct cw_download_ctx)) };

c_fn static CURLcode cw_raw_write(struct Curl_easy * data, struct Curl_cwriter * writer, int type, const char * buf, size_t nbytes) {
  if (type & (1 << 0) && data->set.verbose && !data->req.ignorebody) {
    Curl_debug(data, CURLINFO_DATA_IN, buf, nbytes);
  }
  return ((writer->next) ? (writer->next)->cwt->do_write((data), (writer->next), (type), (buf), (nbytes)) : CURLE_WRITE_ERROR);
}

c_global static const struct Curl_cwtype cw_raw = { "raw", ((void *)0), 0, Curl_cwriter_def_init, cw_raw_write, Curl_cwriter_def_flush, Curl_cwriter_def_close, (sizeof(struct Curl_cwriter)) };

c_fn static void cwriter_add(struct Curl_easy * data, struct Curl_cwriter * writer) {
  struct Curl_cwriter * * anchor = &data->req.writer.stack;
  while (*anchor && (*anchor)->phase < writer->phase)
    anchor = &(*anchor)->next;
  writer->next = *anchor;
  *anchor = writer;
}

c_fn static CURLcode do_init_writer_stack(struct Curl_easy * data) {
  struct Curl_cwriter * writer;
  CURLcode result;
  do {
  } while (0);
  result = Curl_cwriter_create(&data->req.writer.stack, data, &Curl_cwt_out, CURL_CW_CLIENT);
  if (result)
    return result;
  result = Curl_cwriter_create(&writer, data, &cw_download, CURL_CW_PROTOCOL);
  if (result)
    return result;
  cwriter_add(data, writer);
  result = Curl_cwriter_create(&writer, data, &cw_raw, CURL_CW_RAW);
  if (result)
    return result;
  cwriter_add(data, writer);
  return result;
}

c_fn CURLcode Curl_client_write(struct Curl_easy * data, int type, const char * buf, size_t len) {
  CURLcode result;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  if (!data->req.writer.stack) {
    result = do_init_writer_stack(data);
    if (result)
      return result;
    do {
    } while (0);
  }
  result = ((data->req.writer.stack) ? (data->req.writer.stack)->cwt->do_write((data), (data->req.writer.stack), (type), (buf), (len)) : CURLE_WRITE_ERROR);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
      Curl_trc_write(data, "client_write(type=%x, len=%zu) -> %d", (unsigned int)type, len, (int)result);
  } while (0);
  return result;
}

c_fn CURLcode Curl_client_flush(struct Curl_easy * data, _Bool eos) {
  CURLcode result;
  if (!data->req.writer.stack) {
    result = do_init_writer_stack(data);
    if (result)
      return result;
    do {
    } while (0);
  }
  result = ((data->req.writer.stack) ? (data->req.writer.stack)->cwt->do_flush((data), (data->req.writer.stack), (eos)) : CURLE_WRITE_ERROR);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_write)->log_level >= 1))
      Curl_trc_write(data, "client_flush(eos=%d) -> %d", eos, (int)result);
  } while (0);
  return result;
}

c_fn CURLcode Curl_cwriter_create(struct Curl_cwriter * * pwriter, struct Curl_easy * data, const struct Curl_cwtype * cwt, Curl_cwriter_phase phase) {
  struct Curl_cwriter * writer = ((void *)0);
  CURLcode result = CURLE_OUT_OF_MEMORY;
  void * p;
  do {
  } while (0);
  p = Curl_ccalloc(1, cwt->cwriter_size);
  if (!p)
    goto out;
  writer = (struct Curl_cwriter *)p;
  writer->cwt = cwt;
  writer->ctx = p;
  writer->phase = phase;
  result = cwt->do_init(data, writer);
  out:
  *pwriter = result ? ((void *)0) : writer;
  if (result)
    Curl_cfree(writer);
  return result;
}

c_fn void Curl_cwriter_free(struct Curl_easy * data, struct Curl_cwriter * writer) {
  if (writer) {
    writer->cwt->do_close(data, writer);
    Curl_cfree(writer);
  }
}

c_fn size_t Curl_cwriter_count(struct Curl_easy * data, Curl_cwriter_phase phase) {
  struct Curl_cwriter * w;
  size_t n = 0;
  for (w = data->req.writer.stack; w; w = w->next) {
    if (w->phase == phase)
      ++n;
  }
  return n;
}

c_fn static CURLcode cwriter_ensure_pause_writer(struct Curl_easy * data) {
  struct Curl_cwriter * writer = Curl_cwriter_get_by_type(data, &Curl_cwt_pause);
  CURLcode result = CURLE_OK;
  if (!writer) {
    result = Curl_cwriter_create(&writer, data, &Curl_cwt_pause, CURL_CW_BEFORE_DECODE);
    if (!result)
      cwriter_add(data, writer);
  }
  return result;
}

c_fn CURLcode Curl_cwriter_add(struct Curl_easy * data, struct Curl_cwriter * writer) {
  CURLcode result;
  struct Curl_cwriter * * anchor = &data->req.writer.stack;
  if (!*anchor) {
    result = do_init_writer_stack(data);
    if (result)
      return result;
  }
  if (writer->cwt->flags & (1U << 0)) {
    result = cwriter_ensure_pause_writer(data);
    if (result)
      return result;
  }
  cwriter_add(data, writer);
  return CURLE_OK;
}

c_fn struct Curl_cwriter * Curl_cwriter_get_by_name(struct Curl_easy * data, const char * name) {
  struct Curl_cwriter * writer;
  for (writer = data->req.writer.stack; writer; writer = writer->next) {
    if (!strcmp(name, writer->cwt->name))
      return writer;
  }
  return ((void *)0);
}

c_fn struct Curl_cwriter * Curl_cwriter_get_by_type(struct Curl_easy * data, const struct Curl_cwtype * cwt) {
  struct Curl_cwriter * writer;
  for (writer = data->req.writer.stack; writer; writer = writer->next) {
    if (writer->cwt == cwt)
      return writer;
  }
  return ((void *)0);
}

c_fn CURLcode Curl_cwriter_unpause(struct Curl_easy * data, _Bool flush) {
  data->req.writer.paused = 0;
  return (flush && data->req.writer.stack) ? ((data->req.writer.stack) ? (data->req.writer.stack)->cwt->do_flush((data), (data->req.writer.stack), (0)) : CURLE_WRITE_ERROR) : CURLE_OK;
}

c_fn CURLcode Curl_creader_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos) {
  *nread = 0;
  *eos = 0;
  if (!reader)
    return CURLE_READ_ERROR;
  return reader->crt->do_read(data, reader, buf, blen, nread, eos);
}

c_fn void Curl_creader_clear_eos(struct Curl_easy * data, struct Curl_creader * reader) {
  while (reader) {
    (void)reader->crt->cntrl(data, reader, CURL_CRCNTRL_CLEAR_EOS);
    reader = reader->next;
  }
}

c_fn CURLcode Curl_creader_def_init(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return CURLE_OK;
}

c_fn void Curl_creader_def_close(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
}

c_fn CURLcode Curl_creader_def_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * nread, _Bool * eos) {
  if (reader->next)
    return reader->next->crt->do_read(data, reader->next, buf, blen, nread, eos);
  else {
    *nread = 0;
    *eos = 0;
    return CURLE_READ_ERROR;
  }
}

c_fn _Bool Curl_creader_def_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return 0;
}

c_fn curl_off_t Curl_creader_def_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  return reader->next ? reader->next->crt->total_length(data, reader->next) : -1;
}

c_fn CURLcode Curl_creader_def_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset) {
  (void)data;
  (void)reader;
  (void)offset;
  return CURLE_READ_ERROR;
}

c_fn CURLcode Curl_creader_def_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode) {
  (void)data;
  (void)reader;
  (void)opcode;
  return CURLE_OK;
}

c_fn _Bool Curl_creader_def_is_paused(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return 0;
}

c_fn void Curl_creader_def_done(struct Curl_easy * data, struct Curl_creader * reader, int premature) {
  (void)data;
  (void)reader;
  (void)premature;
}

c_struct cr_in_ctx {
  struct Curl_creader super;
  curl_read_callback read_cb;
  void * cb_user_data;
  curl_off_t total_len;
  curl_off_t read_len;
  CURLcode error_result;
  curl_bit seen_eos : 1;
  curl_bit errored : 1;
  curl_bit has_used_cb : 1;
  curl_bit is_paused : 1;
  curl_bit use_fread : 1;
};

c_fn static CURLcode cr_in_init(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_in_ctx * ctx = reader->ctx;
  ctx->read_cb = data->state.fread_func;
  ctx->cb_user_data = data->state.in;
  ctx->use_fread = !data->set.is_fread_set;
  ctx->total_len = -1;
  ctx->read_len = 0;
  return CURLE_OK;
}

c_fn static CURLcode cr_in_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  struct cr_in_ctx * ctx = reader->ctx;
  CURLcode result = CURLE_OK;
  size_t nread;
  ctx->is_paused = 0;
  if (ctx->errored) {
    *pnread = 0;
    *peos = 0;
    return ctx->error_result;
  }
  if (ctx->seen_eos) {
    *pnread = 0;
    *peos = 1;
    return CURLE_OK;
  }
  if (ctx->total_len >= 0) {
    blen = curlx_sotouz_range(ctx->total_len - ctx->read_len, 0, blen);
  }
  nread = 0;
  if (ctx->read_cb && blen) {
    struct Curl_mapi_guard guard;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_cr_in_read);
    nread = ctx->read_cb(buf, 1, blen, ctx->cb_user_data);
    Curl_cbapi_leave(&guard);
    ctx->has_used_cb = 1;
    if (ctx->use_fread && ferror((FILE *)ctx->cb_user_data)) {
      Curl_failf(data, "Error reading upload data");
      ctx->errored = 1;
      ctx->error_result = CURLE_READ_ERROR;
      *pnread = 0;
      *peos = 0;
      return CURLE_READ_ERROR;
    }
  }
  switch (nread) {
  case 0:
    if ((ctx->total_len >= 0) && (ctx->read_len < ctx->total_len)) {
      Curl_failf(data, "client read function EOF fail, only %ld/%ld of needed bytes read", ctx->read_len, ctx->total_len);
      result = CURLE_READ_ERROR;
      break;
    }
  *pnread = 0;
  *peos = 1;
  ctx->seen_eos = 1;
  break;
  case 268435456:
    Curl_failf(data, "operation aborted by callback");
  *pnread = 0;
  *peos = 0;
  ctx->errored = 1;
  ctx->error_result = CURLE_ABORTED_BY_CALLBACK;
  result = CURLE_ABORTED_BY_CALLBACK;
  break;
  case 268435457:
    if (data->conn->scheme->flags & (1 << 4)) {
      Curl_failf(data, "Read callback asked for PAUSE when not supported");
      result = CURLE_READ_ERROR;
      break;
    }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_in_read, callback returned CURL_READFUNC_PAUSE");
  } while (0);
  ctx->is_paused = 1;
  *pnread = 0;
  *peos = 0;
  result = Curl_xfer_pause_send(data, 1);
  break;
  default:
    if (nread > blen) {
      Curl_failf(data, "read function returned funny value");
      *pnread = 0;
      *peos = 0;
      ctx->errored = 1;
      ctx->error_result = CURLE_READ_ERROR;
      result = CURLE_READ_ERROR;
      break;
    }
  ctx->read_len += nread;
  if (ctx->total_len >= 0)
    ctx->seen_eos = (ctx->read_len >= ctx->total_len);
  *pnread = nread;
  *peos = (_Bool)ctx->seen_eos;
  break;
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_in_read(len=%zu, total=%ld, read=%ld) -> %d, nread=%zu, eos=%d", blen, ctx->total_len, ctx->read_len, (int)result, *pnread, *peos);
  } while (0);
  return result;
}

c_fn static _Bool cr_in_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_in_ctx * ctx = reader->ctx;
  (void)data;
  return (_Bool)ctx->has_used_cb;
}

c_fn static curl_off_t cr_in_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_in_ctx * ctx = reader->ctx;
  (void)data;
  return ctx->total_len;
}

c_fn static CURLcode cr_in_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset) {
  struct cr_in_ctx * ctx = reader->ctx;
  int seekerr = 2;
  do {
  } while (0);
  if (ctx->read_len)
    return CURLE_READ_ERROR;
  if (data->set.seek_func) {
    struct Curl_mapi_guard guard;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_seek_func);
    seekerr = data->set.seek_func(data->set.seek_client, offset, 0);
    Curl_cbapi_leave(&guard);
  }
  if (seekerr != 0) {
    curl_off_t passed = 0;
    if (seekerr != 2) {
      Curl_failf(data, "Could not seek stream");
      return CURLE_READ_ERROR;
    }
    do {
      struct Curl_mapi_guard guard;
      char scratch[4096];
      size_t readthisamountnow = (offset - passed > (curl_off_t)(sizeof((scratch)))) ? (sizeof((scratch))) : curlx_sotouz(offset - passed);
      size_t actuallyread;
      Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_cr_in_resume_from);
      actuallyread = ctx->read_cb(scratch, 1, readthisamountnow, ctx->cb_user_data);
      Curl_cbapi_leave(&guard);
      passed += actuallyread;
      if ((actuallyread == 0) || (actuallyread > readthisamountnow)) {
        Curl_failf(data, "Could only read %ld bytes from the input", passed);
        return CURLE_READ_ERROR;
      }
    } while (passed < offset);
  }
  if (ctx->total_len > 0) {
    ctx->total_len -= offset;
    if (ctx->total_len <= 0) {
      Curl_failf(data, "File already completely uploaded");
      return CURLE_PARTIAL_FILE;
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode cr_in_rewind(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_in_ctx * ctx = reader->ctx;
  if (!ctx->has_used_cb)
    return CURLE_OK;
  if (data->set.seek_func) {
    struct Curl_mapi_guard guard;
    int err;
    Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_seek_func);
    err = data->set.seek_func(data->set.seek_client, 0, 0);
    Curl_cbapi_leave(&guard);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "cr_in, rewind via set.seek_func -> %d", err);
    } while (0);
    if (err) {
      Curl_failf(data, "seek callback returned error %d", err);
      return CURLE_SEND_FAIL_REWIND;
    }
  } else
    if (data->set.ioctl_func) {
      struct Curl_mapi_guard guard;
      curlioerr err;
      Curl_cbapi_enter(&guard, data, ((void *)0), CURL_CBAPI_FN_easy_ioctl_func);
      err = data->set.ioctl_func(data, CURLIOCMD_RESTARTREAD, data->set.ioctl_client);
      Curl_cbapi_leave(&guard);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
          Curl_trc_read(data, "cr_in, rewind via set.ioctl_func -> %d", (int)err);
      } while (0);
      if (err) {
        Curl_failf(data, "ioctl callback returned error %d", (int)err);
        return CURLE_SEND_FAIL_REWIND;
      }
    } else {
      if (data->state.fread_func == (curl_read_callback)fread) {
        int err = fseek(data->state.in, 0, 0);
        do {
          if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
            Curl_trc_read(data, "cr_in, rewind via fseek -> %d(%d)", (int)err, (int)(*__errno_location()));
        } while (0);
        if (err != -1)
          return CURLE_OK;
      }
      Curl_failf(data, "necessary data rewind was not possible");
      return CURLE_SEND_FAIL_REWIND;
    }
  return CURLE_OK;
}

c_fn static CURLcode cr_in_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode) {
  struct cr_in_ctx * ctx = reader->ctx;
  switch (opcode) {
  case CURL_CRCNTRL_REWIND:
    return cr_in_rewind(data, reader);
  case CURL_CRCNTRL_UNPAUSE:
    ctx->is_paused = 0;
  break;
  case CURL_CRCNTRL_CLEAR_EOS:
    ctx->seen_eos = 0;
  break;
  default:
    break;
  }
  return CURLE_OK;
}

c_fn static _Bool cr_in_is_paused(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_in_ctx * ctx = reader->ctx;
  (void)data;
  return (_Bool)ctx->is_paused;
}

c_global static const struct Curl_crtype cr_in = {
  "cr-in", cr_in_init, cr_in_read, Curl_creader_def_close, cr_in_needs_rewind, cr_in_total_length, cr_in_resume_from, cr_in_cntrl,
  cr_in_is_paused, Curl_creader_def_done, (sizeof(struct cr_in_ctx))
};

c_fn CURLcode Curl_creader_create(struct Curl_creader * * preader, struct Curl_easy * data, const struct Curl_crtype * crt, Curl_creader_phase phase) {
  struct Curl_creader * reader = ((void *)0);
  CURLcode result = CURLE_OUT_OF_MEMORY;
  void * p;
  do {
  } while (0);
  p = Curl_ccalloc(1, crt->creader_size);
  if (!p)
    goto out;
  reader = (struct Curl_creader *)p;
  reader->crt = crt;
  reader->ctx = p;
  reader->phase = phase;
  result = crt->do_init(data, reader);
  out:
  *preader = result ? ((void *)0) : reader;
  if (result)
    Curl_cfree(reader);
  return result;
}

c_fn void Curl_creader_free(struct Curl_easy * data, struct Curl_creader * reader) {
  if (reader) {
    reader->crt->do_close(data, reader);
    Curl_cfree(reader);
  }
}

c_struct cr_lc_ctx {
  struct Curl_creader super;
  struct bufq buf;
  curl_bit read_eos : 1;
  curl_bit eos : 1;
  curl_bit prev_cr : 1;
};

c_fn static CURLcode cr_lc_init(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_lc_ctx * ctx = reader->ctx;
  (void)data;
  Curl_bufq_init2(&ctx->buf, (16 * 1024), 1, (1 << 0));
  return CURLE_OK;
}

c_fn static void cr_lc_close(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_lc_ctx * ctx = reader->ctx;
  (void)data;
  Curl_bufq_free(&ctx->buf);
}

c_fn static CURLcode cr_lc_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  struct cr_lc_ctx * ctx = reader->ctx;
  CURLcode result;
  size_t nread;
  size_t i;
  size_t start;
  size_t n;
  _Bool eos;
  if (ctx->eos) {
    *pnread = 0;
    *peos = 1;
    return CURLE_OK;
  }
  if (Curl_bufq_is_empty(&ctx->buf)) {
    if (ctx->read_eos) {
      ctx->eos = 1;
      *pnread = 0;
      *peos = 1;
      return CURLE_OK;
    }
    result = Curl_creader_read(data, reader->next, buf, blen, &nread, &eos);
    if (result)
      return result;
    ctx->read_eos = eos;
    if (!nread || !memchr(buf, '\x0a', nread)) {
      if (nread)
        ctx->prev_cr = (buf[nread - 1] == '\x0d');
      if (ctx->read_eos)
        ctx->eos = 1;
      *pnread = nread;
      *peos = (_Bool)ctx->eos;
      goto out;
    }
    for (i = start = 0; i < nread; ++i) {
      if ((buf[i] != '\x0a') || ctx->prev_cr) {
        ctx->prev_cr = (buf[i] == '\x0d');
        continue;
      }
      ctx->prev_cr = 0;
      result = Curl_bufq_cwrite(&ctx->buf, buf + start, i - start, &n);
      if (!result)
        result = Curl_bufq_cwrite(&ctx->buf, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1), &n);
      if (result)
        return result;
      start = i + 1;
    }
    if (start < i) {
      result = Curl_bufq_cwrite(&ctx->buf, buf + start, i - start, &n);
      if (result)
        return result;
    }
  }
  do {
  } while (0);
  *peos = 0;
  result = Curl_bufq_cread(&ctx->buf, buf, blen, pnread);
  if (!result && ctx->read_eos && Curl_bufq_is_empty(&ctx->buf)) {
    ctx->eos = 1;
    *peos = 1;
  }
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_lc_read(len=%zu) -> %d, nread=%zu, eos=%d", blen, (int)result, *pnread, *peos);
  } while (0);
  return result;
}

c_fn static curl_off_t cr_lc_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return -1;
}

c_global static const struct Curl_crtype cr_lc = {
  "cr-lineconv", cr_lc_init, cr_lc_read, cr_lc_close, Curl_creader_def_needs_rewind, cr_lc_total_length, Curl_creader_def_resume_from, Curl_creader_def_cntrl,
  Curl_creader_def_is_paused, Curl_creader_def_done, (sizeof(struct cr_lc_ctx))
};

c_fn static CURLcode cr_lc_add(struct Curl_easy * data) {
  struct Curl_creader * reader = ((void *)0);
  CURLcode result;
  result = Curl_creader_create(&reader, data, &cr_lc, CURL_CR_CONTENT_ENCODE);
  if (!result)
    result = Curl_creader_add(data, reader);
  if (result && reader)
    Curl_creader_free(data, reader);
  return result;
}

c_fn static CURLcode do_init_reader_stack(struct Curl_easy * data, struct Curl_creader * r) {
  CURLcode result = CURLE_OK;
  curl_off_t clen;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  data->req.reader.stack = r;
  clen = r->crt->total_length(data, r);
  if (clen && (data->set.crlf || data->state.prefer_ascii)) {
    result = cr_lc_add(data);
    if (result) {
      cl_reset_reader(data);
      return result;
    }
  }
  return result;
}

c_fn CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len) {
  CURLcode result;
  struct Curl_creader * r;
  struct cr_in_ctx * ctx;
  result = Curl_creader_create(&r, data, &cr_in, CURL_CR_CLIENT);
  if (result || !r)
    goto out;
  ctx = r->ctx;
  ctx->total_len = len;
  cl_reset_reader(data);
  result = do_init_reader_stack(data, r);
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "add fread reader, len=%ld -> %d", len, (int)result);
  } while (0);
  return result;
}

c_fn CURLcode Curl_creader_add(struct Curl_easy * data, struct Curl_creader * reader) {
  CURLcode result;
  struct Curl_creader * * anchor = &data->req.reader.stack;
  if (!*anchor) {
    result = Curl_creader_set_fread(data, data->state.infilesize);
    if (result)
      return result;
  }
  while (*anchor && (*anchor)->phase < reader->phase)
    anchor = &(*anchor)->next;
  reader->next = *anchor;
  *anchor = reader;
  return CURLE_OK;
}

c_fn CURLcode Curl_creader_set(struct Curl_easy * data, struct Curl_creader * r) {
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  cl_reset_reader(data);
  return do_init_reader_stack(data, r);
}

c_fn CURLcode Curl_client_read(struct Curl_easy * data, char * buf, size_t blen, size_t * nread, _Bool * eos) {
  CURLcode result;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  *nread = 0;
  if (!data->req.reader.stack) {
    result = Curl_creader_set_fread(data, data->state.infilesize);
    if (result)
      return result;
    do {
    } while (0);
  }
  if (!data->req.reader_started) {
    Curl_rlimit_start(&data->progress.ul.rlimit, Curl_pgrs_now(data), -1);
    data->req.reader_started = 1;
  }
  if (Curl_rlimit_active(&data->progress.ul.rlimit) && !(data->conn->scheme->flags & (1 << 4))) {
    curl_off_t ul_avail = Curl_rlimit_avail(&data->progress.ul.rlimit, ((void *)0));
    if (ul_avail <= 0) {
      result = CURLE_OK;
      *eos = 0;
      goto out;
    }
    if (ul_avail < (curl_off_t)blen)
      blen = (size_t)ul_avail;
  }
  result = Curl_creader_read(data, data->req.reader.stack, buf, blen, nread, eos);
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "client_read(len=%zu) -> %d, nread=%zu, eos=%d", blen, (int)result, *nread, *eos);
  } while (0);
  return result;
}

c_fn _Bool Curl_creader_needs_rewind(struct Curl_easy * data) {
  struct Curl_creader * reader = data->req.reader.stack;
  while (reader) {
    if (reader->crt->needs_rewind(data, reader)) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
          Curl_trc_read(data, "client reader needs rewind before next request");
      } while (0);
      return 1;
    }
    reader = reader->next;
  }
  return 0;
}

c_fn static CURLcode cr_null_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  (void)data;
  (void)reader;
  (void)buf;
  (void)blen;
  *pnread = 0;
  *peos = 1;
  return CURLE_OK;
}

c_fn static curl_off_t cr_null_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  (void)data;
  (void)reader;
  return 0;
}

c_global static const struct Curl_crtype cr_null = {
  "cr-null", Curl_creader_def_init, cr_null_read, Curl_creader_def_close, Curl_creader_def_needs_rewind, cr_null_total_length, Curl_creader_def_resume_from, Curl_creader_def_cntrl,
  Curl_creader_def_is_paused, Curl_creader_def_done, (sizeof(struct Curl_creader))
};

c_fn CURLcode Curl_creader_set_null(struct Curl_easy * data) {
  struct Curl_creader * r;
  CURLcode result;
  result = Curl_creader_create(&r, data, &cr_null, CURL_CR_CLIENT);
  if (result)
    return result;
  cl_reset_reader(data);
  return do_init_reader_stack(data, r);
}

c_struct cr_buf_ctx {
  struct Curl_creader super;
  const char * buf;
  size_t blen;
  size_t index;
};

c_fn static CURLcode cr_buf_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  struct cr_buf_ctx * ctx = reader->ctx;
  size_t nread = ctx->blen - ctx->index;
  if (!nread || !ctx->buf) {
    *pnread = 0;
    *peos = 1;
  } else {
    if (nread > blen)
      nread = blen;
    memcpy(buf, ctx->buf + ctx->index, nread);
    *pnread = nread;
    ctx->index += nread;
    *peos = (ctx->index == ctx->blen);
  }
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_buf_read(len=%zu) -> 0, nread=%zu, eos=%d", blen, *pnread, *peos);
  } while (0);
  return CURLE_OK;
}

c_fn static _Bool cr_buf_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_buf_ctx * ctx = reader->ctx;
  (void)data;
  return ctx->index > 0;
}

c_fn static CURLcode cr_buf_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode) {
  struct cr_buf_ctx * ctx = reader->ctx;
  (void)data;
  switch (opcode) {
  case CURL_CRCNTRL_REWIND:
    ctx->index = 0;
  break;
  default:
    break;
  }
  return CURLE_OK;
}

c_fn static curl_off_t cr_buf_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_buf_ctx * ctx = reader->ctx;
  (void)data;
  return (curl_off_t)ctx->blen;
}

c_fn static CURLcode cr_buf_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset) {
  struct cr_buf_ctx * ctx = reader->ctx;
  size_t boffset;
  (void)data;
  do {
  } while (0);
  if (ctx->index)
    return CURLE_READ_ERROR;
  boffset = curlx_sotouz_range(offset, 0, (18446744073709551615UL));
  if (!boffset)
    return CURLE_OK;
  if (boffset > ctx->blen)
    return CURLE_READ_ERROR;
  ctx->buf += boffset;
  ctx->blen -= boffset;
  return CURLE_OK;
}

c_global static const struct Curl_crtype cr_buf = {
  "cr-buf", Curl_creader_def_init, cr_buf_read, Curl_creader_def_close, cr_buf_needs_rewind, cr_buf_total_length, cr_buf_resume_from, cr_buf_cntrl,
  Curl_creader_def_is_paused, Curl_creader_def_done, (sizeof(struct cr_buf_ctx))
};

c_fn CURLcode Curl_creader_set_buf(struct Curl_easy * data, const char * buf, size_t blen) {
  CURLcode result;
  struct Curl_creader * r;
  struct cr_buf_ctx * ctx;
  result = Curl_creader_create(&r, data, &cr_buf, CURL_CR_CLIENT);
  if (result)
    goto out;
  ctx = r->ctx;
  ctx->buf = buf;
  ctx->blen = blen;
  ctx->index = 0;
  cl_reset_reader(data);
  result = do_init_reader_stack(data, r);
  out:
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "add buf reader, len=%zu -> %d", blen, (int)result);
  } while (0);
  return result;
}

c_fn curl_off_t Curl_creader_total_length(struct Curl_easy * data) {
  struct Curl_creader * r = data->req.reader.stack;
  return r ? r->crt->total_length(data, r) : -1;
}

c_fn curl_off_t Curl_creader_client_length(struct Curl_easy * data) {
  struct Curl_creader * r = data->req.reader.stack;
  while (r && r->phase != CURL_CR_CLIENT)
    r = r->next;
  return r ? r->crt->total_length(data, r) : -1;
}

c_fn CURLcode Curl_creader_unpause(struct Curl_easy * data) {
  struct Curl_creader * reader = data->req.reader.stack;
  CURLcode result = CURLE_OK;
  while (reader) {
    result = reader->crt->cntrl(data, reader, CURL_CRCNTRL_UNPAUSE);
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "unpausing %s -> %d", reader->crt->name, (int)result);
    } while (0);
    if (result)
      break;
    reader = reader->next;
  }
  return result;
}

c_fn _Bool Curl_creader_is_paused(struct Curl_easy * data) {
  struct Curl_creader * reader = data->req.reader.stack;
  while (reader) {
    if (reader->crt->is_paused(data, reader))
      return 1;
    reader = reader->next;
  }
  return 0;
}

c_fn void Curl_creader_done(struct Curl_easy * data, int premature) {
  struct Curl_creader * reader = data->req.reader.stack;
  while (reader) {
    reader->crt->done(data, reader, premature);
    reader = reader->next;
  }
}

c_fn struct Curl_creader * Curl_creader_get_by_type(struct Curl_easy * data, const struct Curl_crtype * crt) {
  struct Curl_creader * r;
  for (r = data->req.reader.stack; r; r = r->next) {
    if (r->crt == crt)
      return r;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Curl.Lib.Sendf
