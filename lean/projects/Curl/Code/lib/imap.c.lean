import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Imap

open C99

c_tu_begin sourceTU "lib/imap.c"

c_include "stdarg.h"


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

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_proto int curlx_sltosi(long slnum);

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

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "CURLcode curl_mime_headers(curl_mimepart *, struct curl_slist *, int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_headers(curl_mimepart * part, struct curl_slist * headers, int take_ownership);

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

c_typedef enum { CURLUE_OK, CURLUE_BAD_HANDLE, CURLUE_BAD_PARTPOINTER, CURLUE_MALFORMED_INPUT, CURLUE_BAD_PORT_NUMBER, CURLUE_UNSUPPORTED_SCHEME, CURLUE_URLDECODE, CURLUE_OUT_OF_MEMORY, CURLUE_USER_NOT_ALLOWED, CURLUE_UNKNOWN_PART, CURLUE_NO_SCHEME, CURLUE_NO_USER, CURLUE_NO_PASSWORD, CURLUE_NO_OPTIONS, CURLUE_NO_HOST, CURLUE_NO_PORT, CURLUE_NO_QUERY, CURLUE_NO_FRAGMENT, CURLUE_NO_ZONEID, CURLUE_BAD_FILE_URL, CURLUE_BAD_FRAGMENT, CURLUE_BAD_HOSTNAME, CURLUE_BAD_IPV6, CURLUE_BAD_LOGIN, CURLUE_BAD_PASSWORD, CURLUE_BAD_PATH, CURLUE_BAD_QUERY, CURLUE_BAD_SCHEME, CURLUE_BAD_SLASHES, CURLUE_BAD_USER, CURLUE_LACKS_IDN, CURLUE_TOO_LARGE, CURLUE_BACKSLASH, CURLUE_LAST } CURLUcode;

c_typedef enum { CURLUPART_URL, CURLUPART_SCHEME, CURLUPART_USER, CURLUPART_PASSWORD, CURLUPART_OPTIONS, CURLUPART_HOST, CURLUPART_PORT, CURLUPART_PATH, CURLUPART_QUERY, CURLUPART_FRAGMENT, CURLUPART_ZONEID } CURLUPart;

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

c_pp "CURLUcode curl_url_get(const CURLU *, CURLUPart, char **, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_get(const CURLU * u, CURLUPart what, char * * part, unsigned int flags);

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

c_proto void curlx_strzero(void * buf);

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

c_proto _Bool Curl_conn_is_connected(struct connectdata * conn);

c_proto _Bool Curl_conn_is_ssl(struct connectdata * conn);

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto void Curl_bufref_set(struct bufref * br, const void * ptr, size_t len, void (*dtor)(void *));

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

c_proto CURLcode curlx_dyn_add(struct dynbuf * s, const char * str);

c_proto void curlx_dyn_reset(struct dynbuf * s);

c_proto CURLcode curlx_dyn_tail(struct dynbuf * s, size_t trail);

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

c_enum mimestrategy { MIMESTRATEGY_MAIL, MIMESTRATEGY_FORM, MIMESTRATEGY_LAST };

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

c_proto CURLcode Curl_mime_add_header(struct curl_slist * * slp, const char * fmt, ...);

c_proto CURLcode Curl_mime_prepare_headers(struct Curl_easy * data, struct curl_mimepart * part, const char * contenttype, const char * disposition, enum mimestrategy strategy);

c_proto CURLcode Curl_creader_set_mime(struct Curl_easy * data, curl_mimepart * part);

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

c_global extern const struct Curl_scheme Curl_scheme_imaps;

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

c_global extern const struct Curl_protocol Curl_protocol_imap;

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

c_proto curl_off_t Curl_creader_total_length(struct Curl_easy * data);

c_proto CURLcode Curl_creader_set_fread(struct Curl_easy * data, curl_off_t len);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsSetDownloadSize(struct Curl_easy * data, curl_off_t size);

c_proto void Curl_pgrsSetUploadSize(struct Curl_easy * data, curl_off_t size);

c_proto void Curl_pgrsReset(struct Curl_easy * data);

c_proto char * Curl_checkheaders(const struct Curl_easy * data, const char * thisheader, const size_t thislen);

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

c_proto CURLcode Curl_pp_statemach(struct Curl_easy * data, struct pingpong * pp, _Bool block);

c_proto void Curl_pp_init(struct pingpong * pp, const struct curltime * pnow);

c_proto CURLcode Curl_pp_sendf(struct Curl_easy * data, struct pingpong * pp, const char * fmt, ...);

c_proto CURLcode Curl_pp_vsendf(struct Curl_easy * data, struct pingpong * pp, const char * prefix, const char * fmt, va_list args);

c_proto CURLcode Curl_pp_readresp(struct Curl_easy * data, struct pingpong * pp, int * code, size_t * size);

c_proto _Bool Curl_pp_needs_flush(struct Curl_easy * data, struct pingpong * pp);

c_proto CURLcode Curl_pp_flushsend(struct Curl_easy * data, struct pingpong * pp);

c_proto CURLcode Curl_pp_disconnect(struct pingpong * pp);

c_proto CURLcode Curl_pp_pollset(struct Curl_easy * data, struct pingpong * pp, struct easy_pollset * ps);

c_proto _Bool Curl_pp_moredata(struct pingpong * pp);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto CURLcode Curl_ssl_cfilter_add(struct Curl_easy * data, struct Curl_peer * origin, struct Curl_cfchain * chain);

c_proto void Curl_conncontrol(struct connectdata * conn, int ctrl);

c_proto CURLcode Curl_conn_connect(struct Curl_easy * data, _Bool blocking, _Bool * done);

c_proto struct Curl_peer * Curl_conn_get_origin(struct connectdata * conn);

c_struct easy_pollset {
  curl_socket_t * sockets;
  unsigned char * actions;
  unsigned int n;
  unsigned int count;
  curl_socket_t def_sockets[2];
  unsigned char def_actions[2];
};

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_meta_set(struct Curl_easy * data, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_meta_get(struct Curl_easy * data, const char * key);

c_proto CURLcode Curl_conn_meta_set(struct connectdata * conn, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void * Curl_conn_meta_get(struct connectdata * conn, const char * key);

c_typedef enum { SASL_STOP, SASL_PLAIN, SASL_LOGIN, SASL_LOGIN_PASSWD, SASL_EXTERNAL, SASL_CRAMMD5, SASL_DIGESTMD5, SASL_DIGESTMD5_RESP, SASL_GSSAPI, SASL_GSSAPI_TOKEN, SASL_GSSAPI_NO_DATA, SASL_OAUTH2, SASL_OAUTH2_RESP, SASL_GSASL, SASL_CANCEL, SASL_FINAL } saslstate;

c_typedef enum { SASL_IDLE, SASL_INPROGRESS, SASL_DONE } saslprogress;

c_struct SASLproto {
  const char * service;
  CURLcode (*sendauth)(struct Curl_easy *, const char *, const struct bufref *);
  CURLcode (*contauth)(struct Curl_easy *, const char *, const struct bufref *);
  CURLcode (*cancelauth)(struct Curl_easy *, const char *);
  CURLcode (*getmessage)(struct Curl_easy *, struct bufref *);
  size_t maxirlen;
  int contcode;
  int finalcode;
  unsigned short defmechs;
  unsigned short flags;
};

c_struct SASL {
  const struct SASLproto * params;
  saslstate state;
  const char * curmech;
  unsigned short authmechs;
  unsigned short prefmech;
  unsigned short authused;
  curl_bit resetprefs : 1;
  curl_bit mutual_auth : 1;
  curl_bit force_ir : 1;
};

c_proto unsigned short Curl_sasl_decode_mech(const char * ptr, size_t maxlen, size_t * len);

c_proto CURLcode Curl_sasl_parse_url_auth_option(struct SASL * sasl, const char * value, size_t len);

c_proto void Curl_sasl_init(struct SASL * sasl, struct Curl_easy * data, const struct SASLproto * params);

c_proto _Bool Curl_sasl_can_authenticate(struct SASL * sasl, struct Curl_easy * data);

c_proto CURLcode Curl_sasl_start(struct SASL * sasl, struct Curl_easy * data, _Bool force_ir, saslprogress * progress);

c_proto CURLcode Curl_sasl_continue(struct SASL * sasl, struct Curl_easy * data, int code, saslprogress * progress);

c_proto CURLcode Curl_sasl_is_blocked(struct SASL * sasl, struct Curl_easy * data);

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_typedef enum { IMAP_STOP, IMAP_SERVERGREET, IMAP_CAPABILITY, IMAP_STARTTLS, IMAP_UPGRADETLS, IMAP_AUTHENTICATE, IMAP_LOGIN, IMAP_LIST, IMAP_SELECT, IMAP_FETCH, IMAP_FETCH_FINAL, IMAP_APPEND, IMAP_APPEND_FINAL, IMAP_SEARCH, IMAP_LOGOUT, IMAP_LAST } imapstate;

c_struct imap_conn {
  struct pingpong pp;
  struct SASL sasl;
  char * mailbox;
  imapstate state;
  unsigned int mb_uidvalidity;
  char resptag[5];
  unsigned char preftype;
  unsigned char cmdid;
  curl_bit ssldone : 1;
  curl_bit preauth : 1;
  curl_bit tls_supported : 1;
  curl_bit login_disabled : 1;
  curl_bit ir_supported : 1;
  curl_bit mb_uidvalidity_set : 1;
};

c_struct IMAP {
  curl_pp_transfer transfer;
  char * mailbox;
  char * uid;
  char * mindex;
  char * section;
  char * partial;
  char * query;
  char * custom;
  char * custom_params;
  unsigned int uidvalidity;
  curl_bit uidvalidity_set : 1;
};

c_struct ulbits {
  int bit;
  const char * flag;
};

c_proto static CURLcode imap_sendf(struct Curl_easy * data, struct imap_conn * imapc, const char * fmt, ...);

c_fn static CURLcode imap_sendf(struct Curl_easy * data, struct imap_conn * imapc, const char * fmt, ...) {
  CURLcode result = CURLE_OK;
  va_list ap;
  do {
  } while (0);
  curl_msnprintf(imapc->resptag, (sizeof((imapc->resptag))), "%c%03d", 'A' + curlx_sltosi((long)(data->conn->connection_id % 26)), ++imapc->cmdid);
  __builtin_va_start(ap, fmt);
  result = Curl_pp_vsendf(data, &imapc->pp, imapc->resptag, fmt, ap);
  __builtin_va_end(ap);
  return result;
}

c_fn static char * imap_atom(const char * str, _Bool escape_only) {
  struct dynbuf line;
  size_t nclean;
  size_t len;
  if (!str)
    return ((void *)0);
  len = strlen(str);
  nclean = strcspn(str, "() {%*]\\\"");
  if (len == nclean)
    return Curl_cstrdup(str);
  curlx_dyn_init(&line, 2000);
  if (!escape_only && curlx_dyn_addn(&line, "\"", 1))
    return ((void *)0);
  while (*str) {
    if ((*str == '\x5c' || *str == '"') && curlx_dyn_addn(&line, "\\", 1))
      return ((void *)0);
    if (curlx_dyn_addn(&line, str, 1))
      return ((void *)0);
    str++;
  }
  if (!escape_only && curlx_dyn_addn(&line, "\"", 1))
    return ((void *)0);
  return curlx_dyn_ptr(&line);
}

c_fn static const char * imap_find_literal(const char * line, size_t len) {
  const char * end = line + len;
  _Bool in_quote = 0;
  while (line < end) {
    if (in_quote) {
      if (*line == '\x5c' && (line + 1) < end) {
        line += 2;
        continue;
      }
      if (*line == '"')
        in_quote = 0;
    } else {
      if (*line == '"')
        in_quote = 1;
      else
        if (*line == '{')
          return line;
    }
    line++;
  }
  return ((void *)0);
}

c_fn static _Bool imap_matchresp(const char * line, size_t len, const char * cmd) {
  const char * end = line + len;
  size_t cmd_len = strlen(cmd);
  if (len < 2)
    return 0;
  line += 2;
  if (line < end && (((*line) >= '0') && ((*line) <= '9'))) {
    do
      line++;
    while (line < end && (((*line) >= '0') && ((*line) <= '9')));
    if (line == end || *line != ' ')
      return 0;
    line++;
  }
  if ((size_t)(end - line) > cmd_len && curl_strnequal(line, cmd, cmd_len) && (line[cmd_len] == ' ' || (size_t)(end - line) - cmd_len == 2))
    return 1;
  return 0;
}

c_fn static _Bool imap_endofresp(struct Curl_easy * data, struct connectdata * conn, const char * line, size_t len, int * resp) {
  struct imap_conn * imapc = Curl_conn_meta_get(conn, "meta:proto:imap:conn");
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  const char * id;
  size_t id_len;
  do {
  } while (0);
  do {
  } while (0);
  if (!imapc || !imap)
    return 0;
  id = imapc->resptag;
  id_len = strlen(id);
  if (len >= id_len + 1 && !memcmp(id, line, id_len) && line[id_len] == ' ') {
    line += id_len + 1;
    len -= id_len + 1;
    if (len >= 2 && !memcmp(line, "OK", 2))
      *resp = 1;
    else
      if (len >= 7 && !memcmp(line, "PREAUTH", 7))
        *resp = 3;
      else
        *resp = 2;
    return 1;
  }
  if (len >= 2 && !memcmp("* ", line, 2)) {
    switch (imapc->state) {
    case IMAP_CAPABILITY:
      if (!imap_matchresp(line, len, "CAPABILITY"))
        return 0;
    break;
    case IMAP_LIST:
      if ((!imap->custom && !imap_matchresp(line, len, "LIST")) || (imap->custom && !imap_matchresp(line, len, imap->custom) && (!curl_strequal(imap->custom, "STORE") || !imap_matchresp(line, len, "FETCH")) && !curl_strequal(imap->custom, "SELECT") && !curl_strequal(imap->custom, "EXAMINE") && !curl_strequal(imap->custom, "SEARCH") && !curl_strequal(imap->custom, "EXPUNGE") && !curl_strequal(imap->custom, "LSUB") && !curl_strequal(imap->custom, "UID") && !curl_strequal(imap->custom, "GETQUOTAROOT") && !curl_strequal(imap->custom, "NOOP")))
        return 0;
    break;
    case IMAP_SELECT:
      break;
    case IMAP_FETCH:
      if (!imap_matchresp(line, len, "FETCH"))
        return 0;
    break;
    case IMAP_SEARCH:
      if (!imap_matchresp(line, len, "SEARCH"))
        return 0;
    break;
    default:
      return 0;
    }
    *resp = '*';
    return 1;
  }
  if (!imap->custom && ((len == 3 && line[0] == '+') || (len >= 2 && !memcmp("+ ", line, 2)))) {
    switch (imapc->state) {
    case IMAP_AUTHENTICATE:
    case IMAP_APPEND:
      *resp = '+';
    break;
    default:
      Curl_failf(data, "Unexpected continuation response");
    *resp = -1;
    break;
    }
    return 1;
  }
  if (imapc->state == IMAP_FETCH_FINAL && imap_find_literal(line, len)) {
    Curl_failf(data, "Multiple literals in FETCH response, only the first can be downloaded");
    *resp = -1;
    return 1;
  }
  return 0;
}

c_fn static CURLcode imap_get_message(struct Curl_easy * data, struct bufref * out) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  char * message;
  size_t len;
  if (!imapc)
    return CURLE_FAILED_INIT;
  message = curlx_dyn_ptr(&imapc->pp.recvbuf);
  len = imapc->pp.nfinal;
  if (len > 2) {
    len -= 2;
    for (message += 2; (((*message) == ' ') || ((*message) == '\x09')); message++, len.-)
      ;
    while (len.-)
      if (!(((message[len]) == '\x0a') || (message[len]) == '\x0d') && !(((message[len]) == ' ') || ((message[len]) == '\x09')))
        break;
    message[++len] = '\x00';
    Curl_bufref_set(out, message, len, ((void *)0));
  } else
    Curl_bufref_set(out, "", 0, ((void *)0));
  return CURLE_OK;
}

c_fn static void imap_state(struct Curl_easy * data, struct imap_conn * imapc, imapstate newstate) {
  (void)data;
  imapc->state = newstate;
}

c_fn static CURLcode imap_perform_capability(struct Curl_easy * data, struct imap_conn * imapc) {
  CURLcode result = CURLE_OK;
  imapc->sasl.authmechs = 0;
  imapc->sasl.authused = 0;
  imapc->tls_supported = 0;
  result = imap_sendf(data, imapc, "CAPABILITY");
  if (!result)
    imap_state(data, imapc, IMAP_CAPABILITY);
  return result;
}

c_fn static CURLcode imap_perform_starttls(struct Curl_easy * data, struct imap_conn * imapc) {
  CURLcode result = imap_sendf(data, imapc, "STARTTLS");
  if (!result)
    imap_state(data, imapc, IMAP_STARTTLS);
  return result;
}

c_fn static CURLcode imap_perform_upgrade_tls(struct Curl_easy * data, struct imap_conn * imapc, struct connectdata * conn) {
  CURLcode result;
  _Bool ssldone = 0;
  if (!Curl_conn_is_ssl(conn)) {
    result = Curl_ssl_cfilter_add(data, Curl_conn_get_origin(conn), &conn->chain);
    if (result)
      goto out;
    conn->scheme = &Curl_scheme_imaps;
  }
  do {
  } while (0);
  result = Curl_conn_connect(data, 0, &ssldone);
  do {
  } while (0);
  if (!result && ssldone) {
    imapc->ssldone = ssldone;
    result = imap_perform_capability(data, imapc);
  }
  out:
  return result;
}

c_fn static CURLcode imap_perform_login(struct Curl_easy * data, struct imap_conn * imapc, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  char * user;
  char * passwd;
  if (!conn->creds) {
    imap_state(data, imapc, IMAP_STOP);
    return result;
  }
  user = imap_atom(((conn->creds) ? (conn->creds)->user : ""), 0);
  passwd = imap_atom(((conn->creds) ? (conn->creds)->passwd : ""), 0);
  result = imap_sendf(data, imapc, "LOGIN %s %s", user ? user : "", passwd ? passwd : "");
  Curl_cfree(user);
  curlx_strzero(passwd);
  Curl_cfree(passwd);
  if (!result)
    imap_state(data, imapc, IMAP_LOGIN);
  return result;
}

c_fn static CURLcode imap_perform_authenticate(struct Curl_easy * data, const char * mech, const struct bufref * initresp) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  CURLcode result = CURLE_OK;
  const char * ir = Curl_bufref_ptr(initresp);
  if (!imapc)
    return CURLE_FAILED_INIT;
  if (ir) {
    result = imap_sendf(data, imapc, "AUTHENTICATE %s %s", mech, *ir ? ir : "=");
  } else {
    result = imap_sendf(data, imapc, "AUTHENTICATE %s", mech);
  }
  return result;
}

c_fn static CURLcode imap_continue_authenticate(struct Curl_easy * data, const char * mech, const struct bufref * resp) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  (void)mech;
  if (!imapc)
    return CURLE_FAILED_INIT;
  return Curl_pp_sendf(data, &imapc->pp, "%s", Curl_bufref_ptr(resp));
}

c_fn static CURLcode imap_cancel_authenticate(struct Curl_easy * data, const char * mech) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  (void)mech;
  if (!imapc)
    return CURLE_FAILED_INIT;
  return Curl_pp_sendf(data, &imapc->pp, "*");
}

c_fn static CURLcode imap_perform_authentication(struct Curl_easy * data, struct imap_conn * imapc) {
  CURLcode result = CURLE_OK;
  saslprogress progress;
  if (imapc->preauth || !Curl_sasl_can_authenticate(&imapc->sasl, data)) {
    imap_state(data, imapc, IMAP_STOP);
    return result;
  }
  result = Curl_sasl_start(&imapc->sasl, data, (_Bool)imapc->ir_supported, &progress);
  if (!result) {
    if (progress == SASL_INPROGRESS)
      imap_state(data, imapc, IMAP_AUTHENTICATE);
    else
      if (!imapc->login_disabled && (imapc->preftype & (1 << 0)))
        result = imap_perform_login(data, imapc, data->conn);
      else
        result = Curl_sasl_is_blocked(&imapc->sasl, data);
  }
  return result;
}

c_fn static CURLcode imap_perform_list(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  if (imap->custom)
    result = imap_sendf(data, imapc, "%s%s", imap->custom, imap->custom_params ? imap->custom_params : "");
  else {
    char * mailbox = imap->mailbox ? imap_atom(imap->mailbox, 1) : Curl_cstrdup("");
    if (!mailbox)
      return CURLE_OUT_OF_MEMORY;
    result = imap_sendf(data, imapc, "LIST \"%s\" *", mailbox);
    Curl_cfree(mailbox);
  }
  if (!result)
    imap_state(data, imapc, IMAP_LIST);
  return result;
}

c_fn static CURLcode imap_perform_select(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  char * mailbox;
  do {
    Curl_cfree(imapc->mailbox);
    (imapc->mailbox) = ((void *)0);
  } while (0);
  imapc->mb_uidvalidity_set = 0;
  if (!imap->mailbox) {
    Curl_failf(data, "Cannot SELECT without a mailbox.");
    return CURLE_URL_MALFORMAT;
  }
  mailbox = imap_atom(imap->mailbox, 0);
  if (!mailbox)
    return CURLE_OUT_OF_MEMORY;
  result = imap_sendf(data, imapc, "SELECT %s", mailbox);
  Curl_cfree(mailbox);
  if (!result)
    imap_state(data, imapc, IMAP_SELECT);
  return result;
}

c_fn static CURLcode imap_perform_fetch(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  if (imap->uid) {
    if (imap->partial)
      result = imap_sendf(data, imapc, "UID FETCH %s BODY[%s]<%s>", imap->uid, imap->section ? imap->section : "", imap->partial);
    else
      result = imap_sendf(data, imapc, "UID FETCH %s BODY[%s]", imap->uid, imap->section ? imap->section : "");
  } else
    if (imap->mindex) {
      if (imap->partial)
        result = imap_sendf(data, imapc, "FETCH %s BODY[%s]<%s>", imap->mindex, imap->section ? imap->section : "", imap->partial);
      else
        result = imap_sendf(data, imapc, "FETCH %s BODY[%s]", imap->mindex, imap->section ? imap->section : "");
    } else {
      Curl_failf(data, "Cannot FETCH without a UID.");
      return CURLE_URL_MALFORMAT;
    }
  if (!result)
    imap_state(data, imapc, IMAP_FETCH);
  return result;
}

c_fn static CURLcode imap_perform_append(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  char * mailbox;
  struct dynbuf flags;
  if (!imap->mailbox) {
    Curl_failf(data, "Cannot APPEND without a mailbox.");
    return CURLE_URL_MALFORMAT;
  }
  if (((data)->set.a.mimepostp && ((data)->set.a.mimepostp->kind != MIMEKIND_NONE))) {
    curl_mimepart * postp = data->set.a.mimepostp;
    postp->flags &= ~(unsigned int)(1 << 1);
    curl_mime_headers(postp, data->set.headers, 0);
    result = Curl_mime_prepare_headers(data, postp, ((void *)0), ((void *)0), MIMESTRATEGY_MAIL);
    if (!result && !Curl_checkheaders(data, "Mime-Version", ((sizeof(("Mime-Version"))) - 1)))
      result = Curl_mime_add_header(&postp->curlheaders, "Mime-Version: 1.0");
    if (!result)
      result = Curl_creader_set_mime(data, postp);
    if (result)
      return result;
  } else {
    result = Curl_creader_set_fread(data, data->state.infilesize);
    if (result)
      return result;
  }
  data->state.infilesize = Curl_creader_total_length(data);
  if (data->state.infilesize < 0) {
    if (data->set.crlf)
      Curl_failf(data, "Cannot APPEND with CRLF conversion making size unknown");
    else
      Curl_failf(data, "Cannot APPEND with unknown input file size");
    return CURLE_UPLOAD_FAILED;
  }
  mailbox = imap_atom(imap->mailbox, 0);
  if (!mailbox)
    return CURLE_OUT_OF_MEMORY;
  curlx_dyn_init(&flags, 100);
  if (data->set.upload_flags) {
    int i;
    struct ulbits ulflag[6] = { { (1L << 0), "Answered" }, { (1L << 1), "Deleted" }, { (1L << 2), "Draft" }, { (1L << 3), "Flagged" }, { (1L << 4), "Seen" }, { 0, ((void *)0) } };
    result = CURLE_OUT_OF_MEMORY;
    if (curlx_dyn_add(&flags, " (")) {
      goto cleanup;
    }
    for (i = 0; ulflag[i].bit; i++) {
      if (data->set.upload_flags & ulflag[i].bit && ((curlx_dyn_len(&flags) > 2 && curlx_dyn_add(&flags, " ")) || curlx_dyn_add(&flags, "\\") || curlx_dyn_add(&flags, ulflag[i].flag)))
        goto cleanup;
    }
    if (curlx_dyn_add(&flags, ")"))
      goto cleanup;
  } else
    if (curlx_dyn_add(&flags, ""))
      goto cleanup;
  result = imap_sendf(data, imapc, "APPEND %s%s {%ld}", mailbox, curlx_dyn_ptr(&flags), data->state.infilesize);
  cleanup:
  curlx_dyn_free(&flags);
  Curl_cfree(mailbox);
  if (!result)
    imap_state(data, imapc, IMAP_APPEND);
  return result;
}

c_fn static CURLcode imap_perform_search(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  if (!imap->query) {
    Curl_failf(data, "Cannot SEARCH without a query string.");
    return CURLE_URL_MALFORMAT;
  }
  result = imap_sendf(data, imapc, "SEARCH %s", imap->query);
  if (!result)
    imap_state(data, imapc, IMAP_SEARCH);
  return result;
}

c_fn static CURLcode imap_perform_logout(struct Curl_easy * data, struct imap_conn * imapc) {
  CURLcode result = imap_sendf(data, imapc, "LOGOUT");
  if (!result)
    imap_state(data, imapc, IMAP_LOGOUT);
  return result;
}

c_fn static CURLcode imap_state_servergreet_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  (void)instate;
  if (imapcode == 3) {
    imapc->preauth = 1;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "PREAUTH connection, already authenticated");
    } while (0);
  } else
    if (imapcode != 1) {
      Curl_failf(data, "Got unexpected imap-server response");
      return CURLE_WEIRD_SERVER_REPLY;
    }
  return imap_perform_capability(data, imapc);
}

c_fn static CURLcode imap_state_capability_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  const char * line = curlx_dyn_ptr(&imapc->pp.recvbuf);
  (void)instate;
  if (imapcode == '*') {
    line += 2;
    for (; ; ) {
      size_t wordlen;
      while (*line && ((((*line) == ' ') || ((*line) == '\x09')) || (((*line) == '\x0a') || (*line) == '\x0d')))
        line++;
      if (!*line)
        break;
      for (wordlen = 0; line[wordlen] && !(((line[wordlen]) == ' ') || ((line[wordlen]) == '\x09')) && !(((line[wordlen]) == '\x0a') || (line[wordlen]) == '\x0d'); )
        wordlen++;
      if (wordlen == 8 && curl_strnequal(line, "STARTTLS", 8))
        imapc->tls_supported = 1;
      else
        if (wordlen == 13 && curl_strnequal(line, "LOGINDISABLED", 13))
          imapc->login_disabled = 1;
        else
          if (wordlen == 7 && curl_strnequal(line, "SASL-IR", 7))
            imapc->ir_supported = 1;
          else
            if (wordlen > 5 && curl_strnequal(line, "AUTH=", 5)) {
              size_t llen;
              unsigned short mechbit;
              line += 5;
              wordlen -= 5;
              mechbit = Curl_sasl_decode_mech(line, wordlen, &llen);
              if (mechbit && llen == wordlen)
                imapc->sasl.authmechs |= mechbit;
            }
      line += wordlen;
    }
  } else
    if (data->set.use_ssl && !Curl_conn_is_ssl(data->conn)) {
      if (imapcode == 1 && imapc->tls_supported && !imapc->preauth) {
        result = imap_perform_starttls(data, imapc);
      } else
        if (data->set.use_ssl <= 1L)
          result = imap_perform_authentication(data, imapc);
        else {
          Curl_failf(data, "STARTTLS not available.");
          result = CURLE_USE_SSL_FAILED;
        }
    } else
      result = imap_perform_authentication(data, imapc);
  return result;
}

c_fn static CURLcode imap_state_starttls_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapc->pp.overflow)
    return CURLE_WEIRD_SERVER_REPLY;
  if (imapcode != 1) {
    if (data->set.use_ssl != 1L) {
      Curl_failf(data, "STARTTLS denied");
      result = CURLE_USE_SSL_FAILED;
    } else
      result = imap_perform_authentication(data, imapc);
  } else
    imap_state(data, imapc, IMAP_UPGRADETLS);
  return result;
}

c_fn static CURLcode imap_state_auth_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  saslprogress progress;
  (void)instate;
  result = Curl_sasl_continue(&imapc->sasl, data, imapcode, &progress);
  if (!result)
    switch (progress) {
    case SASL_DONE:
      imap_state(data, imapc, IMAP_STOP);
    break;
    case SASL_IDLE:
      if (!imapc->login_disabled && (imapc->preftype & (1 << 0)))
        result = imap_perform_login(data, imapc, data->conn);
      else {
        Curl_failf(data, "Authentication cancelled");
        result = CURLE_LOGIN_DENIED;
      }
    break;
    default:
      break;
    }
  return result;
}

c_fn static CURLcode imap_state_login_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapcode != 1) {
    Curl_failf(data, "Access denied. %c", imapcode);
    result = CURLE_LOGIN_DENIED;
  } else
    imap_state(data, imapc, IMAP_STOP);
  return result;
}

c_fn static _Bool is_custom_fetch_listing_match(const char * params) {
  if (*params++ != ' ')
    return 0;
  while ((((*params) >= '0') && ((*params) <= '9'))) {
    params++;
    if (*params == 0)
      return 0;
  }
  if (*params == ':')
    return 1;
  if (*params == ',')
    return 1;
  return 0;
}

c_fn static _Bool is_custom_fetch_listing(struct IMAP * imap) {
  if (!imap->custom)
    return 0;
  else
    if (curl_strequal(imap->custom, "FETCH") && imap->custom_params) {
      const char * p = imap->custom_params;
      return is_custom_fetch_listing_match(p);
    } else
      if (curl_strequal(imap->custom, "UID") && imap->custom_params && curl_strnequal(imap->custom_params, " FETCH ", 7)) {
        const char * p = imap->custom_params + 6;
        return is_custom_fetch_listing_match(p);
      }
  return 0;
}

c_fn static CURLcode imap_state_listsearch_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  const char * line = curlx_dyn_ptr(&imapc->pp.recvbuf);
  size_t len = imapc->pp.nfinal;
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  do {
  } while (0);
  if (!imap)
    return CURLE_FAILED_INIT;
  (void)instate;
  if (imapcode == '*' && is_custom_fetch_listing(imap)) {
  } else
    if (imapcode == '*') {
      const char * cr = (const void *)(memchr(line, '\x0d', len));
      size_t line_len = cr ? (size_t)(cr - line) : len;
      const char * ptr = imap_find_literal(line, line_len);
      if (ptr) {
        curl_off_t size = 0;
        _Bool parsed = 0;
        ptr++;
        if (!curlx_str_number(&ptr, &size, 9223372036854775807L) && !curlx_str_single(&ptr, '}'))
          parsed = 1;
        if (parsed) {
          struct pingpong * pp = &imapc->pp;
          size_t buffer_len = curlx_dyn_len(&pp->recvbuf);
          size_t after_header = buffer_len - pp->nfinal;
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "Found %ld bytes to download", size);
          } while (0);
          result = Curl_client_write(data, (1 << 0), line, len);
          if (result)
            return result;
          if (after_header > 0) {
            size_t chunk = after_header;
            curlx_dyn_tail(&pp->recvbuf, chunk);
            pp->nfinal = 0;
            if ((curl_off_t)chunk > size)
              chunk = (size_t)size;
            if (chunk) {
              result = Curl_client_write(data, (1 << 0), curlx_dyn_ptr(&pp->recvbuf), chunk);
              if (result)
                return result;
            }
            if (after_header > chunk) {
              pp->overflow = after_header - chunk;
              curlx_dyn_tail(&pp->recvbuf, pp->overflow);
              if (imap_find_literal(curlx_dyn_ptr(&pp->recvbuf), pp->overflow)) {
                Curl_failf(data, "Multiple literals in FETCH response, only the first can be downloaded");
                return CURLE_WEIRD_SERVER_REPLY;
              }
            } else {
              pp->overflow = 0;
              curlx_dyn_reset(&pp->recvbuf);
            }
          } else {
            pp->overflow = 0;
          }
          if ((9223372036854775807L - size) < (curl_off_t)len)
            size = 9223372036854775807L;
          else
            size += len;
          Curl_pgrsSetDownloadSize(data, size);
          if (data->req.bytecount == size)
            Curl_xfer_setup_nop(data);
          else {
            data->req.maxdownload = size;
            Curl_xfer_setup_recv(data, size);
          }
          imap_state(data, imapc, IMAP_STOP);
        } else {
          result = Curl_client_write(data, (1 << 0), line, len);
        }
      } else {
        result = Curl_client_write(data, (1 << 0), line, len);
      }
    } else
      if (imapcode != 1)
        result = CURLE_QUOTE_ERROR;
      else
        imap_state(data, imapc, IMAP_STOP);
  return result;
}

c_fn static CURLcode imap_state_select_resp(struct Curl_easy * data, struct imap_conn * imapc, struct IMAP * imap, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapcode == '*') {
    const char * line = curlx_dyn_ptr(&imapc->pp.recvbuf);
    size_t len = curlx_dyn_len(&imapc->pp.recvbuf);
    if ((len >= 18) && curl_strnequal(&line[2], "OK [UIDVALIDITY ", ((sizeof(("OK [UIDVALIDITY "))) - 1))) {
      curl_off_t value;
      const char * p = &line[2] + ((sizeof(("OK [UIDVALIDITY "))) - 1);
      if (!curlx_str_number(&p, &value, (2147483647 * 2U + 1U))) {
        imapc->mb_uidvalidity = (unsigned int)value;
        imapc->mb_uidvalidity_set = 1;
      }
    }
  } else
    if (imapcode == 1) {
      if (imap->uidvalidity_set && imapc->mb_uidvalidity_set && (imap->uidvalidity != imapc->mb_uidvalidity)) {
        Curl_failf(data, "Mailbox UIDVALIDITY has changed");
        result = CURLE_REMOTE_FILE_NOT_FOUND;
      } else {
        do {
        } while (0);
        imapc->mailbox = Curl_cstrdup(imap->mailbox);
        if (!imapc->mailbox)
          return CURLE_OUT_OF_MEMORY;
        if (imap->custom)
          result = imap_perform_list(data, imapc, imap);
        else
          if (imap->query)
            result = imap_perform_search(data, imapc, imap);
          else
            result = imap_perform_fetch(data, imapc, imap);
      }
    } else {
      Curl_failf(data, "Select failed");
      result = CURLE_LOGIN_DENIED;
    }
  return result;
}

c_fn static CURLcode imap_state_fetch_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  struct pingpong * pp = &imapc->pp;
  const char * ptr = curlx_dyn_ptr(&imapc->pp.recvbuf);
  size_t len = imapc->pp.nfinal;
  _Bool parsed = 0;
  curl_off_t size = 0;
  (void)instate;
  if (imapcode != '*') {
    Curl_pgrsSetDownloadSize(data, -1);
    imap_state(data, imapc, IMAP_STOP);
    return CURLE_REMOTE_FILE_NOT_FOUND;
  }
  ptr = imap_find_literal(ptr, len);
  if (ptr) {
    ptr++;
    if (!curlx_str_number(&ptr, &size, 9223372036854775807L) && !curlx_str_single(&ptr, '}'))
      parsed = 1;
  }
  if (parsed) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Found %ld bytes to download", size);
    } while (0);
    Curl_pgrsSetDownloadSize(data, size);
    if (pp->overflow) {
      size_t chunk = pp->overflow;
      curlx_dyn_tail(&pp->recvbuf, chunk);
      pp->nfinal = 0;
      if ((curl_off_t)chunk > size)
        chunk = (size_t)size;
      if (!chunk) {
        imap_state(data, imapc, IMAP_STOP);
        return CURLE_OK;
      }
      result = Curl_client_write(data, (1 << 0), curlx_dyn_ptr(&pp->recvbuf), chunk);
      if (result)
        return result;
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Written %zu bytes, %ld bytes are left for transfer", chunk, (curl_off_t)(size - chunk));
      } while (0);
      if (pp->overflow > chunk) {
        pp->overflow -= chunk;
        curlx_dyn_tail(&pp->recvbuf, pp->overflow);
      } else {
        pp->overflow = 0;
        curlx_dyn_reset(&pp->recvbuf);
      }
    }
    if (data->req.bytecount == size)
      Curl_xfer_setup_nop(data);
    else {
      data->req.maxdownload = size;
      Curl_xfer_setup_recv(data, size);
    }
  } else {
    Curl_failf(data, "Failed to parse FETCH response.");
    result = CURLE_WEIRD_SERVER_REPLY;
  }
  imap_state(data, imapc, IMAP_STOP);
  return result;
}

c_fn static CURLcode imap_state_fetch_final_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapcode != 1)
    result = CURLE_WEIRD_SERVER_REPLY;
  else
    imap_state(data, imapc, IMAP_STOP);
  return result;
}

c_fn static CURLcode imap_state_append_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapcode != '+') {
    result = CURLE_UPLOAD_FAILED;
  } else {
    Curl_pgrsSetUploadSize(data, data->state.infilesize);
    Curl_xfer_setup_send(data);
    imap_state(data, imapc, IMAP_STOP);
  }
  return result;
}

c_fn static CURLcode imap_state_append_final_resp(struct Curl_easy * data, struct imap_conn * imapc, int imapcode, imapstate instate) {
  CURLcode result = CURLE_OK;
  (void)instate;
  if (imapcode != 1)
    result = CURLE_UPLOAD_FAILED;
  else
    imap_state(data, imapc, IMAP_STOP);
  return result;
}

c_fn static CURLcode imap_pp_statemachine(struct Curl_easy * data, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  int imapcode;
  struct imap_conn * imapc = Curl_conn_meta_get(conn, "meta:proto:imap:conn");
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  struct pingpong * pp;
  size_t nread = 0;
  if (!imapc || !imap)
    return CURLE_FAILED_INIT;
  pp = &imapc->pp;
  upgrade_tls:
  if (imapc->state == IMAP_UPGRADETLS) {
    result = imap_perform_upgrade_tls(data, imapc, conn);
    if (result || (imapc->state == IMAP_UPGRADETLS))
      return result;
  }
  if (pp->sendleft)
    return Curl_pp_flushsend(data, pp);
  do {
    result = Curl_pp_readresp(data, pp, &imapcode, &nread);
    if (result)
      return result;
    if (imapcode == -1)
      return CURLE_WEIRD_SERVER_REPLY;
    if (!imapcode)
      break;
    switch (imapc->state) {
    case IMAP_SERVERGREET:
      result = imap_state_servergreet_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_CAPABILITY:
      result = imap_state_capability_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_STARTTLS:
      result = imap_state_starttls_resp(data, imapc, imapcode, imapc->state);
    if (!result && (imapc->state == IMAP_UPGRADETLS))
      goto upgrade_tls;
    break;
    case IMAP_AUTHENTICATE:
      result = imap_state_auth_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_LOGIN:
      result = imap_state_login_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_LIST:
    case IMAP_SEARCH:
      result = imap_state_listsearch_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_SELECT:
      result = imap_state_select_resp(data, imapc, imap, imapcode, imapc->state);
    break;
    case IMAP_FETCH:
      result = imap_state_fetch_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_FETCH_FINAL:
      result = imap_state_fetch_final_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_APPEND:
      result = imap_state_append_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_APPEND_FINAL:
      result = imap_state_append_final_resp(data, imapc, imapcode, imapc->state);
    break;
    case IMAP_LOGOUT:
    default:
      imap_state(data, imapc, IMAP_STOP);
    break;
    }
  } while (!result && imapc->state != IMAP_STOP && Curl_pp_moredata(pp));
  return result;
}

c_fn static CURLcode imap_multi_statemach(struct Curl_easy * data, _Bool * done) {
  CURLcode result = CURLE_OK;
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  *done = 0;
  if (!imapc)
    return CURLE_FAILED_INIT;
  result = Curl_pp_statemach(data, &imapc->pp, 0);
  *done = (imapc->state == IMAP_STOP);
  return result;
}

c_fn static CURLcode imap_block_statemach(struct Curl_easy * data, struct imap_conn * imapc) {
  CURLcode result = CURLE_OK;
  while (imapc->state != IMAP_STOP && !result)
    result = Curl_pp_statemach(data, &imapc->pp, 1);
  return result;
}

c_fn static CURLcode imap_pollset(struct Curl_easy * data, struct easy_pollset * ps) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  return imapc ? Curl_pp_pollset(data, &imapc->pp, ps) : CURLE_OK;
}

c_fn static void imap_easy_reset(struct IMAP * imap) {
  do {
    Curl_cfree(imap->mailbox);
    (imap->mailbox) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->uid);
    (imap->uid) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->mindex);
    (imap->mindex) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->section);
    (imap->section) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->partial);
    (imap->partial) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->query);
    (imap->query) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->custom);
    (imap->custom) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(imap->custom_params);
    (imap->custom_params) = ((void *)0);
  } while (0);
  imap->uidvalidity_set = 0;
  imap->transfer = PPTRANSFER_BODY;
}

c_fn static _Bool imap_is_bchar(char ch) {
  return ch && (((((ch) >= '0') && ((ch) <= '9')) || (((ch) >= 'a') && ((ch) <= 'z')) || (((ch) >= 'A') && ((ch) <= 'Z'))) || (const char *)(strchr(":@/&=-._~!$'()*+,%", ch)));
}

c_fn static CURLcode imap_parse_url_options(struct connectdata * conn, struct imap_conn * imapc) {
  CURLcode result = CURLE_OK;
  const char * ptr = conn->options;
  _Bool prefer_login = 0;
  while (!result && ptr && *ptr) {
    const char * key = ptr;
    const char * value;
    while (*ptr && *ptr != '=')
      ptr++;
    value = ptr + 1;
    while (*ptr && *ptr != ';')
      ptr++;
    if (curl_strnequal(key, "AUTH=+LOGIN", 11)) {
      prefer_login = 1;
      imapc->sasl.prefmech = 0;
    } else
      if (curl_strnequal(key, "AUTH=", 5)) {
        prefer_login = 0;
        result = Curl_sasl_parse_url_auth_option(&imapc->sasl, value, ptr - value);
      } else {
        prefer_login = 0;
        result = CURLE_URL_MALFORMAT;
      }
    if (*ptr == ';')
      ptr++;
  }
  if (prefer_login)
    imapc->preftype = (1 << 0);
  else {
    switch (imapc->sasl.prefmech) {
    case 0:
      imapc->preftype = 0;
    break;
    case (65535 & ~(1 << 5)):
      imapc->preftype = ((1 << 0) | (1 << 1));
    break;
    default:
      imapc->preftype = (1 << 1);
    break;
    }
  }
  return result;
}

c_fn static CURLcode imap_parse_url_path(struct Curl_easy * data, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  const char * begin = &data->state.up.path[1];
  const char * ptr = begin;
  while (imap_is_bchar(*ptr))
    ptr++;
  if (ptr != begin) {
    const char * end = ptr;
    if (end > begin && end[-1] == '/')
      end.-;
    result = Curl_urldecode(begin, end - begin, &imap->mailbox, ((void *)0), REJECT_CTRL);
    if (result)
      return result;
  } else
    imap->mailbox = ((void *)0);
  while (*ptr == ';') {
    char * name;
    char * value;
    size_t valuelen;
    begin = ++ptr;
    while (*ptr && *ptr != '=')
      ptr++;
    if (!*ptr)
      return CURLE_URL_MALFORMAT;
    result = Curl_urldecode(begin, ptr - begin, &name, ((void *)0), REJECT_CTRL);
    if (result)
      return result;
    begin = ++ptr;
    while (imap_is_bchar(*ptr))
      ptr++;
    result = Curl_urldecode(begin, ptr - begin, &value, &valuelen, REJECT_CTRL);
    if (result) {
      Curl_cfree(name);
      return result;
    }
    do {
    } while (0);
    if (valuelen > 0 && value[valuelen - 1] == '/')
      value[valuelen - 1] = '\x00';
    if (valuelen) {
      if (curl_strequal(name, "UIDVALIDITY") && !imap->uidvalidity_set) {
        curl_off_t num;
        const char * p = (const char *)value;
        if (!curlx_str_number(&p, &num, (2147483647 * 2U + 1U))) {
          imap->uidvalidity = (unsigned int)num;
          imap->uidvalidity_set = 1;
        }
        Curl_cfree(value);
      } else
        if (curl_strequal(name, "UID") && !imap->uid) {
          imap->uid = value;
        } else
          if (curl_strequal(name, "MAILINDEX") && !imap->mindex) {
            imap->mindex = value;
          } else
            if (curl_strequal(name, "SECTION") && !imap->section) {
              imap->section = value;
            } else
              if (curl_strequal(name, "PARTIAL") && !imap->partial) {
                imap->partial = value;
              } else {
                Curl_cfree(name);
                Curl_cfree(value);
                return CURLE_URL_MALFORMAT;
              }
    } else
      Curl_cfree(value);
    Curl_cfree(name);
  }
  if (imap->mailbox && !imap->uid && !imap->mindex) {
    CURLUcode uc = curl_url_get(data->state.uh, CURLUPART_QUERY, &imap->query, (1 << 6));
    if (uc == CURLUE_OUT_OF_MEMORY)
      return CURLE_OUT_OF_MEMORY;
  }
  if (*ptr)
    return CURLE_URL_MALFORMAT;
  return CURLE_OK;
}

c_fn static CURLcode imap_parse_custom_request(struct Curl_easy * data, struct IMAP * imap) {
  CURLcode result = CURLE_OK;
  const char * custom = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_CUSTOMREQUEST));
  if (custom) {
    result = Curl_urldecode(custom, 0, &imap->custom, ((void *)0), REJECT_CTRL);
    if (!result) {
      const char * params = imap->custom;
      while (*params && *params != ' ')
        params++;
      if (*params) {
        imap->custom_params = Curl_cstrdup(params);
        imap->custom[params - imap->custom] = '\x00';
        if (!imap->custom_params)
          result = CURLE_OUT_OF_MEMORY;
      }
    }
  }
  return result;
}

c_fn static CURLcode imap_connect(struct Curl_easy * data, _Bool * done) {
  struct imap_conn * imapc = Curl_conn_meta_get(data->conn, "meta:proto:imap:conn");
  CURLcode result = CURLE_OK;
  *done = 0;
  if (!imapc)
    return CURLE_FAILED_INIT;
  result = imap_parse_url_options(data->conn, imapc);
  if (result)
    return result;
  imap_state(data, imapc, IMAP_SERVERGREET);
  curlx_strcopy(imapc->resptag, (sizeof((imapc->resptag))), "*", ((sizeof(("*"))) - 1));
  result = imap_multi_statemach(data, done);
  return result;
}

c_fn static CURLcode imap_done(struct Curl_easy * data, CURLcode status, _Bool premature) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  struct imap_conn * imapc = Curl_conn_meta_get(conn, "meta:proto:imap:conn");
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  if (!imapc)
    return CURLE_FAILED_INIT;
  if (!imap)
    return CURLE_OK;
  if (status || premature) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
        Curl_trc_multi(data, "IMAP done, not finalizing transfer");
    } while (0);
    Curl_conncontrol((conn), 1);
    result = status;
  } else
    if (!data->set.connect_only && ((!imap->custom && (imap->uid || imap->mindex)) || (imap->custom && data->req.maxdownload > 0) || data->state.upload || ((data)->set.a.mimepostp && ((data)->set.a.mimepostp->kind != MIMEKIND_NONE)))) {
      if (!data->state.upload && !((data)->set.a.mimepostp && ((data)->set.a.mimepostp->kind != MIMEKIND_NONE)))
        imap_state(data, imapc, IMAP_FETCH_FINAL);
      else {
        result = Curl_pp_sendf(data, &imapc->pp, "%s", "");
        if (!result)
          imap_state(data, imapc, IMAP_APPEND_FINAL);
      }
      if (!result)
        result = imap_block_statemach(data, imapc);
    }
  imap_easy_reset(imap);
  return result;
}

c_fn static CURLcode imap_perform(struct Curl_easy * data, _Bool * connected, _Bool * dophase_done) {
  CURLcode result = CURLE_OK;
  struct connectdata * conn = data->conn;
  struct imap_conn * imapc = Curl_conn_meta_get(conn, "meta:proto:imap:conn");
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  _Bool selected = 0;
  do {
  } while (0);
  if (!imapc || !imap)
    return CURLE_FAILED_INIT;
  if (data->req.no_body) {
    imap->transfer = PPTRANSFER_INFO;
  }
  *dophase_done = 0;
  if (imap->mailbox && imapc->mailbox && (!strcmp(imap->mailbox, imapc->mailbox) || (curl_strequal(imap->mailbox, "INBOX") && curl_strequal(imapc->mailbox, "INBOX"))) && (!imap->uidvalidity_set || !imapc->mb_uidvalidity_set || (imap->uidvalidity == imapc->mb_uidvalidity)))
    selected = 1;
  if (data->state.upload || ((data)->set.a.mimepostp && ((data)->set.a.mimepostp->kind != MIMEKIND_NONE)))
    result = imap_perform_append(data, imapc, imap);
  else
    if (imap->custom && (selected || !imap->mailbox))
      result = imap_perform_list(data, imapc, imap);
    else
      if (!imap->custom && selected && (imap->uid || imap->mindex))
        result = imap_perform_fetch(data, imapc, imap);
      else
        if (!imap->custom && selected && imap->query)
          result = imap_perform_search(data, imapc, imap);
        else
          if (imap->mailbox && !selected && (imap->custom || imap->uid || imap->mindex || imap->query))
            result = imap_perform_select(data, imapc, imap);
          else
            result = imap_perform_list(data, imapc, imap);
  if (result)
    return result;
  result = imap_multi_statemach(data, dophase_done);
  *connected = Curl_conn_is_connected(conn);
  if (*dophase_done)
    do {
    } while (0);
  return result;
}

c_fn static CURLcode imap_dophase_done(struct Curl_easy * data, struct IMAP * imap, _Bool connected) {
  (void)connected;
  if (imap->transfer != PPTRANSFER_BODY)
    Curl_xfer_setup_nop(data);
  return CURLE_OK;
}

c_fn static CURLcode imap_regular_transfer(struct Curl_easy * data, struct IMAP * imap, _Bool * dophase_done) {
  CURLcode result = CURLE_OK;
  _Bool connected = 0;
  data->req.size = -1;
  Curl_pgrsReset(data);
  result = imap_perform(data, &connected, dophase_done);
  if (!result && *dophase_done)
    result = imap_dophase_done(data, imap, connected);
  return result;
}

c_fn static CURLcode imap_do(struct Curl_easy * data, _Bool * done) {
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  CURLcode result = CURLE_OK;
  *done = 0;
  if (!imap)
    return CURLE_FAILED_INIT;
  result = imap_parse_url_path(data, imap);
  if (result)
    return result;
  result = imap_parse_custom_request(data, imap);
  if (result)
    return result;
  result = imap_regular_transfer(data, imap, done);
  return result;
}

c_fn static CURLcode imap_disconnect(struct Curl_easy * data, struct connectdata * conn, _Bool dead_connection) {
  struct imap_conn * imapc = Curl_conn_meta_get(conn, "meta:proto:imap:conn");
  if (imapc && !dead_connection && conn->bits.protoconnstart && !Curl_pp_needs_flush(data, &imapc->pp) && !imap_perform_logout(data, imapc))
    (void)imap_block_statemach(data, imapc);
  return CURLE_OK;
}

c_fn static CURLcode imap_doing(struct Curl_easy * data, _Bool * dophase_done) {
  struct IMAP * imap = Curl_meta_get(data, "meta:proto:imap:easy");
  CURLcode result;
  if (!imap)
    return CURLE_FAILED_INIT;
  result = imap_multi_statemach(data, dophase_done);
  if (result)
    do {
    } while (0);
  else
    if (*dophase_done) {
      result = imap_dophase_done(data, imap, 0);
      do {
      } while (0);
    }
  return result;
}

c_fn static void imap_easy_dtor(const void * key, size_t klen, void * entry) {
  struct IMAP * imap = entry;
  (void)key;
  (void)klen;
  imap_easy_reset(imap);
  Curl_cfree(imap);
}

c_fn static void imap_conn_dtor(const void * key, size_t klen, void * entry) {
  struct imap_conn * imapc = entry;
  (void)key;
  (void)klen;
  Curl_pp_disconnect(&imapc->pp);
  do {
    Curl_cfree(imapc->mailbox);
    (imapc->mailbox) = ((void *)0);
  } while (0);
  Curl_cfree(imapc);
}

c_global static const struct SASLproto saslimap = {
  "imap", imap_perform_authenticate, imap_continue_authenticate, imap_cancel_authenticate, imap_get_message, 0, '+', 1,
  (65535 & ~(1 << 5)), 1
};

c_fn static CURLcode imap_setup_connection(struct Curl_easy * data, struct connectdata * conn) {
  struct imap_conn * imapc;
  struct pingpong * pp;
  struct IMAP * imap;
  imapc = Curl_ccalloc(1, (sizeof((*imapc))));
  if (!imapc)
    return CURLE_OUT_OF_MEMORY;
  pp = &imapc->pp;
  do {
    (pp)->statemachine = imap_pp_statemachine;
    (pp)->endofresp = imap_endofresp;
  } while (0);
  imapc->preftype = ((1 << 0) | (1 << 1));
  Curl_sasl_init(&imapc->sasl, data, &saslimap);
  Curl_pp_init(pp, Curl_pgrs_now(data));
  if (Curl_conn_meta_set(conn, "meta:proto:imap:conn", imapc, imap_conn_dtor))
    return CURLE_OUT_OF_MEMORY;
  imap = Curl_ccalloc(1, (sizeof(struct IMAP)));
  if (!imap || Curl_meta_set(data, "meta:proto:imap:easy", imap, imap_easy_dtor))
    return CURLE_OUT_OF_MEMORY;
  return CURLE_OK;
}

c_global const struct Curl_protocol Curl_protocol_imap = {
  imap_setup_connection, 0, imap_do, imap_done, 0, imap_connect, imap_multi_statemach, imap_doing,
  imap_pollset, imap_pollset, 0, 0, imap_disconnect, 0, 0, 0,
  0, 0
};

c_tu_end sourceTU

end Curl.Lib.Imap
