import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Mime

open C99

c_tu_begin sourceTU "lib/mime.c"

c_include "stdarg.h"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __asm__(\"fopen64\") __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern void clearerr(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern void clearerr(FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int stat(const char *restrict, struct stat *restrict) __asm__(\"stat64\") __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_typedef unsigned int curl_bit;

c_proto size_t curlx_sotouz(curl_off_t sonum);

c_proto size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef char * (*curl_strdup_callback)(const char *);

c_global extern curl_malloc_callback Curl_cmalloc;

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_strdup_callback Curl_cstrdup;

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

c_pp "curl_mime * curl_mime_init(CURL *) __attribute__((visibility(\"default\")));"
c_proto curl_mime * curl_mime_init(CURL * easy);

c_pp "void curl_mime_free(curl_mime *) __attribute__((visibility(\"default\")));"
c_proto void curl_mime_free(curl_mime * mime);

c_pp "curl_mimepart * curl_mime_addpart(curl_mime *) __attribute__((visibility(\"default\")));"
c_proto curl_mimepart * curl_mime_addpart(curl_mime * mime);

c_pp "CURLcode curl_mime_name(curl_mimepart *, const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_name(curl_mimepart * part, const char * name);

c_pp "CURLcode curl_mime_filename(curl_mimepart *, const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_filename(curl_mimepart * part, const char * filename);

c_pp "CURLcode curl_mime_type(curl_mimepart *, const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_type(curl_mimepart * part, const char * mimetype);

c_pp "CURLcode curl_mime_encoder(curl_mimepart *, const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_encoder(curl_mimepart * part, const char * encoding);

c_pp "CURLcode curl_mime_data(curl_mimepart *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_data(curl_mimepart * part, const char * data, size_t datasize);

c_pp "CURLcode curl_mime_filedata(curl_mimepart *, const char *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_filedata(curl_mimepart * part, const char * filename);

c_pp "CURLcode curl_mime_data_cb(curl_mimepart *, curl_off_t, curl_read_callback, curl_seek_callback, curl_free_callback, void *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_data_cb(curl_mimepart * part, curl_off_t datasize, curl_read_callback readfunc, curl_seek_callback seekfunc, curl_free_callback freefunc, void * arg);

c_pp "CURLcode curl_mime_subparts(curl_mimepart *, curl_mime *) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_subparts(curl_mimepart * part, curl_mime * subparts);

c_pp "CURLcode curl_mime_headers(curl_mimepart *, struct curl_slist *, int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_headers(curl_mimepart * part, struct curl_slist * headers, int take_ownership);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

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

c_pp "char * curl_mvaprintf(const char *, __builtin_va_list ) __attribute__((visibility(\"default\")));"
c_proto char * curl_mvaprintf(const char * format, va_list args);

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

c_fwd struct Curl_easy;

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

c_proto void Curl_mime_initpart(struct curl_mimepart * part);

c_proto void Curl_mime_cleanpart(struct curl_mimepart * part);

c_proto CURLcode Curl_mime_duppart(struct Curl_easy * data, struct curl_mimepart * dst, const curl_mimepart * src);

c_proto CURLcode Curl_mime_set_subparts(struct curl_mimepart * part, struct curl_mime * subparts, int take_ownership);

c_proto CURLcode Curl_mime_prepare_headers(struct Curl_easy * data, struct curl_mimepart * part, const char * contenttype, const char * disposition, enum mimestrategy strategy);

c_proto size_t Curl_mime_read(char * buffer, size_t size, size_t nitems, void * instream);

c_proto const char * Curl_mime_contenttype(const char * filename);

c_proto CURLcode Curl_creader_set_mime(struct Curl_easy * data, curl_mimepart * part);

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

c_proto CURLcode curlx_dyn_addn(struct dynbuf * s, const void * mem, size_t len);

c_proto CURLcode curlx_dyn_add(struct dynbuf * s, const char * str);

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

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

c_proto CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_read(struct bufq * q, uint8_t * buf, size_t len, size_t * pnread);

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

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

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

c_proto void Curl_creader_def_done(struct Curl_easy * data, struct Curl_creader * reader, int premature);

c_proto CURLcode Curl_creader_create(struct Curl_creader * * preader, struct Curl_easy * data, const struct Curl_crtype * crt, Curl_creader_phase phase);

c_proto void Curl_creader_free(struct Curl_easy * data, struct Curl_creader * reader);

c_proto CURLcode Curl_creader_set(struct Curl_easy * data, struct Curl_creader * r);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_read(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_read;

c_proto CURLcode Curl_xfer_pause_send(struct Curl_easy * data, _Bool enable);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_pp "extern char * __xpg_basename(char *) __attribute__((nothrow));"
c_proto extern char * __xpg_basename(char * __path);

c_proto void curlx_strcopy(char * dest, size_t dsize, const char * src, size_t slen);

c_proto int curlx_fseek(void * stream, curl_off_t offset, int whence);

c_global extern const char curlx_base64encdec[];

c_proto CURLcode Curl_rand_alnum(struct Curl_easy * data, unsigned char * rnd, size_t num);

c_proto struct curl_slist * Curl_slist_duplicate(struct curl_slist * inlist);

c_proto struct curl_slist * Curl_slist_append_nodup(struct curl_slist * list, const char * data);

c_proto static size_t mime_subparts_read(char * buffer, size_t size, size_t nitems, void * instream, _Bool * hasread);

c_proto static curl_off_t mime_size(curl_mimepart * part);

c_global static const unsigned char qp_class[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 4, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_global static const char aschex[17] = "0123456789ABCDEF";

c_fn static void mimesetstate(struct mime_state * state, enum mimestate tok, void * ptr) {
  state->state = tok;
  state->ptr = ptr;
  state->offset = 0;
}

c_fn static char * escape_string(struct Curl_easy * data, const char * src, enum mimestrategy strategy) {
  CURLcode result;
  struct dynbuf db;
  const char *const * table;
  const char *const * p;
  static const char *const mimetable[3] = { "\\\\\\", "\"\\\"", ((void *)0) };
  static const char *const formtable[4] = { "\"%22", "\x0d%0D", "\x0a%0A", ((void *)0) };
  table = formtable;
  if (strategy == MIMESTRATEGY_MAIL || (data && data->set.mime_formescape))
    table = mimetable;
  curlx_dyn_init(&db, 8000000);
  for (result = curlx_dyn_addn(&db, "", ((sizeof((""))) - 1)); !result && *src; src++) {
    for (p = table; *p && **p != *src; p++)
      ;
    if (*p)
      result = curlx_dyn_add(&db, *p + 1);
    else
      result = curlx_dyn_addn(&db, src, 1);
  }
  return curlx_dyn_ptr(&db);
}

c_fn static char * match_header(struct curl_slist * hdr, const char * lbl, size_t len) {
  char * value = ((void *)0);
  if (curl_strnequal(hdr->data, lbl, len) && hdr->data[len] == ':')
    for (value = hdr->data + len + 1; *value == ' '; value++)
      ;
  return value;
}

c_fn static char * search_header(struct curl_slist * hdrlist, const char * hdr, size_t len) {
  char * value = ((void *)0);
  for (; !value && hdrlist; hdrlist = hdrlist->next)
    value = match_header(hdrlist, hdr, len);
  return value;
}

c_fn static char * strippath(const char * fullfile) {
  char * filename;
  char * base;
  filename = Curl_cstrdup(fullfile);
  if (!filename)
    return ((void *)0);
  base = Curl_cstrdup(__xpg_basename(filename));
  Curl_cfree(filename);
  return base;
}

c_fn static void cleanup_encoder_state(struct mime_encoder_state * p) {
  p->pos = 0;
  p->bufbeg = 0;
  p->bufend = 0;
}

c_fn static size_t encoder_nop_read(char * buffer, size_t size, _Bool ateof, struct curl_mimepart * part) {
  struct mime_encoder_state * st = &part->encstate;
  size_t insize = st->bufend - st->bufbeg;
  (void)ateof;
  if (!size)
    return ((size_t)-2);
  if (size > insize)
    size = insize;
  if (size)
    memcpy(buffer, st->buf + st->bufbeg, size);
  st->bufbeg += size;
  return size;
}

c_fn static curl_off_t encoder_nop_size(curl_mimepart * part) {
  return part->datasize;
}

c_fn static size_t encoder_7bit_read(char * buffer, size_t size, _Bool ateof, curl_mimepart * part) {
  struct mime_encoder_state * st = &part->encstate;
  size_t cursize = st->bufend - st->bufbeg;
  (void)ateof;
  if (!size)
    return ((size_t)-2);
  if (size > cursize)
    size = cursize;
  for (cursize = 0; cursize < size; cursize++) {
    *buffer = st->buf[st->bufbeg];
    if (*buffer++ & 128)
      return cursize ? cursize : ((size_t)-1);
    st->bufbeg++;
  }
  return cursize;
}

c_fn static size_t encoder_base64_read(char * buffer, size_t size, _Bool ateof, curl_mimepart * part) {
  struct mime_encoder_state * st = &part->encstate;
  size_t cursize = 0;
  int i;
  char * ptr = buffer;
  while (st->bufbeg < st->bufend) {
    if (st->pos > 76 - 4) {
      if (size < 2) {
        if (!cursize)
          return ((size_t)-2);
        break;
      }
      *ptr++ = '\x0d';
      *ptr++ = '\x0a';
      st->pos = 0;
      cursize += 2;
      size -= 2;
    }
    if (size < 4) {
      if (!cursize)
        return ((size_t)-2);
      break;
    }
    if (st->bufend - st->bufbeg < 3)
      break;
    i = st->buf[st->bufbeg++] & 255;
    i = (i << 8) | (st->buf[st->bufbeg++] & 255);
    i = (i << 8) | (st->buf[st->bufbeg++] & 255);
    *ptr++ = curlx_base64encdec[(i >> 18) & 63];
    *ptr++ = curlx_base64encdec[(i >> 12) & 63];
    *ptr++ = curlx_base64encdec[(i >> 6) & 63];
    *ptr++ = curlx_base64encdec[i & 63];
    cursize += 4;
    st->pos += 4;
    size -= 4;
  }
  if (ateof) {
    if (size < 4) {
      if (!cursize)
        return ((size_t)-2);
    } else {
      ptr[2] = ptr[3] = '=';
      i = 0;
      if (st->bufend != st->bufbeg) {
        if (st->bufend - st->bufbeg == 2)
          i = (st->buf[st->bufbeg + 1] & 255) << 8;
        i |= (st->buf[st->bufbeg] & 255) << 16;
        ptr[0] = curlx_base64encdec[(i >> 18) & 63];
        ptr[1] = curlx_base64encdec[(i >> 12) & 63];
        if (++st->bufbeg != st->bufend) {
          ptr[2] = curlx_base64encdec[(i >> 6) & 63];
          st->bufbeg++;
        }
        cursize += 4;
        st->pos += 4;
      }
    }
  }
  return cursize;
}

c_fn static curl_off_t encoder_base64_size(curl_mimepart * part) {
  curl_off_t size = part->datasize;
  if (size <= 0)
    return size;
  if (size > (((9223372036854775807L / (76 + 2)) * 76 / 4) * 3 - 3))
    return -1;
  size = 4 * (1 + ((size - 1) / 3));
  return size + (2 * ((size - 1) / 76));
}

c_fn static int qp_lookahead_eol(struct mime_encoder_state * st, int ateof, size_t n) {
  n += st->bufbeg;
  if (n >= st->bufend && ateof)
    return 1;
  if (n + 2 > st->bufend)
    return ateof ? 0 : -1;
  if (qp_class[st->buf[n] & 255] == 3 && qp_class[st->buf[n + 1] & 255] == 4)
    return 1;
  return 0;
}

c_fn static size_t encoder_qp_read(char * buffer, size_t size, _Bool ateof, curl_mimepart * part) {
  struct mime_encoder_state * st = &part->encstate;
  char * ptr = buffer;
  size_t cursize = 0;
  int softlinebreak;
  char buf[4];
  while (st->bufbeg < st->bufend) {
    size_t len = 1;
    size_t consumed = 1;
    int i = (unsigned char)st->buf[st->bufbeg];
    buf[0] = (char)i;
    buf[1] = aschex[(i >> 4) & 15];
    buf[2] = aschex[i & 15];
    switch (qp_class[st->buf[st->bufbeg] & 255]) {
    case 1:
      break;
    case 2:
      switch (qp_lookahead_eol(st, ateof, 1)) {
      case -1:
        return cursize;
      case 0:
        break;
      default:
        buf[0] = '=';
      len = 3;
      break;
      }
    break;
    case 3:
      switch (qp_lookahead_eol(st, ateof, 0)) {
      case -1:
        return cursize;
      case 1:
        buf[len++] = '\x0a';
      consumed = 2;
      break;
      default:
        buf[0] = '=';
      len = 3;
      break;
      }
    break;
    default:
      buf[0] = '=';
    len = 3;
    break;
    }
    if (buf[len - 1] != '\x0a') {
      softlinebreak = st->pos + len > 76;
      if (!softlinebreak && st->pos + len == 76) {
        switch (qp_lookahead_eol(st, ateof, consumed)) {
        case -1:
          return cursize;
        case 0:
          softlinebreak = 1;
        break;
        }
      }
      if (softlinebreak) {
        curlx_strcopy(buf, (sizeof((buf))), "=\x0d\x0a", ((sizeof(("=\x0d\x0a"))) - 1));
        len = 3;
        consumed = 0;
      }
    }
    if (len > size) {
      if (!cursize)
        return ((size_t)-2);
      break;
    }
    memcpy(ptr, buf, len);
    cursize += len;
    ptr += len;
    size -= len;
    st->pos += len;
    if (buf[len - 1] == '\x0a')
      st->pos = 0;
    st->bufbeg += consumed;
  }
  return cursize;
}

c_fn static curl_off_t encoder_qp_size(curl_mimepart * part) {
  return part->datasize ? -1 : 0;
}

c_fn static size_t mime_mem_read(char * buffer, size_t size, size_t nitems, void * instream) {
  curl_mimepart * part = (curl_mimepart *)instream;
  size_t sz = curlx_sotouz(part->datasize - part->state.offset);
  (void)size;
  if (!nitems)
    return ((size_t)-2);
  if (sz > nitems)
    sz = nitems;
  if (sz)
    memcpy(buffer, part->data + curlx_sotouz(part->state.offset), sz);
  return sz;
}

c_fn static int mime_mem_seek(void * instream, curl_off_t offset, int whence) {
  curl_mimepart * part = (curl_mimepart *)instream;
  switch (whence) {
  case 1:
    offset += part->state.offset;
  break;
  case 2:
    offset += part->datasize;
  break;
  }
  if (offset < 0 || offset > part->datasize)
    return 1;
  part->state.offset = offset;
  return 0;
}

c_fn static void mime_mem_free(void * ptr) {
  do {
    Curl_cfree(((curl_mimepart *)ptr)->data);
    (((curl_mimepart *)ptr)->data) = ((void *)0);
  } while (0);
}

c_fn static _Bool mime_open_file(curl_mimepart * part) {
  if (part->fp)
    return 0;
  part->fp = fopen(part->data, "rb");
  return part->fp ? 0 : 1;
}

c_fn static size_t mime_file_read(char * buffer, size_t size, size_t nitems, void * instream) {
  curl_mimepart * part = (curl_mimepart *)instream;
  size_t nread;
  if (!nitems)
    return ((size_t)-2);
  if (mime_open_file(part))
    return ((size_t)-1);
  clearerr(part->fp);
  nread = fread(buffer, size, nitems, part->fp);
  return ferror(part->fp) ? ((size_t)-1) : nread;
}

c_fn static int mime_file_seek(void * instream, curl_off_t offset, int whence) {
  curl_mimepart * part = (curl_mimepart *)instream;
  if (whence == 0 && !offset && !part->fp)
    return 0;
  if (mime_open_file(part))
    return 1;
  return curlx_fseek(part->fp, offset, whence) ? 2 : 0;
}

c_fn static void mime_file_free(void * ptr) {
  curl_mimepart * part = (curl_mimepart *)ptr;
  if (part->fp) {
    fclose(part->fp);
    part->fp = ((void *)0);
  }
  do {
    Curl_cfree(part->data);
    (part->data) = ((void *)0);
  } while (0);
}

c_fn static size_t readback_bytes(struct mime_state * state, char * buffer, size_t bufsize, const char * bytes, size_t numbytes, const char * trail, size_t traillen) {
  size_t sz;
  size_t offset = curlx_sotouz(state->offset);
  if (numbytes > offset) {
    sz = numbytes - offset;
    bytes += offset;
  } else {
    sz = offset - numbytes;
    if (sz >= traillen)
      return 0;
    bytes = trail + sz;
    sz = traillen - sz;
  }
  if (sz > bufsize)
    sz = bufsize;
  memcpy(buffer, bytes, sz);
  state->offset += sz;
  return sz;
}

c_fn static size_t read_part_content(curl_mimepart * part, char * buffer, size_t bufsize, _Bool * hasread) {
  size_t sz = 0;
  switch (part->lastreadstatus) {
  case 0:
  case 268435456:
  case 268435457:
  case ((size_t)-1):
    return part->lastreadstatus;
  default:
    break;
  }
  if (part->datasize != (curl_off_t)-1 && part->state.offset >= part->datasize) {
  } else {
    if (part->datasize != (curl_off_t)-1)
      bufsize = curlx_sotouz_range(part->datasize - part->state.offset, 0, bufsize);
    switch (part->kind) {
    case MIMEKIND_MULTIPART:
      sz = mime_subparts_read(buffer, 1, bufsize, part->arg, hasread);
    break;
    case MIMEKIND_FILE:
      if (part->fp && feof(part->fp))
        break;
    __c_fallthrough;
    default:
      if (part->readfunc) {
        if (!(part->flags & (1 << 2))) {
          if (*hasread)
            return ((size_t)-2);
          *hasread = 1;
        }
        sz = part->readfunc(buffer, 1, bufsize, part->arg);
      }
    break;
    }
  }
  switch (sz) {
  case ((size_t)-2):
    break;
  case 0:
  case 268435456:
  case 268435457:
  case ((size_t)-1):
    part->lastreadstatus = sz;
  break;
  default:
    part->state.offset += sz;
  part->lastreadstatus = sz;
  break;
  }
  return sz;
}

c_fn static size_t read_encoded_part_content(curl_mimepart * part, char * buffer, size_t bufsize, _Bool * hasread) {
  struct mime_encoder_state * st = &part->encstate;
  size_t cursize = 0;
  size_t sz;
  _Bool ateof = 0;
  for (; ; ) {
    if (st->bufbeg < st->bufend || ateof) {
      sz = part->encoder->encodefunc(buffer, bufsize, ateof, part);
      switch (sz) {
      case 0:
        if (ateof)
          return cursize;
      break;
      case ((size_t)-1):
      case ((size_t)-2):
        return cursize ? cursize : sz;
      default:
        cursize += sz;
      buffer += sz;
      bufsize -= sz;
      continue;
      }
    }
    if (st->bufbeg) {
      size_t len = st->bufend - st->bufbeg;
      if (len)
        memmove(st->buf, st->buf + st->bufbeg, len);
      st->bufbeg = 0;
      st->bufend = len;
    }
    if (st->bufend >= (sizeof((st->buf))))
      return cursize ? cursize : ((size_t)-1);
    sz = read_part_content(part, st->buf + st->bufend, (sizeof((st->buf))) - st->bufend, hasread);
    switch (sz) {
    case 0:
      ateof = 1;
    break;
    case 268435456:
    case 268435457:
    case ((size_t)-1):
    case ((size_t)-2):
      return cursize ? cursize : sz;
    default:
      st->bufend += sz;
    break;
    }
  }
}

c_fn static size_t readback_part(curl_mimepart * part, char * buffer, size_t bufsize, _Bool * hasread) {
  size_t cursize = 0;
  while (bufsize) {
    size_t sz = 0;
    struct curl_slist * hdr = (struct curl_slist *)part->state.ptr;
    switch (part->state.state) {
    case MIMESTATE_BEGIN:
      mimesetstate(&part->state, (part->flags & (1 << 1)) ? MIMESTATE_BODY : MIMESTATE_CURLHEADERS, part->curlheaders);
    break;
    case MIMESTATE_USERHEADERS:
      if (!hdr) {
        mimesetstate(&part->state, MIMESTATE_EOH, ((void *)0));
        break;
      }
    if (match_header(hdr, "Content-Type", 12)) {
      mimesetstate(&part->state, MIMESTATE_USERHEADERS, hdr->next);
      break;
    }
    __c_fallthrough;
    case MIMESTATE_CURLHEADERS:
      if (!hdr)
        mimesetstate(&part->state, MIMESTATE_USERHEADERS, part->userheaders);
      else {
        sz = readback_bytes(&part->state, buffer, bufsize, hdr->data, strlen(hdr->data), "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
        if (!sz)
          mimesetstate(&part->state, part->state.state, hdr->next);
      }
    break;
    case MIMESTATE_EOH:
      sz = readback_bytes(&part->state, buffer, bufsize, "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1), "", ((sizeof((""))) - 1));
    if (!sz)
      mimesetstate(&part->state, MIMESTATE_BODY, ((void *)0));
    break;
    case MIMESTATE_BODY:
      cleanup_encoder_state(&part->encstate);
    mimesetstate(&part->state, MIMESTATE_CONTENT, ((void *)0));
    break;
    case MIMESTATE_CONTENT:
      if (part->encoder)
        sz = read_encoded_part_content(part, buffer, bufsize, hasread);
      else
        sz = read_part_content(part, buffer, bufsize, hasread);
    switch (sz) {
    case 0:
      mimesetstate(&part->state, MIMESTATE_END, ((void *)0));
    if (part->kind == MIMEKIND_FILE && part->fp) {
      fclose(part->fp);
      part->fp = ((void *)0);
    }
    __c_fallthrough;
    case 268435456:
    case 268435457:
    case ((size_t)-1):
    case ((size_t)-2):
      return cursize ? cursize : sz;
    }
    break;
    case MIMESTATE_END:
      return cursize;
    default:
      break;
    }
    cursize += sz;
    buffer += sz;
    bufsize -= sz;
  }
  return cursize;
}

c_fn static size_t mime_subparts_read(char * buffer, size_t size, size_t nitems, void * instream, _Bool * hasread) {
  curl_mime * mime = (curl_mime *)instream;
  size_t cursize = 0;
  (void)size;
  while (nitems) {
    size_t sz = 0;
    curl_mimepart * part = mime->state.ptr;
    switch (mime->state.state) {
    case MIMESTATE_BEGIN:
    case MIMESTATE_BODY:
      mimesetstate(&mime->state, MIMESTATE_BOUNDARY1, mime->firstpart);
    mime->state.offset += 2;
    break;
    case MIMESTATE_BOUNDARY1:
      sz = readback_bytes(&mime->state, buffer, nitems, "\x0d\x0a--", ((sizeof(("\x0d\x0a--"))) - 1), "", ((sizeof((""))) - 1));
    if (!sz)
      mimesetstate(&mime->state, MIMESTATE_BOUNDARY2, part);
    break;
    case MIMESTATE_BOUNDARY2:
      if (part)
        sz = readback_bytes(&mime->state, buffer, nitems, mime->boundary, (24 + 22), "\x0d\x0a", ((sizeof(("\x0d\x0a"))) - 1));
      else
        sz = readback_bytes(&mime->state, buffer, nitems, mime->boundary, (24 + 22), "--\x0d\x0a", ((sizeof(("--\x0d\x0a"))) - 1));
    if (!sz) {
      mimesetstate(&mime->state, MIMESTATE_CONTENT, part);
    }
    break;
    case MIMESTATE_CONTENT:
      if (!part) {
        mimesetstate(&mime->state, MIMESTATE_END, ((void *)0));
        break;
      }
    sz = readback_part(part, buffer, nitems, hasread);
    switch (sz) {
    case 268435456:
    case 268435457:
    case ((size_t)-1):
    case ((size_t)-2):
      return cursize ? cursize : sz;
    case 0:
      mimesetstate(&mime->state, MIMESTATE_BOUNDARY1, part->nextpart);
    break;
    }
    break;
    case MIMESTATE_END:
      return cursize;
    default:
      break;
    }
    cursize += sz;
    buffer += sz;
    nitems -= sz;
  }
  return cursize;
}

c_fn static int mime_part_rewind(curl_mimepart * part) {
  int res = 0;
  enum mimestate targetstate = MIMESTATE_BEGIN;
  if (part->flags & (1 << 1))
    targetstate = MIMESTATE_BODY;
  cleanup_encoder_state(&part->encstate);
  if (part->state.state > targetstate) {
    res = 2;
    if (part->seekfunc) {
      res = part->seekfunc(part->arg, (curl_off_t)0, 0);
      switch (res) {
      case 0:
      case 1:
      case 2:
        break;
      case -1:
        res = 2;
      break;
      default:
        res = 1;
      break;
      }
    }
  }
  if (res == 0)
    mimesetstate(&part->state, targetstate, ((void *)0));
  part->lastreadstatus = 1;
  return res;
}

c_fn static int mime_subparts_seek(void * instream, curl_off_t offset, int whence) {
  curl_mime * mime = (curl_mime *)instream;
  curl_mimepart * part;
  int rc = 0;
  if (whence != 0 || offset)
    return 2;
  if (mime->state.state == MIMESTATE_BEGIN)
    return 0;
  for (part = mime->firstpart; part; part = part->nextpart) {
    int res = mime_part_rewind(part);
    if (res != 0)
      rc = res;
  }
  if (rc == 0)
    mimesetstate(&mime->state, MIMESTATE_BEGIN, ((void *)0));
  return rc;
}

c_fn static void cleanup_part_content(curl_mimepart * part) {
  if (part->freefunc)
    part->freefunc(part->arg);
  part->readfunc = ((void *)0);
  part->seekfunc = ((void *)0);
  part->freefunc = ((void *)0);
  part->arg = (void *)part;
  part->data = ((void *)0);
  part->fp = ((void *)0);
  part->datasize = (curl_off_t)0;
  cleanup_encoder_state(&part->encstate);
  part->kind = MIMEKIND_NONE;
  part->flags &= ~(unsigned int)(1 << 2);
  part->lastreadstatus = 1;
  part->state.state = MIMESTATE_BEGIN;
}

c_fn static void mime_subparts_free(void * ptr) {
  curl_mime * mime = (curl_mime *)ptr;
  if (mime && mime->parent) {
    mime->parent->freefunc = ((void *)0);
    cleanup_part_content(mime->parent);
  }
  curl_mime_free(mime);
}

c_fn static void mime_subparts_unbind(void * ptr) {
  curl_mime * mime = (curl_mime *)ptr;
  if (mime && mime->parent) {
    mime->parent->freefunc = ((void *)0);
    cleanup_part_content(mime->parent);
    mime->parent = ((void *)0);
  }
}

c_fn void Curl_mime_cleanpart(curl_mimepart * part) {
  if (part) {
    cleanup_part_content(part);
    curl_slist_free_all(part->curlheaders);
    if (part->flags & (1 << 0))
      curl_slist_free_all(part->userheaders);
    do {
      Curl_cfree(part->mimetype);
      (part->mimetype) = ((void *)0);
    } while (0);
    do {
      Curl_cfree(part->name);
      (part->name) = ((void *)0);
    } while (0);
    do {
      Curl_cfree(part->filename);
      (part->filename) = ((void *)0);
    } while (0);
    Curl_mime_initpart(part);
  }
}

c_fn void curl_mime_free(curl_mime * mime) {
  curl_mimepart * part;
  if (!mime)
    return;
  mime_subparts_unbind(mime);
  while (mime) {
    part = mime->firstpart;
    if (part) {
      mime->firstpart = part->nextpart;
      if (part->kind == MIMEKIND_MULTIPART && part->arg && part->freefunc == mime_subparts_free) {
        curl_mime * subparts = (curl_mime *)part->arg;
        part->freefunc = ((void *)0);
        cleanup_part_content(part);
        subparts->parent = mime->parent;
        mime->parent = (curl_mimepart *)subparts;
      }
      Curl_mime_cleanpart(part);
      Curl_cfree(part);
    } else {
      curl_mime * parent = (curl_mime *)mime->parent;
      Curl_cfree(mime);
      mime = parent;
    }
  }
}

c_fn static _Bool mime_is_too_deep(const curl_mimepart * part, size_t call_depth) {
  do {
  } while (0);
  if (++call_depth > 40)
    return 1;
  if (part->kind == MIMEKIND_MULTIPART && part->arg) {
    const curl_mime * mime = (const curl_mime *)part->arg;
    const curl_mimepart * s;
    for (s = mime->firstpart; s; s = s->nextpart) {
      if (mime_is_too_deep(s, call_depth))
        return 1;
    }
  }
  return 0;
}

c_fn static CURLcode mime_duppart(struct Curl_easy * data, curl_mimepart * dst, const curl_mimepart * src, size_t call_depth) {
  curl_mime * mime;
  curl_mimepart * d;
  const curl_mimepart * s;
  CURLcode result = CURLE_OK;
  do {
  } while (0);
  do {
  } while (0);
  if (++call_depth > 40)
    return CURLE_TOO_LARGE;
  switch (src->kind) {
  case MIMEKIND_NONE:
    break;
  case MIMEKIND_DATA:
    result = curl_mime_data(dst, src->data, (size_t)src->datasize);
  break;
  case MIMEKIND_FILE:
    result = curl_mime_filedata(dst, src->data);
  if (result == CURLE_READ_ERROR)
    result = CURLE_OK;
  break;
  case MIMEKIND_CALLBACK:
    result = curl_mime_data_cb(dst, src->datasize, src->readfunc, src->seekfunc, src->freefunc, src->arg);
  break;
  case MIMEKIND_MULTIPART:
    mime = curl_mime_init(data);
  result = mime ? curl_mime_subparts(dst, mime) : CURLE_OUT_OF_MEMORY;
  for (s = ((curl_mime *)src->arg)->firstpart; !result && s; s = s->nextpart) {
    d = curl_mime_addpart(mime);
    result = d ? mime_duppart(data, d, s, call_depth) : CURLE_OUT_OF_MEMORY;
  }
  break;
  default:
    do {
    } while (0);
  result = CURLE_BAD_FUNCTION_ARGUMENT;
  break;
  }
  if (!result && src->userheaders) {
    struct curl_slist * hdrs = Curl_slist_duplicate(src->userheaders);
    if (!hdrs)
      result = CURLE_OUT_OF_MEMORY;
    else {
      result = curl_mime_headers(dst, hdrs, 1);
      if (result)
        curl_slist_free_all(hdrs);
    }
  }
  if (!result) {
    dst->encoder = src->encoder;
    result = curl_mime_type(dst, src->mimetype);
  }
  if (!result)
    result = curl_mime_name(dst, src->name);
  if (!result)
    result = curl_mime_filename(dst, src->filename);
  if (result)
    Curl_mime_cleanpart(dst);
  return result;
}

c_fn CURLcode Curl_mime_duppart(struct Curl_easy * data, curl_mimepart * dst, const curl_mimepart * src) {
  if (!dst || !src)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (mime_is_too_deep(src, 0))
    return CURLE_TOO_LARGE;
  return mime_duppart(data, dst, src, 0);
}

c_fn curl_mime * curl_mime_init(void * easy) {
  curl_mime * mime = Curl_cmalloc((sizeof((*mime))));
  if (mime) {
    mime->parent = ((void *)0);
    mime->firstpart = ((void *)0);
    mime->lastpart = ((void *)0);
    memset(mime->boundary, '-', 24);
    if (Curl_rand_alnum(easy, (unsigned char *)&mime->boundary[24], 22 + 1)) {
      Curl_cfree(mime);
      return ((void *)0);
    }
    mimesetstate(&mime->state, MIMESTATE_BEGIN, ((void *)0));
  }
  return mime;
}

c_fn void Curl_mime_initpart(curl_mimepart * part) {
  memset(part, 0, (sizeof((*part))));
  part->lastreadstatus = 1;
  mimesetstate(&part->state, MIMESTATE_BEGIN, ((void *)0));
}

c_fn curl_mimepart * curl_mime_addpart(curl_mime * mime) {
  curl_mimepart * part;
  if (!mime)
    return ((void *)0);
  part = Curl_cmalloc((sizeof((*part))));
  if (part) {
    Curl_mime_initpart(part);
    part->parent = mime;
    if (mime->lastpart)
      mime->lastpart->nextpart = part;
    else
      mime->firstpart = part;
    mime->lastpart = part;
  }
  return part;
}

c_fn CURLcode curl_mime_name(curl_mimepart * part, const char * name) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  do {
    Curl_cfree(part->name);
    (part->name) = ((void *)0);
  } while (0);
  if (name) {
    part->name = Curl_cstrdup(name);
    if (!part->name)
      return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn CURLcode curl_mime_filename(curl_mimepart * part, const char * filename) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  do {
    Curl_cfree(part->filename);
    (part->filename) = ((void *)0);
  } while (0);
  if (filename) {
    part->filename = Curl_cstrdup(filename);
    if (!part->filename)
      return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn CURLcode curl_mime_data(curl_mimepart * part, const char * data, size_t datasize) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  cleanup_part_content(part);
  if (data) {
    if (datasize == ((size_t)-1))
      datasize = strlen(data);
    part->data = curlx_memdup0(data, datasize);
    if (!part->data)
      return CURLE_OUT_OF_MEMORY;
    part->datasize = datasize;
    part->readfunc = mime_mem_read;
    part->seekfunc = mime_mem_seek;
    part->freefunc = mime_mem_free;
    part->flags |= (1 << 2);
    part->kind = MIMEKIND_DATA;
  }
  return CURLE_OK;
}

c_fn CURLcode curl_mime_filedata(curl_mimepart * part, const char * filename) {
  CURLcode result = CURLE_OK;
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  cleanup_part_content(part);
  if (filename) {
    char * base;
    struct stat sbuf;
    if (stat(filename, &sbuf))
      result = CURLE_READ_ERROR;
    else {
      part->data = Curl_cstrdup(filename);
      if (!part->data)
        result = CURLE_OUT_OF_MEMORY;
      else {
        part->datasize = -1;
        if ((((sbuf.st_mode)) & 61440) == (32768)) {
          part->datasize = sbuf.st_size;
          part->seekfunc = mime_file_seek;
        }
        part->readfunc = mime_file_read;
        part->freefunc = mime_file_free;
        part->kind = MIMEKIND_FILE;
        base = strippath(filename);
        if (!base)
          result = CURLE_OUT_OF_MEMORY;
        else {
          result = curl_mime_filename(part, base);
          Curl_cfree(base);
        }
      }
    }
  }
  return result;
}

c_fn CURLcode curl_mime_type(curl_mimepart * part, const char * mimetype) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  do {
    Curl_cfree(part->mimetype);
    (part->mimetype) = ((void *)0);
  } while (0);
  if (mimetype) {
    part->mimetype = Curl_cstrdup(mimetype);
    if (!part->mimetype)
      return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_global static const struct mime_encoder encoders[6] = { { "binary", encoder_nop_read, encoder_nop_size }, { "8bit", encoder_nop_read, encoder_nop_size }, { "7bit", encoder_7bit_read, encoder_nop_size }, { "base64", encoder_base64_read, encoder_base64_size }, { "quoted-printable", encoder_qp_read, encoder_qp_size }, { 0, 0, 0 } };

c_fn CURLcode curl_mime_encoder(curl_mimepart * part, const char * encoding) {
  CURLcode result = CURLE_BAD_FUNCTION_ARGUMENT;
  const struct mime_encoder * mep;
  if (!part)
    return result;
  part->encoder = ((void *)0);
  if (!encoding)
    return CURLE_OK;
  for (mep = encoders; mep->name; mep++)
    if (curl_strequal(encoding, mep->name)) {
      part->encoder = mep;
      result = CURLE_OK;
    }
  return result;
}

c_fn CURLcode curl_mime_headers(curl_mimepart * part, struct curl_slist * headers, int take_ownership) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (part->flags & (1 << 0)) {
    if (part->userheaders != headers)
      curl_slist_free_all(part->userheaders);
    part->flags &= ~(unsigned int)(1 << 0);
  }
  part->userheaders = headers;
  if (headers && take_ownership)
    part->flags |= (1 << 0);
  return CURLE_OK;
}

c_fn CURLcode curl_mime_data_cb(curl_mimepart * part, curl_off_t datasize, curl_read_callback readfunc, curl_seek_callback seekfunc, curl_free_callback freefunc, void * arg) {
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  cleanup_part_content(part);
  if (readfunc) {
    part->readfunc = readfunc;
    part->seekfunc = seekfunc;
    part->freefunc = freefunc;
    part->arg = arg;
    part->datasize = datasize;
    part->kind = MIMEKIND_CALLBACK;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_mime_set_subparts(curl_mimepart * part, curl_mime * subparts, int take_ownership) {
  curl_mime * root;
  if (!part)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (part->kind == MIMEKIND_MULTIPART && part->arg == subparts)
    return CURLE_OK;
  if (!subparts)
    cleanup_part_content(part);
  else {
    if (subparts->parent)
      return CURLE_BAD_FUNCTION_ARGUMENT;
    root = part->parent;
    if (root) {
      while (root->parent && root->parent->parent)
        root = root->parent->parent;
      if (subparts == root) {
        return CURLE_BAD_FUNCTION_ARGUMENT;
      }
    }
    if (mime_subparts_seek(subparts, (curl_off_t)0, 0) != 0)
      return CURLE_SEND_FAIL_REWIND;
    cleanup_part_content(part);
    subparts->parent = part;
    part->seekfunc = mime_subparts_seek;
    part->freefunc = take_ownership ? mime_subparts_free : mime_subparts_unbind;
    part->arg = subparts;
    part->datasize = -1;
    part->kind = MIMEKIND_MULTIPART;
  }
  return CURLE_OK;
}

c_fn CURLcode curl_mime_subparts(curl_mimepart * part, curl_mime * subparts) {
  return Curl_mime_set_subparts(part, subparts, 1);
}

c_fn size_t Curl_mime_read(char * buffer, size_t size, size_t nitems, void * instream) {
  curl_mimepart * part = (curl_mimepart *)instream;
  size_t ret;
  _Bool hasread;
  (void)size;
  do {
    hasread = 0;
    ret = readback_part(part, buffer, nitems, &hasread);
  } while (ret == ((size_t)-2));
  return ret;
}

c_fn static CURLcode mime_rewind(curl_mimepart * part) {
  return mime_part_rewind(part) == 0 ? CURLE_OK : CURLE_SEND_FAIL_REWIND;
}

c_fn static size_t slist_size(struct curl_slist * s, size_t overhead, const char * skip, size_t skiplen) {
  size_t size = 0;
  for (; s; s = s->next)
    if (!skip || !match_header(s, skip, skiplen))
      size += strlen(s->data) + overhead;
  return size;
}

c_fn static curl_off_t multipart_size(curl_mime * mime) {
  curl_off_t size;
  curl_off_t boundarysize;
  curl_mimepart * part;
  if (!mime)
    return 0;
  boundarysize = 4 + (24 + 22) + 2;
  size = boundarysize;
  for (part = mime->firstpart; part; part = part->nextpart) {
    curl_off_t sz = mime_size(part);
    if (sz < 0)
      size = sz;
    if (size >= 0) {
      if (sz > 9223372036854775807L - boundarysize || size > 9223372036854775807L - (boundarysize + sz))
        size = -1;
      else
        size += boundarysize + sz;
    }
  }
  return size;
}

c_fn static curl_off_t mime_size(curl_mimepart * part) {
  curl_off_t size;
  if (part->kind == MIMEKIND_MULTIPART)
    part->datasize = multipart_size(part->arg);
  size = part->datasize;
  if (part->encoder)
    size = part->encoder->sizefunc(part);
  if (size >= 0 && !(part->flags & (1 << 1))) {
    size_t hdrsize = slist_size(part->curlheaders, 2, ((void *)0), 0);
    size_t uhdrsize = slist_size(part->userheaders, 2, "Content-Type", ((sizeof(("Content-Type"))) - 1));
    if (hdrsize > (size_t)(9223372036854775807L - size))
      return -1;
    size += (curl_off_t)hdrsize;
    if (uhdrsize > (size_t)(9223372036854775807L - size))
      return -1;
    size += (curl_off_t)uhdrsize;
    if (size > 9223372036854775807L - 2)
      return -1;
    size += 2;
  }
  return size;
}

c_fn CURLcode Curl_mime_add_header(struct curl_slist * * slp, const char * fmt, ...) {
  struct curl_slist * hdr = ((void *)0);
  char * s = ((void *)0);
  va_list ap;
  __builtin_va_start(ap, fmt);
  s = curl_mvaprintf(fmt, ap);
  __builtin_va_end(ap);
  if (s) {
    hdr = Curl_slist_append_nodup(*slp, s);
    if (hdr)
      *slp = hdr;
    else
      Curl_cfree(s);
  }
  return hdr ? CURLE_OK : CURLE_OUT_OF_MEMORY;
}

c_fn static CURLcode add_content_type(struct curl_slist * * slp, const char * type, const char * boundary) {
  return Curl_mime_add_header(slp, "Content-Type: %s%s%s", type, boundary ? "; boundary=" : "", boundary ? boundary : "");
}

c_fwd struct ContentType;

c_struct ContentType {
  const char * extension;
  const char * type;
};

c_fn const char * Curl_mime_contenttype(const char * filename) {
  static const struct ContentType ctts[10] = {
    { ".gif", "image/gif" }, { ".jpg", "image/jpeg" }, { ".jpeg", "image/jpeg" }, { ".png", "image/png" }, { ".svg", "image/svg+xml" }, { ".txt", "text/plain" }, { ".htm", "text/html" }, { ".html", "text/html" },
    { ".pdf", "application/pdf" }, { ".xml", "application/xml" }
  };
  if (filename) {
    size_t len1 = strlen(filename);
    const char * nameend = filename + len1;
    unsigned int i;
    for (i = 0; i < ((sizeof((ctts))) / (sizeof(((ctts)[0])))); i++) {
      size_t len2 = strlen(ctts[i].extension);
      if (len1 >= len2 && curl_strequal(nameend - len2, ctts[i].extension))
        return ctts[i].type;
    }
  }
  return ((void *)0);
}

c_fn static _Bool content_type_match(const char * contenttype, const char * target, size_t len) {
  if (contenttype && curl_strnequal(contenttype, target, len))
    switch (contenttype[len]) {
    case '\x00':
    case '\x09':
    case '\x0d':
    case '\x0a':
    case ' ':
    case ';':
      return 1;
    }
  return 0;
}

c_fn static CURLcode add_content_disposition(struct Curl_easy * data, curl_mimepart * part, const char * disposition, const char * contenttype, enum mimestrategy strategy) {
  if (!disposition && (part->filename || part->name || (contenttype && !curl_strnequal(contenttype, "multipart/", 10))))
    disposition = "attachment";
  if (disposition && curl_strequal(disposition, "attachment") && !part->name && !part->filename)
    disposition = ((void *)0);
  if (disposition) {
    CURLcode result = CURLE_OK;
    char * name = ((void *)0);
    char * filename = ((void *)0);
    _Bool backslash = (strategy == MIMESTRATEGY_MAIL) || (data && data->set.mime_formescape);
    if (backslash && ((part->name && part->name[strcspn(part->name, "\x0d\x0a")]) || (part->filename && part->filename[strcspn(part->filename, "\x0d\x0a")])))
      return CURLE_BAD_FUNCTION_ARGUMENT;
    if (part->name) {
      name = escape_string(data, part->name, strategy);
      if (!name)
        return CURLE_OUT_OF_MEMORY;
    }
    if (part->filename) {
      filename = escape_string(data, part->filename, strategy);
      if (!filename)
        result = CURLE_OUT_OF_MEMORY;
    }
    if (!result)
      result = Curl_mime_add_header(&part->curlheaders, "Content-Disposition: %s%s%s%s%s%s%s", disposition, name ? "; name=\"" : "", name ? name : "", name ? "\"" : "", filename ? "; filename=\"" : "", filename ? filename : "", filename ? "\"" : "");
    do {
      Curl_cfree(name);
      (name) = ((void *)0);
    } while (0);
    do {
      Curl_cfree(filename);
      (filename) = ((void *)0);
    } while (0);
    if (result)
      return result;
  }
  return CURLE_OK;
}

c_fn static CURLcode mime_prepare_headers(struct Curl_easy * data, curl_mimepart * part, const char * contenttype, const char * disposition, enum mimestrategy strategy, size_t call_depth) {
  curl_mime * mime = ((void *)0);
  const char * boundary = ((void *)0);
  char * customct;
  const char * cte = ((void *)0);
  CURLcode result = CURLE_OK;
  if (++call_depth > 40)
    return CURLE_TOO_LARGE;
  curl_slist_free_all(part->curlheaders);
  part->curlheaders = ((void *)0);
  if (part->state.state == MIMESTATE_CURLHEADERS)
    mimesetstate(&part->state, MIMESTATE_CURLHEADERS, ((void *)0));
  customct = part->mimetype;
  if (!customct)
    customct = search_header(part->userheaders, "Content-Type", ((sizeof(("Content-Type"))) - 1));
  if (customct)
    contenttype = customct;
  if (!contenttype) {
    switch (part->kind) {
    case MIMEKIND_MULTIPART:
      contenttype = "multipart/mixed";
    break;
    case MIMEKIND_FILE:
      contenttype = Curl_mime_contenttype(part->filename);
    if (!contenttype)
      contenttype = Curl_mime_contenttype(part->data);
    if (!contenttype && part->filename)
      contenttype = "application/octet-stream";
    break;
    default:
      contenttype = Curl_mime_contenttype(part->filename);
    break;
    }
  }
  if (part->kind == MIMEKIND_MULTIPART) {
    mime = (curl_mime *)part->arg;
    if (mime)
      boundary = mime->boundary;
  } else
    if (contenttype && !customct && content_type_match(contenttype, "text/plain", ((sizeof(("text/plain"))) - 1)) && (strategy == MIMESTRATEGY_MAIL || !part->filename))
      contenttype = ((void *)0);
  if (!search_header(part->userheaders, "Content-Disposition", ((sizeof(("Content-Disposition"))) - 1))) {
    result = add_content_disposition(data, part, disposition, contenttype, strategy);
    if (result)
      return result;
  }
  if (contenttype) {
    result = add_content_type(&part->curlheaders, contenttype, boundary);
    if (result)
      return result;
  }
  if (!search_header(part->userheaders, "Content-Transfer-Encoding", ((sizeof(("Content-Transfer-Encoding"))) - 1))) {
    if (part->encoder)
      cte = part->encoder->name;
    else
      if (contenttype && strategy == MIMESTRATEGY_MAIL && part->kind != MIMEKIND_MULTIPART)
        cte = "8bit";
    if (cte) {
      result = Curl_mime_add_header(&part->curlheaders, "Content-Transfer-Encoding: %s", cte);
      if (result)
        return result;
    }
  }
  if (part->state.state == MIMESTATE_CURLHEADERS)
    mimesetstate(&part->state, MIMESTATE_CURLHEADERS, part->curlheaders);
  if (part->kind == MIMEKIND_MULTIPART && mime) {
    curl_mimepart * subpart;
    disposition = ((void *)0);
    if (content_type_match(contenttype, "multipart/form-data", ((sizeof(("multipart/form-data"))) - 1)))
      disposition = "form-data";
    for (subpart = mime->firstpart; subpart; subpart = subpart->nextpart) {
      result = mime_prepare_headers(data, subpart, ((void *)0), disposition, strategy, call_depth);
      if (result)
        return result;
    }
  }
  return result;
}

c_fn CURLcode Curl_mime_prepare_headers(struct Curl_easy * data, curl_mimepart * part, const char * contenttype, const char * disposition, enum mimestrategy strategy) {
  return mime_prepare_headers(data, part, contenttype, disposition, strategy, 0);
}

c_fn static void mime_unpause(curl_mimepart * part) {
  if (part) {
    if (part->lastreadstatus == 268435457)
      part->lastreadstatus = 1;
    if (part->kind == MIMEKIND_MULTIPART) {
      curl_mime * mime = (curl_mime *)part->arg;
      if (mime) {
        curl_mimepart * subpart;
        for (subpart = mime->firstpart; subpart; subpart = subpart->nextpart)
          mime_unpause(subpart);
      }
    }
  }
}

c_struct cr_mime_ctx {
  struct Curl_creader super;
  curl_mimepart * part;
  curl_off_t total_len;
  curl_off_t read_len;
  CURLcode error_result;
  struct bufq tmpbuf;
  curl_bit seen_eos : 1;
  curl_bit errored : 1;
};

c_fn static CURLcode cr_mime_init(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_mime_ctx * ctx = reader->ctx;
  (void)data;
  ctx->total_len = -1;
  ctx->read_len = 0;
  Curl_bufq_init2(&ctx->tmpbuf, 1024, 1, (1 << 1));
  return CURLE_OK;
}

c_fn static void cr_mime_close(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_mime_ctx * ctx = reader->ctx;
  (void)data;
  Curl_bufq_free(&ctx->tmpbuf);
}

c_fn static CURLcode cr_mime_read(struct Curl_easy * data, struct Curl_creader * reader, char * buf, size_t blen, size_t * pnread, _Bool * peos) {
  struct cr_mime_ctx * ctx = reader->ctx;
  CURLcode result = CURLE_OK;
  size_t nread;
  char tmp[256];
  if (ctx->errored) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "cr_mime_read(len=%zu) is errored -> %d, eos=0", blen, (int)ctx->error_result);
    } while (0);
    *pnread = 0;
    *peos = 0;
    return ctx->error_result;
  }
  if (ctx->seen_eos) {
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "cr_mime_read(len=%zu) seen eos -> 0, eos=1", blen);
    } while (0);
    *pnread = 0;
    *peos = 1;
    return CURLE_OK;
  }
  if (ctx->total_len >= 0) {
    curl_off_t remain = ctx->total_len - ctx->read_len;
    if (remain <= 0)
      blen = 0;
    else
      if (remain < (curl_off_t)blen)
        blen = (size_t)remain;
  }
  if (!Curl_bufq_is_empty(&ctx->tmpbuf)) {
    result = Curl_bufq_read(&ctx->tmpbuf, (unsigned char *)buf, blen, &nread);
    if (result) {
      ctx->errored = 1;
      ctx->error_result = result;
      return result;
    }
  } else
    if (blen <= 4) {
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
          Curl_trc_read(data, "cr_mime_read(len=%zu), small read, using tmp", blen);
      } while (0);
      nread = Curl_mime_read(tmp, 1, (sizeof((tmp))), ctx->part);
      if (nread <= (sizeof((tmp)))) {
        size_t n;
        result = Curl_bufq_write(&ctx->tmpbuf, (unsigned char *)tmp, nread, &n);
        if (result) {
          ctx->errored = 1;
          ctx->error_result = result;
          return result;
        }
        result = Curl_bufq_cread(&ctx->tmpbuf, buf, blen, &nread);
        if (result) {
          ctx->errored = 1;
          ctx->error_result = result;
          return result;
        }
      }
    } else
      nread = Curl_mime_read(buf, 1, blen, ctx->part);
  do {
    if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
      Curl_trc_read(data, "cr_mime_read(len=%zu), mime_read() -> %zu", blen, nread);
  } while (0);
  switch (nread) {
  case 0:
    if ((ctx->total_len >= 0) && (ctx->read_len < ctx->total_len)) {
      Curl_failf(data, "client mime read EOF fail, only %ld/%ld of needed bytes read", ctx->read_len, ctx->total_len);
      return CURLE_READ_ERROR;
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
    do {
      if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_read)->log_level >= 1))
        Curl_trc_read(data, "cr_mime_read(len=%zu), paused by callback", blen);
    } while (0);
  *pnread = 0;
  *peos = 0;
  result = Curl_xfer_pause_send(data, 1);
  break;
  case ((size_t)-2):
  case ((size_t)-1):
    Curl_failf(data, "read error getting mime data");
  *pnread = 0;
  *peos = 0;
  ctx->errored = 1;
  ctx->error_result = CURLE_READ_ERROR;
  result = CURLE_READ_ERROR;
  break;
  default:
    if (nread > blen) {
      Curl_failf(data, "read function returned funny value");
      *pnread = 0;
      *peos = 0;
      ctx->errored = 1;
      ctx->error_result = CURLE_READ_ERROR;
      return CURLE_READ_ERROR;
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
      Curl_trc_read(data, "cr_mime_read(len=%zu, total=%ld, read=%ld) -> %d, %zu, %d", blen, ctx->total_len, ctx->read_len, (int)result, *pnread, *peos);
  } while (0);
  return result;
}

c_fn static _Bool cr_mime_needs_rewind(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_mime_ctx * ctx = reader->ctx;
  (void)data;
  return ctx->read_len > 0;
}

c_fn static curl_off_t cr_mime_total_length(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_mime_ctx * ctx = reader->ctx;
  (void)data;
  return ctx->total_len;
}

c_fn static CURLcode cr_mime_resume_from(struct Curl_easy * data, struct Curl_creader * reader, curl_off_t offset) {
  struct cr_mime_ctx * ctx = reader->ctx;
  if (offset > 0) {
    curl_off_t passed = 0;
    do {
      char scratch[4096];
      size_t readthisamountnow = (offset - passed > (curl_off_t)(sizeof((scratch)))) ? (sizeof((scratch))) : curlx_sotouz(offset - passed);
      size_t nread;
      nread = Curl_mime_read(scratch, 1, readthisamountnow, ctx->part);
      passed += (curl_off_t)nread;
      if ((nread == 0) || (nread > readthisamountnow)) {
        Curl_failf(data, "Could only read %ld bytes from the mime post", passed);
        return CURLE_READ_ERROR;
      }
    } while (passed < offset);
    if (ctx->total_len > 0) {
      ctx->total_len -= offset;
      if (ctx->total_len <= 0) {
        Curl_failf(data, "Mime post already completely uploaded");
        return CURLE_PARTIAL_FILE;
      }
    }
  }
  return CURLE_OK;
}

c_fn static CURLcode cr_mime_cntrl(struct Curl_easy * data, struct Curl_creader * reader, Curl_creader_cntrl opcode) {
  struct cr_mime_ctx * ctx = reader->ctx;
  switch (opcode) {
  case CURL_CRCNTRL_REWIND:
    {
      CURLcode result = mime_rewind(ctx->part);
      if (result)
        Curl_failf(data, "Cannot rewind mime/post data");
      return result;
    }
  case CURL_CRCNTRL_UNPAUSE:
    mime_unpause(ctx->part);
  break;
  case CURL_CRCNTRL_CLEAR_EOS:
    ctx->seen_eos = 0;
  break;
  default:
    break;
  }
  return CURLE_OK;
}

c_fn static _Bool cr_mime_is_paused(struct Curl_easy * data, struct Curl_creader * reader) {
  struct cr_mime_ctx * ctx = reader->ctx;
  (void)data;
  return ctx->part && ctx->part->lastreadstatus == 268435457;
}

c_global static const struct Curl_crtype cr_mime = {
  "cr-mime", cr_mime_init, cr_mime_read, cr_mime_close, cr_mime_needs_rewind, cr_mime_total_length, cr_mime_resume_from, cr_mime_cntrl,
  cr_mime_is_paused, Curl_creader_def_done, (sizeof(struct cr_mime_ctx))
};

c_fn CURLcode Curl_creader_set_mime(struct Curl_easy * data, curl_mimepart * part) {
  struct Curl_creader * r;
  struct cr_mime_ctx * ctx;
  CURLcode result;
  result = Curl_creader_create(&r, data, &cr_mime, CURL_CR_CLIENT);
  if (result)
    return result;
  ctx = r->ctx;
  ctx->part = part;
  result = mime_rewind(ctx->part);
  if (result) {
    Curl_creader_free(data, r);
    return result;
  }
  ctx->total_len = mime_size(ctx->part);
  return Curl_creader_set(data, r);
}

c_tu_end sourceTU

end Curl.Lib.Mime
