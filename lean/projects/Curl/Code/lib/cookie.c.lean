import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Cookie

open C99

c_tu_begin sourceTU "lib/cookie.c"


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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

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

c_global extern FILE * stdin;

c_global extern FILE * stdout;

c_pp "extern int rename(const char *, const char *) __attribute__((nothrow));"
c_proto extern int rename(const char * __old, const char * __new);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __asm__(\"fopen64\") __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern void * memrchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memrchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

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

c_pp "extern int fstat(int, struct stat *) __asm__(\"fstat64\") __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_typedef unsigned int curl_bit;

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_malloc_callback Curl_cmalloc;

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

c_pp "int curl_strequal(const char *, const char *) __attribute__((visibility(\"default\")));"
c_proto int curl_strequal(const char * s1, const char * s2);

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

c_typedef enum { CURL_LOCK_DATA_NONE = 0, CURL_LOCK_DATA_SHARE, CURL_LOCK_DATA_COOKIE, CURL_LOCK_DATA_DNS, CURL_LOCK_DATA_SSL_SESSION, CURL_LOCK_DATA_CONNECT, CURL_LOCK_DATA_PSL, CURL_LOCK_DATA_HSTS, CURL_LOCK_DATA_LAST } curl_lock_data;

c_typedef enum { CURL_LOCK_ACCESS_NONE = 0, CURL_LOCK_ACCESS_SHARED = 1, CURL_LOCK_ACCESS_SINGLE = 2, CURL_LOCK_ACCESS_LAST } curl_lock_access;

c_typedef void (*curl_lock_function)(CURL *, curl_lock_data, curl_lock_access, void *);

c_typedef void (*curl_unlock_function)(CURL *, curl_lock_data, void *);

c_typedef enum { CURLSHE_OK, CURLSHE_BAD_OPTION, CURLSHE_IN_USE, CURLSHE_INVALID, CURLSHE_NOMEM, CURLSHE_NOT_BUILT_IN, CURLSHE_LAST } CURLSHcode;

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

c_pp "int curl_mfprintf(FILE *, const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_mfprintf(FILE * fd, const char * format, ...);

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

c_proto void Curl_llist_init(struct Curl_llist * l, Curl_llist_dtor dtor);

c_proto void Curl_llist_append(struct Curl_llist * list, const void * p, struct Curl_llist_node * ne);

c_proto void Curl_node_remove(struct Curl_llist_node * e);

c_proto void Curl_llist_destroy(struct Curl_llist * list, void * user);

c_proto struct Curl_llist_node * Curl_llist_head(const struct Curl_llist * list);

c_proto size_t Curl_llist_count(const struct Curl_llist * list);

c_proto void * Curl_node_elem(const struct Curl_llist_node * n);

c_proto struct Curl_llist_node * Curl_node_next(const struct Curl_llist_node * n);

c_struct Cookie {
  struct Curl_llist_node node;
  struct Curl_llist_node getnode;
  char * name;
  char * value;
  char * path;
  char * domain;
  curl_off_t expires;
  unsigned int creationtime;
  curl_bit tailmatch : 1;
  curl_bit secure : 1;
  curl_bit livecookie : 1;
  curl_bit httponly : 1;
  curl_bit prefix_secure : 1;
  curl_bit prefix_host : 1;
  char buf[1];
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

c_proto _Bool Curl_secure_context(struct Curl_easy * data, const char * host, const size_t hlen);

c_proto CURLcode Curl_cookie_add(struct Curl_easy * data, struct CookieInfo * ci, const char * lineptr, const char * domain, const char * path, const int flags);

c_proto CURLcode Curl_cookie_getlist(struct Curl_easy * data, _Bool * okay, const char * hostp, struct Curl_llist * list);

c_proto void Curl_cookie_clearall(struct CookieInfo * ci);

c_proto void Curl_cookie_clearsess(struct CookieInfo * ci);

c_proto void Curl_flush_cookies(struct Curl_easy * data, _Bool cleanup);

c_proto void Curl_cookie_cleanup(struct CookieInfo * ci);

c_proto struct CookieInfo * Curl_cookie_init(void);

c_proto struct curl_slist * Curl_cookie_list(struct Curl_easy * data);

c_proto CURLcode Curl_cookie_loadfiles(struct Curl_easy * data, int flags);

c_proto void Curl_cookie_run(struct Curl_easy * data);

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

c_proto char * curlx_dyn_ptr(const struct dynbuf * s);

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

c_proto void curlx_str_init(struct Curl_str * out);

c_proto void curlx_str_assign(struct Curl_str * out, const char * str, size_t len);

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_proto int curlx_str_cmp(struct Curl_str * str, const char * check);

c_proto int curlx_str_nudge(struct Curl_str * str, size_t num);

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

c_proto _Bool Curl_host_is_ipnum(const char * hostname);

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

c_fwd struct Curl_share;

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

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto _Bool Curl_xfer_is_secure(struct Curl_easy * data);

c_proto struct curl_slist * Curl_slist_append_nodup(struct curl_slist * list, const char * data);

c_fwd struct Curl_ssl_scache;

c_struct Curl_share {
  unsigned int magic;
  unsigned int specifier;
  curl_refcount ref_count;
  pthread_mutex_t lock;
  int has_been_shared;
  curl_lock_function lockfunc;
  curl_unlock_function unlockfunc;
  void * clientdata;
  struct Curl_easy * admin;
  struct cpool cpool;
  struct Curl_dnscache dnscache;
  struct CookieInfo * cookies;
  struct hsts * hsts;
  struct Curl_ssl_scache * ssl_scache;
};

c_proto CURLSHcode Curl_share_lock(struct Curl_easy * data, curl_lock_data type, curl_lock_access accesstype);

c_proto CURLSHcode Curl_share_unlock(struct Curl_easy * data, curl_lock_data type);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto CURLcode Curl_fopen(struct Curl_easy * data, const char * filename, FILE * * fh, char * * tempname);

c_proto CURLcode Curl_get_line(struct dynbuf * buf, FILE * input, _Bool * eof);

c_proto int Curl_getdate_capped(const char * p, time_t * tp);

c_struct tempcookie {
  struct Curl_str name;
  struct Curl_str value;
  struct Curl_str domain;
  struct Curl_str path;
  curl_off_t expires;
  curl_bit tailmatch : 1;
  curl_bit secure : 1;
  curl_bit httponly : 1;
  curl_bit prefix_secure : 1;
  curl_bit prefix_host : 1;
};

c_fn static void cap_expires(time_t now, struct tempcookie * co) {
  if (co->expires && (9223372036854775807L - (400 * 24 * 3600) - 30) > now) {
    timediff_t cap = now + (400 * 24 * 3600);
    if (co->expires > cap) {
      cap += 30;
      co->expires = (cap / 60) * 60;
    }
  }
}

c_fn static _Bool cookie_tailmatch(const char * cookie_domain, const size_t cookie_domain_len, const char * hostname, const size_t hostname_len) {
  if (hostname_len < cookie_domain_len)
    return 0;
  if (!curl_strnequal(cookie_domain, hostname + hostname_len - cookie_domain_len, cookie_domain_len))
    return 0;
  if (hostname_len == cookie_domain_len)
    return 1;
  if ('.' == *(hostname + hostname_len - cookie_domain_len - 1))
    return 1;
  return 0;
}

c_fn static _Bool pathmatch(const char * cookie_path, const char * uri_path) {
  size_t cookie_path_len;
  size_t uri_path_len;
  _Bool ret = 0;
  cookie_path_len = strlen(cookie_path);
  if (cookie_path_len == 1) {
    return 1;
  }
  if (strlen(uri_path) == 0 || uri_path[0] != '/')
    uri_path = "/";
  uri_path_len = strlen(uri_path);
  if (uri_path_len < cookie_path_len)
    goto pathmatched;
  if (strncmp(cookie_path, uri_path, cookie_path_len))
    goto pathmatched;
  if (cookie_path_len == uri_path_len) {
    ret = 1;
    goto pathmatched;
  }
  if (uri_path[cookie_path_len] == '/') {
    ret = 1;
    goto pathmatched;
  }
  pathmatched:
  return ret;
}

c_fn static const char * get_top_domain(const struct Curl_str * domain, size_t * outlen) {
  size_t len = ((domain)->len);
  const char * first = ((void *)0);
  const char * last;
  const char * domainp = ((domain)->str);
  if (len) {
    last = memrchr(domainp, '.', len);
    if (last) {
      first = memrchr(domainp, '.', (last - domainp));
      if (first)
        len -= (++first - domainp);
    }
  }
  if (outlen)
    *outlen = len;
  return first ? first : domainp;
}

c_fn static size_t cookie_hash_domain(const char * domain, const size_t len) {
  const char * end = domain + len;
  size_t h = 5381;
  while (domain < end) {
    size_t j = (size_t)Curl_raw_toupper(*domain++);
    h += h << 5;
    h ^= j;
  }
  return (h % 63);
}

c_fn static size_t cookiehash(const struct Curl_str * domain) {
  const char * top;
  size_t len;
  if (!((domain)->len))
    return 0;
  top = get_top_domain(domain, &len);
  return cookie_hash_domain(top, len);
}

c_fn static void sanitize_cookie_path(struct Curl_str * dest, const char * cookie_path, size_t len) {
  if (len && (cookie_path[0] == '"')) {
    cookie_path++;
    len.-;
    if (len && (cookie_path[len - 1] == '"'))
      len.-;
  }
  if (!len || (cookie_path[0] != '/'))
    curlx_str_assign(dest, "/", 1);
  else {
    if (len > 1 && cookie_path[len - 1] == '/')
      len.-;
    curlx_str_assign(dest, cookie_path, len);
  }
}

c_fn static void strstore(struct Curl_str * dest, const char * str, size_t len) {
  do {
  } while (0);
  curlx_str_assign(dest, str, len);
}

c_fn static void remove_expired(struct CookieInfo * ci) {
  struct Cookie * co;
  curl_off_t now;
  unsigned int i;
  if (!ci->numcookies)
    return;
  now = (curl_off_t)time(((void *)0));
  if (now < ci->next_expiration && ci->next_expiration != 9223372036854775807L)
    return;
  else
    ci->next_expiration = 9223372036854775807L;
  for (i = 0; i < 63; i++) {
    struct Curl_llist_node * n;
    struct Curl_llist_node * e = ((void *)0);
    for (n = Curl_llist_head(&ci->cookielist[i]); n; n = e) {
      co = Curl_node_elem(n);
      e = Curl_node_next(n);
      if (co->expires) {
        if (co->expires < now) {
          Curl_node_remove(n);
          Curl_cfree(co);
          ci->numcookies.-;
        } else
          if (co->expires < ci->next_expiration)
            ci->next_expiration = co->expires;
      }
    }
  }
}

c_fn static _Bool bad_domain(const char * domain, size_t len) {
  if ((len == 9) && curl_strnequal(domain, "localhost", 9))
    return 0;
  else {
    const char * dot = (const void *)(memchr(domain, '.', len));
    if (dot) {
      size_t i = dot - domain;
      if ((len - i) > 1)
        return 0;
    }
  }
  return 1;
}

c_fn static _Bool invalid_octets(const char * ptr, size_t len) {
  const unsigned char * p = (const unsigned char *)ptr;
  while (len.-) {
    if ((*p < 32) || (*p == 127))
      return 1;
    p++;
  }
  return 0;
}

c_fn static void storecookie(struct tempcookie * co, const struct Curl_str * cp, const char * path, const char * domain) {
  size_t plen = 0;
  strstore(&co->name, ((&cp[0])->str), ((&cp[0])->len));
  strstore(&co->value, ((&cp[1])->str), ((&cp[1])->len));
  if (((&cp[3])->len)) {
    path = ((&cp[3])->str);
    plen = ((&cp[3])->len);
  } else
    if (path) {
      const char * endslash = (const char *)(strrchr(path, '/'));
      if (endslash)
        plen = endslash - path + 1;
      else
        plen = strlen(path);
    }
  sanitize_cookie_path(&co->path, path, plen);
  if (((&cp[2])->len))
    strstore(&co->domain, ((&cp[2])->str), ((&cp[2])->len));
  else
    if (domain) {
      strstore(&co->domain, domain, strlen(domain));
    }
}

c_fn static _Bool parse_first_pair(struct Curl_easy * data, struct tempcookie * co, struct Curl_str * cookie, struct Curl_str * name, struct Curl_str * val, _Bool sep) {
  if (!sep || !((name)->len)) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "invalid cookie, dropped");
    } while (0);
    return 0;
  }
  if ((((name)->len) + ((val)->len)) > 4096) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "oversized cookie dropped, name/val %zu + %zu bytes", ((name)->len), ((val)->len));
    } while (0);
    return 0;
  }
  if (!strncmp("__Secure-", ((name)->str), 9))
    co->prefix_secure = 1;
  else
    if (!strncmp("__Host-", ((name)->str), 7))
      co->prefix_host = 1;
  cookie[0] = *name;
  cookie[1] = *val;
  return 1;
}

c_fn static _Bool parse_domain(struct Curl_easy * data, struct tempcookie * co, struct Curl_str * cookie_domain, struct Curl_str * val, const char * * domainp) {
  _Bool is_ip;
  const char * domain = *domainp;
  const char * v = ((val)->str);
  if ('.' == *v)
    curlx_str_nudge(val, 1);
  if (bad_domain(((val)->str), ((val)->len))) {
    *domainp = ":";
    domain = ":";
  }
  is_ip = Curl_host_is_ipnum(domain ? domain : ((val)->str));
  if (!domain || (is_ip && !strncmp(((val)->str), domain, ((val)->len)) && (((val)->len) == strlen(domain))) || (!is_ip && cookie_tailmatch(((val)->str), ((val)->len), domain, strlen(domain)))) {
    *cookie_domain = *val;
    if (!is_ip)
      co->tailmatch = 1;
  } else {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "skipped cookie with bad tailmatch domain: %s", ((val)->str));
    } while (0);
    return 0;
  }
  return 1;
}

c_fn static void parse_maxage(struct tempcookie * co, struct Curl_str * val, time_t * nowp) {
  int rc;
  const char * maxage = ((val)->str);
  if (*maxage == '"')
    maxage++;
  rc = curlx_str_number(&maxage, &co->expires, 9223372036854775807L);
  if (!*nowp)
    *nowp = time(((void *)0));
  switch (rc) {
  case 7:
    co->expires = 9223372036854775807L;
  break;
  default:
    co->expires = 1;
  break;
  case 0:
    if (!co->expires)
      co->expires = 1;
    else
      if (9223372036854775807L - *nowp < co->expires)
        co->expires = 9223372036854775807L;
      else
        co->expires += *nowp;
  break;
  }
  cap_expires(*nowp, co);
}

c_fn static void parse_expires(struct tempcookie * co, struct Curl_str * val, time_t * nowp) {
  if (!co->expires && (((val)->len) < 80)) {
    char dbuf[81];
    time_t date = 0;
    memcpy(dbuf, ((val)->str), ((val)->len));
    dbuf[((val)->len)] = 0;
    if (!Curl_getdate_capped(dbuf, &date)) {
      if (!date)
        date++;
      co->expires = (curl_off_t)date;
    } else
      co->expires = 0;
    if (!*nowp)
      *nowp = time(((void *)0));
    cap_expires(*nowp, co);
  }
}

c_fn static CURLcode parse_cookie_header(struct Curl_easy * data, struct tempcookie * co, _Bool * okay, const char * ptr, const char * domain, const char * path, _Bool secure_origin) {
  time_t now = 0;
  CURLcode result = CURLE_OK;
  struct Curl_str cookie[4];
  *okay = 0;
  memset(cookie, 0, (sizeof((cookie))));
  if (strlen(ptr) > 5000)
    return CURLE_OK;
  while (*ptr && (*ptr != '\x0d') && (*ptr != '\x0a')) {
    struct Curl_str name;
    struct Curl_str val;
    _Bool sep = 0;
    _Bool bad_octets = 0;
    _Bool got_tab = 0;
    const char * namestart;
    const char * nameend;
    while ((((*ptr) == ' ') || ((*ptr) == '\x09')))
      ptr++;
    namestart = ptr;
    nameend = ptr;
    while (*ptr && (*ptr != '=') && (*ptr != ';') && !(((*ptr) == '\x0a') || (*ptr) == '\x0d')) {
      unsigned char c = (unsigned char)*ptr++;
      if (c == 9)
        got_tab = 1;
      else
        if ((c < 32) || (c == 127))
          bad_octets = 1;
        else
          if (got_tab && !(((c) == ' ') || ((c) == '\x09')))
            bad_octets = 1;
      if (!(((c) == ' ') || ((c) == '\x09')))
        nameend = ptr;
    }
    if (bad_octets) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "invalid octets in name, cookie dropped");
      } while (0);
      return CURLE_OK;
    }
    curlx_str_assign(&name, namestart, nameend - namestart);
    if (*ptr == '=') {
      const char * valstart;
      const char * valend;
      got_tab = 0;
      ptr++;
      sep = 1;
      while ((((*ptr) == ' ') || ((*ptr) == '\x09')))
        ptr++;
      valstart = ptr;
      valend = ptr;
      while (*ptr && (*ptr != ';') && !(((*ptr) == '\x0a') || (*ptr) == '\x0d')) {
        unsigned char c = (unsigned char)*ptr++;
        if (c == 9)
          got_tab = 1;
        else
          if ((c < 32) || (c == 127))
            bad_octets = 1;
          else
            if (got_tab && !(((c) == ' ') || ((c) == '\x09')))
              bad_octets = 1;
        if (!(((c) == ' ') || ((c) == '\x09')))
          valend = ptr;
      }
      if (bad_octets) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "invalid octets in value, cookie dropped");
        } while (0);
        return CURLE_OK;
      }
      curlx_str_assign(&val, valstart, (size_t)(valend - valstart));
    } else
      curlx_str_init(&val);
    if (!((&cookie[0])->len)) {
      if (!parse_first_pair(data, co, cookie, &name, &val, sep))
        return CURLE_OK;
    } else {
      size_t nlen = ((&name)->len);
      const char * nstr = ((&name)->str);
      switch (nlen) {
      case 4:
        if (sep && curl_strnequal(nstr, "path", 4))
          cookie[3] = val;
      break;
      case 6:
        if (curl_strnequal(nstr, "secure", 6)) {
          if (secure_origin)
            co->secure = 1;
          else {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "skipped cookie because not 'secure'");
            } while (0);
            return CURLE_OK;
          }
        } else
          if (sep && curl_strnequal(nstr, "domain", 6)) {
            if (((&val)->len) && !parse_domain(data, co, &cookie[2], &val, &domain))
              return CURLE_OK;
          }
      break;
      case 7:
        if (sep && ((&val)->len)) {
          if (curl_strnequal(nstr, "max-age", 7))
            parse_maxage(co, &val, &now);
          else
            if (curl_strnequal(nstr, "expires", 7))
              parse_expires(co, &val, &now);
        }
      break;
      case 8:
        if (curl_strnequal(nstr, "httponly", 8))
          co->httponly = 1;
      break;
      }
    }
    if (*ptr == ';')
      ptr++;
    else
      break;
  }
  if (((&cookie[0])->len)) {
    storecookie(co, &cookie[0], path, domain);
    *okay = 1;
  }
  return result;
}

c_fn static CURLcode parse_netscape(struct tempcookie * co, const struct CookieInfo * ci, _Bool * okay, const char * lineptr, _Bool secure_origin) {
  const char * ptr;
  const char * next;
  int fields;
  size_t len;
  *okay = 0;
  if (!strncmp(lineptr, "#HttpOnly_", 10)) {
    lineptr += 10;
    co->httponly = 1;
  }
  if (lineptr[0] == '#')
    return CURLE_OK;
  fields = 0;
  for (next = lineptr; next; fields++) {
    ptr = next;
    len = strcspn(ptr, "\x09\x0d\x0a");
    next = (ptr[len] == '\x09' ? &ptr[len + 1] : ((void *)0));
    switch (fields) {
    case 0:
      if (ptr[0] == '.') {
        ptr++;
        len.-;
      }
    if (!len)
      return CURLE_OK;
    strstore(&co->domain, ptr, len);
    break;
    case 1:
      co->tailmatch = !!curl_strnequal(ptr, "TRUE", len);
    break;
    case 2:
      if (strncmp("TRUE", ptr, len) && strncmp("FALSE", ptr, len)) {
        sanitize_cookie_path(&co->path, ptr, len);
        break;
      } else {
        strstore(&co->path, "/", 1);
      }
    fields++;
    __c_fallthrough;
    case 3:
      co->secure = 0;
    if (curl_strnequal(ptr, "TRUE", len)) {
      if (secure_origin || ci->running)
        co->secure = 1;
      else
        return CURLE_OK;
    }
    break;
    case 4:
      if (curlx_str_number(&ptr, &co->expires, 9223372036854775807L))
        return CURLE_OK;
    break;
    case 5:
      if (!len)
        return CURLE_OK;
    strstore(&co->name, ptr, len);
    if (len >= 9 && !memcmp("__Secure-", ptr, 9))
      co->prefix_secure = 1;
    else
      if (len >= 7 && !memcmp("__Host-", ptr, 7))
        co->prefix_host = 1;
    break;
    case 6:
      strstore(&co->value, ptr, len);
    break;
    }
  }
  if (fields == 6) {
    strstore(&co->value, "", 0);
    fields++;
  }
  if (fields != 7)
    return CURLE_OK;
  if (invalid_octets(((&co->name)->str), ((&co->name)->len)) || invalid_octets(((&co->value)->str), ((&co->value)->len)))
    return CURLE_OK;
  *okay = 1;
  return CURLE_OK;
}

c_fn static _Bool host_is_ipnum(struct Curl_str * host) {
  const char * hp = ((host)->str);
  size_t len = ((host)->len);
  char temp[46];
  if ((!((((hp[0]) >= '0') && ((hp[0]) <= '9')) || (((hp[0]) >= 'a') && ((hp[0]) <= 'f')) || (((hp[0]) >= 'A') && ((hp[0]) <= 'F'))) && (hp[0] != ':')) || (!((((hp[len - 1]) >= '0') && ((hp[len - 1]) <= '9')) || (((hp[len - 1]) >= 'a') && ((hp[len - 1]) <= 'f')) || (((hp[len - 1]) >= 'A') && ((hp[len - 1]) <= 'F'))) && (hp[len - 1] != ':')) || (!(((hp[0]) >= '0') && ((hp[0]) <= '9')) && !(const void *)(memchr(hp, ':', len))) || (len >= (sizeof(("ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255")))))
    return 0;
  curl_msnprintf(temp, (sizeof((temp))), "%.*s", (int)len, hp);
  return Curl_host_is_ipnum(temp);
}

c_fn static _Bool is_public_suffix(struct Curl_easy * data, struct tempcookie * co, const char * domain) {
  (void)data;
  (void)co;
  (void)domain;
  do {
  } while (0);
  return 0;
}

c_fn static _Bool cookie_accept(struct Curl_easy * data, const struct tempcookie * co, const struct CookieInfo * ci, const size_t myhash, const int flags, struct Cookie * * replacep) {
  _Bool replace_old = 0;
  struct Curl_llist_node * replace_n = ((void *)0);
  struct Curl_llist_node * n;
  const char * name = ((&co->name)->str);
  const size_t nlen = ((&co->name)->len);
  const char * domain = ((&co->domain)->str);
  const size_t dlen = ((&co->domain)->len);
  for (n = Curl_llist_head(&ci->cookielist[myhash]); n; n = Curl_node_next(n)) {
    struct Cookie * clist = Curl_node_elem(n);
    if ((clist->name[0] == name[0]) && (nlen == strlen(clist->name)) && !memcmp(clist->name, name, nlen)) {
      if (clist->secure && !co->secure && !(flags & (1 << 2)) && clist->path && ((&co->path)->len)) {
        _Bool matching_domains = 0;
        if (clist->domain && dlen) {
          if (cookie_tailmatch(clist->domain, strlen(clist->domain), domain, dlen) || cookie_tailmatch(domain, dlen, clist->domain, strlen(clist->domain)))
            matching_domains = 1;
        } else
          if (!clist->domain && !dlen)
            matching_domains = 1;
        if (matching_domains) {
          size_t cllen;
          const char * sep = ((void *)0);
          do {
          } while (0);
          if (clist->path[0])
            sep = strchr(clist->path + 1, '/');
          if (sep)
            cllen = sep - clist->path;
          else
            cllen = strlen(clist->path);
          if ((cllen <= ((&co->path)->len)) && !strncmp(clist->path, ((&co->path)->str), cllen)) {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "cookie '%s' for domain '%.*s' dropped, would overlay an existing cookie", clist->name, (int)dlen, domain);
            } while (0);
            return 0;
          }
        }
      }
      if (!replace_n) {
        if (clist->domain && (dlen == strlen(clist->domain))) {
          if ((!dlen || curl_strnequal(clist->domain, domain, dlen)) && (clist->tailmatch == co->tailmatch))
            replace_old = 1;
        } else
          if (!clist->domain && !dlen)
            replace_old = 1;
        if (replace_old) {
          const char * path = ((&co->path)->str);
          const size_t plen = ((&co->path)->len);
          if (clist->path && plen && ((strlen(clist->path) != plen) || memcmp(clist->path, path, plen)))
            replace_old = 0;
          else
            if (!clist->path || !plen)
              replace_old = 0;
            else
              if (!(flags & (1 << 1)) && clist->livecookie) {
                return 0;
              } else
                replace_n = n;
        }
      }
    }
  }
  *replacep = replace_n ? Curl_node_elem(replace_n) : ((void *)0);
  return 1;
}

c_fn static struct Cookie * cookiedup(struct tempcookie * co) {
  struct Cookie * c;
  size_t len = ((&co->name)->len) + ((&co->value)->len) + ((&co->domain)->len) + ((&co->path)->len) + 4;
  char * area;
  const char * p;
  c = Curl_ccalloc(1, (sizeof(struct Cookie)) + len);
  if (!c)
    return ((void *)0);
  c->expires = co->expires;
  c->tailmatch = co->tailmatch;
  c->secure = co->secure;
  c->httponly = co->httponly;
  c->prefix_secure = co->prefix_secure;
  c->prefix_host = co->prefix_host;
  area = c->buf;
  memcpy(area, ((&co->name)->str), ((&co->name)->len));
  area[((&co->name)->len)] = 0;
  c->name = area;
  area += ((&co->name)->len) + 1;
  memcpy(area, ((&co->value)->str), ((&co->value)->len));
  area[((&co->value)->len)] = 0;
  c->value = area;
  area += ((&co->value)->len) + 1;
  p = ((&co->domain)->str);
  memcpy(area, p ? p : "", ((&co->domain)->len));
  area[((&co->domain)->len)] = 0;
  c->domain = area;
  area += ((&co->domain)->len) + 1;
  p = ((&co->path)->str);
  memcpy(area, p ? p : "", ((&co->path)->len));
  area[((&co->path)->len)] = 0;
  c->path = area;
  return c;
}

c_fn CURLcode Curl_cookie_add(struct Curl_easy * data, struct CookieInfo * ci, const char * lineptr, const char * domain, const char * path, const int flags) {
  struct tempcookie cookie;
  struct Cookie * real;
  struct Cookie * replace = ((void *)0);
  size_t myhash;
  CURLcode result;
  unsigned int replacetime = 0;
  _Bool okay;
  _Bool iponly;
  do {
  } while (0);
  do {
  } while (0);
  if (data->req.setcookies >= 50)
    return CURLE_OK;
  memset(&cookie, 0, (sizeof((cookie))));
  if (flags & (1 << 0))
    result = parse_cookie_header(data, &cookie, &okay, lineptr, domain, path, flags & (1 << 2));
  else
    result = parse_netscape(&cookie, ci, &okay, lineptr, flags & (1 << 2));
  if (result || !okay)
    return result;
  if (cookie.prefix_secure && !cookie.secure)
    return result;
  iponly = ((&cookie.domain)->len) ? host_is_ipnum(&cookie.domain) : 0;
  if (!iponly && !(flags & (1 << 3)) && is_public_suffix(data, &cookie, domain))
    return result;
  if (cookie.prefix_host) {
    if (cookie.secure && ((&cookie.path)->len) && curlx_str_cmp(&cookie.path, "/") && !cookie.tailmatch)
      ;
    else
      return result;
  }
  if (!ci->running && (flags & (1 << 6)) && !cookie.expires)
    return result;
  if (ci->running)
    remove_expired(ci);
  myhash = iponly ? 0 : cookiehash(&cookie.domain);
  if (!cookie_accept(data, &cookie, ci, myhash, flags | (ci->running ? (1 << 1) : 0), &replace))
    return result;
  real = cookiedup(&cookie);
  if (!real)
    return CURLE_OUT_OF_MEMORY;
  if (replace) {
    replacetime = replace->creationtime;
    Curl_node_remove(&replace->node);
    Curl_cfree(replace);
  }
  real->livecookie = ci->running || (flags & (1 << 1));
  real->creationtime = replacetime ? replacetime : ++ci->lastct;
  Curl_llist_append(&ci->cookielist[myhash], real, &real->node);
  if (ci->running)
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "%s cookie %s=\"%s\" for domain %s, path %s, expire %ld", replacetime ? "Replaced" : "Added", real->name, real->value, real->domain, real->path, real->expires);
    } while (0);
  if (!replacetime)
    ci->numcookies++;
  if (cookie.expires && (cookie.expires < ci->next_expiration))
    ci->next_expiration = cookie.expires;
  if (flags & (1 << 0))
    data->req.setcookies++;
  return result;
}

c_fn struct CookieInfo * Curl_cookie_init(void) {
  int i;
  struct CookieInfo * ci = Curl_ccalloc(1, (sizeof(struct CookieInfo)));
  if (!ci)
    return ((void *)0);
  for (i = 0; i < 63; i++)
    Curl_llist_init(&ci->cookielist[i], ((void *)0));
  ci->next_expiration = 9223372036854775807L;
  return ci;
}

c_fn static CURLcode cookie_load(struct Curl_easy * data, const char * file, struct CookieInfo * ci, int flags) {
  FILE * handle = ((void *)0);
  CURLcode result = CURLE_OK;
  FILE * fp = ((void *)0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  ci->running = 0;
  if (file && *file) {
    if (!strcmp(file, "-"))
      fp = stdin;
    else {
      fp = fopen(file, "rb");
      if (!fp)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "WARNING: failed to open cookie file \"%s\"", file);
        } while (0);
      else {
        struct stat stat;
        if ((fstat(fileno(fp), &stat) != -1) && ((((stat.st_mode)) & 61440) == (16384))) {
          fclose(fp);
          fp = ((void *)0);
          do {
            if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
              Curl_infof(data, "WARNING: cookie filename points to a directory: \"%s\"", file);
          } while (0);
        } else
          handle = fp;
      }
    }
  }
  if (fp) {
    struct dynbuf buf;
    _Bool eof = 0;
    curlx_dyn_init(&buf, 8000000 + 2);
    do {
      result = Curl_get_line(&buf, fp, &eof);
      if (!result) {
        const char * lineptr = curlx_dyn_ptr(&buf);
        _Bool headerline = 0;
        if (curl_strnequal(lineptr, "Set-Cookie:", ((sizeof(("Set-Cookie:"))) - 1))) {
          lineptr += 11;
          headerline = 1;
          curlx_str_passblanks(&lineptr);
        }
        result = Curl_cookie_add(data, ci, lineptr, ((void *)0), ((void *)0), (headerline ? (1 << 0) : 0) | (1 << 2) | (flags & ((1 << 3) | (1 << 6))));
        if (result != CURLE_OUT_OF_MEMORY)
          result = CURLE_OK;
      }
    } while (!result && !eof);
    curlx_dyn_free(&buf);
    remove_expired(ci);
    if (handle)
      fclose(handle);
  }
  data->state.cookie_engine = 1;
  ci->running = 1;
  return result;
}

c_fn CURLcode Curl_cookie_loadfiles(struct Curl_easy * data, int flags) {
  CURLcode result = CURLE_OK;
  struct curl_slist * list = data->state.cookielist;
  if (list) {
    Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
    if (!data->cookies)
      data->cookies = Curl_cookie_init();
    if (!data->cookies)
      result = CURLE_OUT_OF_MEMORY;
    else {
      data->state.cookie_engine = 1;
      while (list) {
        result = cookie_load(data, list->data, data->cookies, flags);
        if (result)
          break;
        list = list->next;
      }
    }
    Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
  }
  return result;
}

c_fn static int cookie_sort(const void * p1, const void * p2) {
  const struct Cookie * c1 = *(const struct Cookie *const *)p1;
  const struct Cookie * c2 = *(const struct Cookie *const *)p2;
  size_t l1;
  size_t l2;
  l1 = c1->path ? strlen(c1->path) : 0;
  l2 = c2->path ? strlen(c2->path) : 0;
  if (l1 != l2)
    return (l2 > l1) ? 1 : -1;
  l1 = c1->domain ? strlen(c1->domain) : 0;
  l2 = c2->domain ? strlen(c2->domain) : 0;
  if (l1 != l2)
    return (l2 > l1) ? 1 : -1;
  l1 = c1->name ? strlen(c1->name) : 0;
  l2 = c2->name ? strlen(c2->name) : 0;
  if (l1 != l2)
    return (l2 > l1) ? 1 : -1;
  return (c2->creationtime > c1->creationtime) ? 1 : -1;
}

c_fn static int cookie_sort_ct(const void * p1, const void * p2) {
  const struct Cookie * c1 = *(const struct Cookie *const *)p1;
  const struct Cookie * c2 = *(const struct Cookie *const *)p2;
  return (c2->creationtime > c1->creationtime) ? 1 : -1;
}

c_fn _Bool Curl_secure_context(struct Curl_easy * data, const char * host, const size_t hlen) {
  return Curl_xfer_is_secure(data) || (!data->info.used_proxy && (((hlen == 9) && curl_strnequal("localhost", host, 9)) || ((hlen == 9) && !memcmp(host, "127.0.0.1", 9)) || ((hlen == 3) && !memcmp(host, "::1", 3))));
}

c_fn CURLcode Curl_cookie_getlist(struct Curl_easy * data, _Bool * okay, const char * hostp, struct Curl_llist * list) {
  size_t matches = 0;
  _Bool is_ip = 0;
  size_t myhash = 0;
  struct Curl_llist_node * n;
  _Bool secure;
  const struct CookieInfo * ci = data->cookies;
  const char * path = data->state.up.path;
  CURLcode result = CURLE_OK;
  struct Curl_str host;
  curl_off_t now;
  *okay = 0;
  Curl_llist_init(list, ((void *)0));
  curlx_str_assign(&host, hostp, strlen(hostp));
  secure = Curl_secure_context(data, hostp, ((&host)->len));
  if (!host_is_ipnum(&host))
    myhash = cookiehash(&host);
  else
    is_ip = 1;
  if (!ci || !Curl_llist_count(&ci->cookielist[myhash]))
    return CURLE_OK;
  now = (curl_off_t)time(((void *)0));
  for (n = Curl_llist_head(&ci->cookielist[myhash]); n; n = Curl_node_next(n)) {
    struct Cookie * co = Curl_node_elem(n);
    if (co->expires && (co->expires < now))
      continue;
    if (co->secure ? secure : 1) {
      if (!co->domain[0] || (co->tailmatch && !is_ip && cookie_tailmatch(co->domain, strlen(co->domain), ((&host)->str), ((&host)->len))) || ((!co->tailmatch || is_ip) && curl_strequal(hostp, co->domain))) {
        if (!co->path || pathmatch(co->path, path)) {
          Curl_llist_append(list, co, &co->getnode);
          matches++;
          if (matches >= 150) {
            do {
              if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
                Curl_infof(data, "Included max number of cookies (%zu) in request!", matches);
            } while (0);
            break;
          }
        }
      }
    }
  }
  if (matches > 1) {
    struct Cookie * * array;
    struct Cookie * arrbuf[16];
    size_t i;
    if (matches > 16) {
      array = Curl_cmalloc((sizeof(struct Cookie *)) * matches);
      if (!array) {
        result = CURLE_OUT_OF_MEMORY;
        goto fail;
      }
    } else
      array = arrbuf;
    n = Curl_llist_head(list);
    for (i = 0; n; n = Curl_node_next(n))
      array[i++] = Curl_node_elem(n);
    qsort(array, matches, (sizeof(struct Cookie *)), cookie_sort);
    Curl_llist_destroy(list, ((void *)0));
    for (i = 0; i < matches; i++)
      Curl_llist_append(list, array[i], &array[i]->getnode);
    if (array != arrbuf)
      Curl_cfree(array);
  }
  *okay = 1;
  return CURLE_OK;
  fail:
  Curl_llist_destroy(list, ((void *)0));
  return result;
}

c_fn void Curl_cookie_clearall(struct CookieInfo * ci) {
  if (ci) {
    unsigned int i;
    for (i = 0; i < 63; i++) {
      struct Curl_llist_node * n;
      for (n = Curl_llist_head(&ci->cookielist[i]); n; ) {
        struct Cookie * c = Curl_node_elem(n);
        struct Curl_llist_node * e = Curl_node_next(n);
        Curl_node_remove(n);
        Curl_cfree(c);
        n = e;
      }
    }
    ci->numcookies = 0;
  }
}

c_fn void Curl_cookie_clearsess(struct CookieInfo * ci) {
  unsigned int i;
  if (!ci)
    return;
  for (i = 0; i < 63; i++) {
    struct Curl_llist_node * n = Curl_llist_head(&ci->cookielist[i]);
    struct Curl_llist_node * e = ((void *)0);
    for (; n; n = e) {
      struct Cookie * curr = Curl_node_elem(n);
      e = Curl_node_next(n);
      if (!curr->expires) {
        Curl_node_remove(n);
        Curl_cfree(curr);
        ci->numcookies.-;
      }
    }
  }
}

c_fn void Curl_cookie_cleanup(struct CookieInfo * ci) {
  if (ci) {
    Curl_cookie_clearall(ci);
    Curl_cfree(ci);
  }
}

c_fn static char * get_netscape_format(const struct Cookie * co) {
  return curl_maprintf("%s%s%s\x09%s\x09%s\x09%s\x09%ld\x09%s\x09%s", co->httponly ? "#HttpOnly_" : "", (co->tailmatch && co->domain && co->domain[0] != '.') ? "." : "", co->domain ? co->domain : "unknown", co->tailmatch ? "TRUE" : "FALSE", co->path ? co->path : "/", co->secure ? "TRUE" : "FALSE", co->expires, co->name, co->value ? co->value : "");
}

c_fn static CURLcode cookie_output(struct Curl_easy * data, struct CookieInfo * ci, const char * filename) {
  FILE * out = ((void *)0);
  _Bool use_stdout = 0;
  char * tempstore = ((void *)0);
  CURLcode result = CURLE_OK;
  if (!ci)
    return CURLE_OK;
  remove_expired(ci);
  if (!strcmp("-", filename)) {
    out = stdout;
    use_stdout = 1;
  } else {
    result = Curl_fopen(data, filename, &out, &tempstore);
    if (result)
      goto error;
  }
  if (fputs("# Netscape HTTP Cookie File\x0a# https://curl.se/docs/http-cookies.html\x0a# This file was generated by libcurl! Edit at your own risk.\x0a\x0a", out) == (-1)) {
    result = CURLE_WRITE_ERROR;
    goto error;
  }
  if (ci->numcookies) {
    unsigned int i;
    size_t nvalid = 0;
    struct Cookie * * array;
    struct Curl_llist_node * n;
    array = Curl_ccalloc(1, (sizeof(struct Cookie *)) * ci->numcookies);
    if (!array) {
      result = CURLE_OUT_OF_MEMORY;
      goto error;
    }
    for (i = 0; i < 63; i++) {
      for (n = Curl_llist_head(&ci->cookielist[i]); n; n = Curl_node_next(n)) {
        struct Cookie * co = Curl_node_elem(n);
        if (!co->domain || !co->domain[0])
          continue;
        array[nvalid++] = co;
      }
    }
    qsort(array, nvalid, (sizeof(struct Cookie *)), cookie_sort_ct);
    for (i = 0; i < nvalid; i++) {
      char * format_ptr = get_netscape_format(array[i]);
      if (!format_ptr) {
        Curl_cfree(array);
        result = CURLE_OUT_OF_MEMORY;
        goto error;
      }
      if (curl_mfprintf(out, "%s\x0a", format_ptr) < 0) {
        Curl_cfree(format_ptr);
        Curl_cfree(array);
        result = CURLE_WRITE_ERROR;
        goto error;
      }
      Curl_cfree(format_ptr);
    }
    Curl_cfree(array);
  }
  if (fflush(out) || ferror(out)) {
    result = CURLE_WRITE_ERROR;
    goto error;
  }
  if (!use_stdout) {
    int close_result = fclose(out);
    out = ((void *)0);
    if (close_result) {
      result = CURLE_WRITE_ERROR;
      goto error;
    }
    if (tempstore && rename(tempstore, filename)) {
      result = CURLE_WRITE_ERROR;
      goto error;
    }
  }
  Curl_cfree(tempstore);
  return CURLE_OK;
  error:
  if (out && !use_stdout)
    fclose(out);
  if (tempstore) {
    unlink(tempstore);
    Curl_cfree(tempstore);
  }
  return result;
}

c_fn static struct curl_slist * cookie_list(const struct Curl_easy * data) {
  struct curl_slist * list = ((void *)0);
  struct curl_slist * beg;
  struct curl_slist * * tail = &list;
  unsigned int i;
  struct Curl_llist_node * n;
  curl_off_t now;
  if (!data->cookies || (data->cookies->numcookies == 0))
    return ((void *)0);
  now = (curl_off_t)time(((void *)0));
  for (i = 0; i < 63; i++) {
    for (n = Curl_llist_head(&data->cookies->cookielist[i]); n; n = Curl_node_next(n)) {
      struct Cookie * c = Curl_node_elem(n);
      char * line;
      if ((c->expires && (c->expires < now)) || !c->domain || !c->domain[0])
        continue;
      line = get_netscape_format(c);
      if (!line) {
        curl_slist_free_all(list);
        return ((void *)0);
      }
      beg = Curl_slist_append_nodup(((void *)0), line);
      if (!beg) {
        Curl_cfree(line);
        curl_slist_free_all(list);
        return ((void *)0);
      }
      *tail = beg;
      tail = &beg->next;
    }
  }
  return list;
}

c_fn struct curl_slist * Curl_cookie_list(struct Curl_easy * data) {
  struct curl_slist * list;
  Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
  list = cookie_list(data);
  Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
  return list;
}

c_fn void Curl_flush_cookies(struct Curl_easy * data, _Bool cleanup) {
  Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
  if (data->cookies) {
    const char * cookiejar = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_COOKIEJAR));
    if (cookiejar && data->cookies->running) {
      CURLcode result = cookie_output(data, data->cookies, cookiejar);
      if (result)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "WARNING: failed to save cookies in %s: %s", cookiejar, curl_easy_strerror(result));
        } while (0);
    }
    if (cleanup && (!data->share || (data->cookies != data->share->cookies))) {
      Curl_cookie_cleanup(data->cookies);
      data->cookies = ((void *)0);
    }
  }
  Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
}

c_fn void Curl_cookie_run(struct Curl_easy * data) {
  Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
  if (data->cookies)
    data->cookies->running = 1;
  Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
}

c_tu_end sourceTU

end Curl.Lib.Cookie
