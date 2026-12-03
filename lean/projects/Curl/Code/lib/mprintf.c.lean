import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Mprintf

open C99

c_tu_begin sourceTU "lib/mprintf.c"

c_include "stdarg.h"


c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef unsigned long size_t;

c_typedef __int64_t int64_t;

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

c_global extern FILE * stdout;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int fputc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int fputc(int __c, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef char * (*curl_strdup_callback)(const char *);

c_global extern curl_strdup_callback Curl_cstrdup;

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

c_pp "int curl_mprintf(const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_mprintf(const char * format, ...);

c_pp "int curl_mfprintf(FILE *, const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_mfprintf(FILE * fd, const char * format, ...);

c_pp "int curl_msprintf(char *, const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_msprintf(char * buffer, const char * format, ...);

c_pp "int curl_msnprintf(char *, size_t, const char *, ...) __attribute__((visibility(\"default\")));"
c_proto int curl_msnprintf(char * buffer, size_t maxlength, const char * format, ...);

c_pp "int curl_mvprintf(const char *, __builtin_va_list ) __attribute__((visibility(\"default\")));"
c_proto int curl_mvprintf(const char * format, va_list args);

c_pp "int curl_mvfprintf(FILE *, const char *, __builtin_va_list ) __attribute__((visibility(\"default\")));"
c_proto int curl_mvfprintf(FILE * fd, const char * format, va_list args);

c_pp "int curl_mvsprintf(char *, const char *, __builtin_va_list ) __attribute__((visibility(\"default\")));"
c_proto int curl_mvsprintf(char * buffer, const char * format, va_list args);

c_pp "int curl_mvsnprintf(char *, size_t, const char *, __builtin_va_list ) __attribute__((visibility(\"default\")));"
c_proto int curl_mvsnprintf(char * buffer, size_t maxlength, const char * format, va_list args);

c_pp "char * curl_maprintf(const char *, ...) __attribute__((visibility(\"default\")));"
c_proto char * curl_maprintf(const char * format, ...);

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

c_proto int curlx_dyn_vprintf(struct dynbuf * dyn, const char * format, va_list args);

c_global extern const unsigned char Curl_ldigits[];

c_global extern const unsigned char Curl_udigits[];

c_proto int curlx_str_single(const char * * linep, char byte);

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_global const unsigned char Curl_ldigits[17] = "0123456789abcdef";

c_global const unsigned char Curl_udigits[17] = "0123456789ABCDEF";

c_typedef enum { MTYPE_STRING, MTYPE_PTR, MTYPE_INTPTR, MTYPE_INT, MTYPE_LONG, MTYPE_LONGLONG, MTYPE_INTU, MTYPE_LONGU, MTYPE_LONGLONGU, MTYPE_DOUBLE, MTYPE_LONGDOUBLE, MTYPE_WIDTH, MTYPE_PRECISION } FormatType;

c_enum {
  FLAGS_SPACE = 1 << 0,
  FLAGS_SHOWSIGN = 1 << 1,
  FLAGS_LEFT = 1 << 2,
  FLAGS_ALT = 1 << 3,
  FLAGS_SHORT = 1 << 4,
  FLAGS_LONG = 1 << 5,
  FLAGS_LONGLONG = 1 << 6,
  FLAGS_LONGDOUBLE = 1 << 7,
  FLAGS_PAD_NIL = 1 << 8,
  FLAGS_UNSIGNED = 1 << 9,
  FLAGS_OCTAL = 1 << 10,
  FLAGS_HEX = 1 << 11,
  FLAGS_UPPER = 1 << 12,
  FLAGS_WIDTH = 1 << 13,
  FLAGS_WIDTHPARAM = 1 << 14,
  FLAGS_PREC = 1 << 15,
  FLAGS_PRECPARAM = 1 << 16,
  FLAGS_CHAR = 1 << 17,
  FLAGS_FLOATE = 1 << 18,
  FLAGS_FLOATG = 1 << 19,
  FLAGS_SUBSTR = 1 << 20
};

c_enum { DOLLAR_UNKNOWN, DOLLAR_NOPE, DOLLAR_USE };

c_struct va_input {
  FormatType type;
  union {
    const char * str;
    void * ptr;
    int64_t nums;
    uint64_t numu;
    double dnum;
  } val;
};

c_struct outsegment {
  int width;
  int precision;
  unsigned int flags;
  unsigned int input;
  const char * start;
  size_t outlen;
};

c_struct nsprintf {
  char * buffer;
  size_t length;
  size_t max;
};

c_struct asprintf {
  struct dynbuf * b;
  char merr;
  size_t nstage;
  unsigned char stage[512];
};

c_struct ioprintf {
  FILE * fd;
  _Bool error;
};

c_fn static int dollarstring(const char * p, const char * * end) {
  curl_off_t num;
  if (curlx_str_number(&p, &num, 128) || curlx_str_single(&p, '$') || !num)
    return -1;
  *end = p;
  return (int)num - 1;
}

c_fn static int parse_flags(const char * * fmtp, unsigned int * flagsp, int use_dollar, int * precp, int * widthp) {
  const char * fmt = *fmtp;
  _Bool loopit = 1;
  unsigned int flags = 0;
  int width = 0;
  int precision = 0;
  do {
    switch (*fmt++) {
    case ' ':
      flags |= FLAGS_SPACE;
    break;
    case '+':
      flags |= FLAGS_SHOWSIGN;
    break;
    case '-':
      flags |= FLAGS_LEFT;
    flags &= ~(unsigned int)FLAGS_PAD_NIL;
    break;
    case '#':
      flags |= FLAGS_ALT;
    break;
    case '.':
      if ('*' == *fmt) {
        flags |= FLAGS_PRECPARAM;
        fmt++;
        if (use_dollar == DOLLAR_USE) {
          precision = dollarstring(fmt, &fmt);
          if (precision < 0)
            return 3;
        } else
          precision = -1;
      } else {
        _Bool is_neg;
        curl_off_t num;
        flags |= FLAGS_PREC;
        is_neg = ('-' == *fmt);
        if (is_neg)
          fmt++;
        if (curlx_str_number(&fmt, &num, 2147483647))
          return 5;
        precision = (int)num;
        if (is_neg)
          precision = -precision;
      }
    if ((flags & (FLAGS_PREC | FLAGS_PRECPARAM)) == (FLAGS_PREC | FLAGS_PRECPARAM))
      return 6;
    break;
    case 'h':
      flags |= FLAGS_SHORT;
    break;
    case 'l':
      if (flags & FLAGS_LONG)
        flags |= FLAGS_LONGLONG;
      else
        flags |= FLAGS_LONG;
    break;
    case 'L':
      flags |= FLAGS_LONGDOUBLE;
    break;
    case 'q':
      flags |= FLAGS_LONGLONG;
    break;
    case 'z':
      flags |= FLAGS_LONG;
    break;
    case 'O':
      flags |= FLAGS_LONG;
    break;
    case '0':
      if (!(flags & FLAGS_LEFT))
        flags |= FLAGS_PAD_NIL;
    __c_fallthrough;
    case '1':
    case '2':
    case '3':
    case '4':
    case '5':
    case '6':
    case '7':
    case '8':
    case '9':
      {
        curl_off_t num;
        if (flags & FLAGS_WIDTHPARAM)
          return 7;
        flags |= FLAGS_WIDTH;
        fmt.-;
        if (curlx_str_number(&fmt, &num, 2147483647))
          return 7;
        width = (int)num;
        break;
      }
    case '*':
      flags |= FLAGS_WIDTHPARAM;
    if (use_dollar == DOLLAR_USE) {
      width = dollarstring(fmt, &fmt);
      if (width < 0)
        return 2;
    } else
      width = -1;
    break;
    default:
      loopit = 0;
    fmt.-;
    break;
    }
  } while (loopit);
  *flagsp = flags;
  *precp = precision;
  *widthp = width;
  *fmtp = fmt;
  return 0;
}

c_fn static _Bool parse_conversion(const char f, unsigned int * flagp, FormatType * typep) {
  unsigned int flags = *flagp;
  FormatType type;
  switch (f) {
  case 'S':
    flags |= FLAGS_ALT;
  type = MTYPE_STRING;
  break;
  case 's':
    type = MTYPE_STRING;
  break;
  case 'n':
    type = MTYPE_INTPTR;
  break;
  case 'p':
    type = MTYPE_PTR;
  break;
  case 'd':
  case 'i':
    if (flags & FLAGS_LONGLONG)
      type = MTYPE_LONGLONG;
    else
      if (flags & FLAGS_LONG)
        type = MTYPE_LONG;
      else
        type = MTYPE_INT;
  break;
  case 'u':
    if (flags & FLAGS_LONGLONG)
      type = MTYPE_LONGLONGU;
    else
      if (flags & FLAGS_LONG)
        type = MTYPE_LONGU;
      else
        type = MTYPE_INTU;
  flags |= FLAGS_UNSIGNED;
  break;
  case 'o':
    if (flags & FLAGS_LONGLONG)
      type = MTYPE_LONGLONGU;
    else
      if (flags & FLAGS_LONG)
        type = MTYPE_LONGU;
      else
        type = MTYPE_INTU;
  flags |= FLAGS_OCTAL | FLAGS_UNSIGNED;
  break;
  case 'x':
    if (flags & FLAGS_LONGLONG)
      type = MTYPE_LONGLONGU;
    else
      if (flags & FLAGS_LONG)
        type = MTYPE_LONGU;
      else
        type = MTYPE_INTU;
  flags |= FLAGS_HEX | FLAGS_UNSIGNED;
  break;
  case 'X':
    if (flags & FLAGS_LONGLONG)
      type = MTYPE_LONGLONGU;
    else
      if (flags & FLAGS_LONG)
        type = MTYPE_LONGU;
      else
        type = MTYPE_INTU;
  flags |= FLAGS_HEX | FLAGS_UPPER | FLAGS_UNSIGNED;
  break;
  case 'c':
    type = MTYPE_INT;
  flags |= FLAGS_CHAR;
  break;
  case 'f':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  break;
  case 'F':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  flags |= FLAGS_UPPER;
  break;
  case 'e':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  flags |= FLAGS_FLOATE;
  break;
  case 'E':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  flags |= FLAGS_FLOATE | FLAGS_UPPER;
  break;
  case 'g':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  flags |= FLAGS_FLOATG;
  break;
  case 'G':
    type = flags & FLAGS_LONGDOUBLE ? MTYPE_LONGDOUBLE : MTYPE_DOUBLE;
  flags |= FLAGS_FLOATG | FLAGS_UPPER;
  break;
  default:
    return 1;
  }
  *flagp |= flags;
  *typep = type;
  return 0;
}

c_fn static int parsefmt(const char * format, struct outsegment * out, struct va_input * in, int * opieces, int * ipieces, va_list arglist) {
  const char * fmt = format;
  int param_num = 0;
  int max_param = -1;
  int i;
  int ocount = 0;
  unsigned char usedinput[16];
  size_t outlen = 0;
  struct outsegment * optr;
  int use_dollar = DOLLAR_UNKNOWN;
  const char * start = fmt;
  memset(usedinput, 0, (sizeof((usedinput))));
  while (*fmt) {
    if (*fmt == '%') {
      struct va_input * iptr;
      FormatType type;
      unsigned int flags = 0;
      int width = 0;
      int precision = 0;
      int param = -1;
      int rc;
      fmt++;
      outlen = (size_t)(fmt - start - 1);
      if (*fmt == '%') {
        if (outlen) {
          optr = &out[ocount++];
          if (ocount > 128)
            return 11;
          optr->input = 0;
          optr->flags = FLAGS_SUBSTR;
          optr->start = start;
          optr->outlen = outlen;
        }
        start = fmt;
        fmt++;
        continue;
      }
      if (use_dollar != DOLLAR_NOPE) {
        param = dollarstring(fmt, &fmt);
        if (param < 0) {
          if (use_dollar == DOLLAR_USE)
            return 1;
          param = -1;
          use_dollar = DOLLAR_NOPE;
        } else
          use_dollar = DOLLAR_USE;
      }
      rc = parse_flags(&fmt, &flags, use_dollar, &precision, &width);
      if (rc)
        return rc;
      if (parse_conversion(*fmt, &flags, &type))
        continue;
      if (flags & FLAGS_WIDTHPARAM) {
        if (width < 0)
          width = param_num++;
        else {
          if (((usedinput)[(width) / 8] & (1 << ((width) & 7))))
            return 9;
        }
        if (width >= 128)
          return 4;
        if (width >= max_param)
          max_param = width;
        in[width].type = MTYPE_WIDTH;
        ((usedinput)[(width) / 8] |= (unsigned char)(1 << ((width) & 7)));
      }
      if (flags & FLAGS_PRECPARAM) {
        if (precision < 0)
          precision = param_num++;
        else {
          if (((usedinput)[(precision) / 8] & (1 << ((precision) & 7))))
            return 10;
        }
        if (precision >= 128)
          return 4;
        if (precision >= max_param)
          max_param = precision;
        in[precision].type = MTYPE_PRECISION;
        ((usedinput)[(precision) / 8] |= (unsigned char)(1 << ((precision) & 7)));
      }
      if (param < 0)
        param = param_num++;
      if (param >= 128)
        return 4;
      if (param >= max_param)
        max_param = param;
      iptr = &in[param];
      iptr->type = type;
      ((usedinput)[(param) / 8] |= (unsigned char)(1 << ((param) & 7)));
      fmt++;
      optr = &out[ocount++];
      if (ocount > 128)
        return 11;
      optr->input = (unsigned int)param;
      optr->flags = flags;
      optr->width = width;
      optr->precision = precision;
      optr->start = start;
      optr->outlen = outlen;
      start = fmt;
    } else
      fmt++;
  }
  outlen = (size_t)(fmt - start);
  if (outlen) {
    optr = &out[ocount++];
    if (ocount > 128)
      return 11;
    optr->input = 0;
    optr->flags = FLAGS_SUBSTR;
    optr->start = start;
    optr->outlen = outlen;
  }
  for (i = 0; i < max_param + 1; i++) {
    struct va_input * iptr = &in[i];
    if (!((usedinput)[(i) / 8] & (1 << ((i) & 7))))
      return 8;
    switch (iptr->type) {
    case MTYPE_STRING:
      iptr->val.str = va_arg(arglist, const char *);
    break;
    case MTYPE_INTPTR:
    case MTYPE_PTR:
      iptr->val.ptr = va_arg(arglist, void *);
    break;
    case MTYPE_LONGLONGU:
      iptr->val.numu = va_arg(arglist, uint64_t);
    break;
    case MTYPE_LONGLONG:
      iptr->val.nums = va_arg(arglist, int64_t);
    break;
    case MTYPE_LONGU:
      iptr->val.numu = va_arg(arglist, unsigned long);
    break;
    case MTYPE_LONG:
      iptr->val.nums = va_arg(arglist, long);
    break;
    case MTYPE_INTU:
      iptr->val.numu = va_arg(arglist, unsigned int);
    break;
    case MTYPE_INT:
    case MTYPE_WIDTH:
    case MTYPE_PRECISION:
      iptr->val.nums = va_arg(arglist, int);
    break;
    case MTYPE_DOUBLE:
      iptr->val.dnum = va_arg(arglist, double);
    break;
    case MTYPE_LONGDOUBLE:
      iptr->val.dnum = (double)va_arg(arglist, long double);
    break;
    default:
      do {
      } while (0);
    break;
    }
  }
  *ipieces = max_param + 1;
  *opieces = ocount;
  return 0;
}

c_struct mproperty {
  int width;
  int prec;
  unsigned int flags;
};

c_typedef size_t (*mp_streamn)(const unsigned char *, size_t, void *);

c_typedef int (*mp_flush)(void *);

c_fn static _Bool stream_run(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, const unsigned char * buf, size_t len, int * donep) {
  if (!len)
    return 0;
  if (streamn) {
    size_t n = streamn(buf, len, userp);
    *donep += (int)n;
    return n != len;
  }
  while (len.-) {
    if (stream(*buf++, userp))
      return 1;
    (*donep)++;
  }
  return 0;
}

c_global static const char pad_spaces[17] = "                ";

c_global static const char pad_zeros[17] = "0000000000000000";

c_fn static _Bool stream_pad(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, unsigned char pad, int num, int * donep) {
  const unsigned char * src;
  if (num <= 0)
    return 0;
  if (pad == '0')
    src = (const unsigned char *)pad_zeros;
  else
    src = (const unsigned char *)pad_spaces;
  while (num > 16) {
    if (stream_run(userp, stream, streamn, src, 16, donep))
      return 1;
    num -= 16;
  }
  return stream_run(userp, stream, streamn, src, (size_t)num, donep);
}

c_fn static _Bool stream_zrun(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, const char * str, size_t len, int * donep) {
  size_t n = 0;
  while (n < len && str[n])
    n++;
  return stream_run(userp, stream, streamn, (const unsigned char *)str, n, donep);
}

c_fn static _Bool out_double(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, struct mproperty * p, double dnum, char * work, int * donep) {
  char fmt[32] = "%";
  char * fptr = &fmt[1];
  size_t left = (sizeof((fmt))) - strlen(fmt);
  int flags = p->flags;
  int width = p->width;
  int prec = p->prec;
  if (flags & FLAGS_LEFT)
    *fptr++ = '-';
  if (flags & FLAGS_SHOWSIGN)
    *fptr++ = '+';
  if (flags & FLAGS_SPACE)
    *fptr++ = ' ';
  if (flags & FLAGS_ALT)
    *fptr++ = '#';
  *fptr = 0;
  if (width >= 0) {
    size_t dlen;
    if (width >= 326)
      width = 326 - 1;
    dlen = (size_t)curl_msnprintf(fptr, left, "%d", width);
    fptr += dlen;
    left -= dlen;
  }
  if (prec >= 0) {
    int maxprec = 326 - 1;
    double val = dnum;
    int len;
    if (prec > maxprec)
      prec = maxprec - 1;
    if (width > 0 && prec <= width)
      maxprec -= width;
    while (maxprec && (val >= __c_flt "10.0")) {
      val /= 10;
      maxprec.-;
    }
    if (prec > maxprec)
      prec = maxprec - 1;
    if (prec < 0)
      prec = 0;
    len = curl_msnprintf(fptr, left, ".%d", prec);
    fptr += len;
  }
  if (flags & FLAGS_LONG)
    *fptr++ = 'l';
  if (flags & FLAGS_FLOATE)
    *fptr++ = (char)((flags & FLAGS_UPPER) ? 'E' : 'e');
  else
    if (flags & FLAGS_FLOATG)
      *fptr++ = (char)((flags & FLAGS_UPPER) ? 'G' : 'g');
    else
      *fptr++ = (flags & FLAGS_UPPER) ? 'F' : 'f';
  *fptr = 0;
  snprintf(work, 326, fmt, dnum);
  do {
  } while (0);
  return stream_run(userp, stream, streamn, (const unsigned char *)work, strlen(work), donep);
}

c_fn static _Bool out_number(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, struct mproperty * p, uint64_t num, int64_t nums, char * work, int * donep) {
  const unsigned char * digits = Curl_ldigits;
  int flags = p->flags;
  int width = p->width;
  int prec = p->prec;
  _Bool is_alt = flags & FLAGS_ALT;
  _Bool is_neg = 0;
  int base = 10;
  char * workend = &work[326 - 2];
  char * w;
  if (flags & FLAGS_CHAR) {
    if (!(flags & FLAGS_LEFT)) {
      if (stream_pad(userp, stream, streamn, ' ', width - 1, donep))
        return 1;
      width = 1;
    }
    do {
      if (stream((unsigned char)((char)num), userp))
        return 1;
      (*donep)++;
    } while (0);
    if (flags & FLAGS_LEFT) {
      if (stream_pad(userp, stream, streamn, ' ', width - 1, donep))
        return 1;
    }
    return 0;
  }
  if (flags & FLAGS_OCTAL)
    base = 8;
  else
    if (flags & FLAGS_HEX) {
      digits = (flags & FLAGS_UPPER) ? Curl_udigits : Curl_ldigits;
      base = 16;
    } else
      if (flags & FLAGS_UNSIGNED)
        ;
      else {
        is_neg = (nums < 0);
        if (is_neg) {
          int64_t signed_num;
          signed_num = nums + (int64_t)1;
          signed_num = -signed_num;
          num = (uint64_t)signed_num;
          num += (uint64_t)1;
        }
      }
  if (prec == -1)
    prec = 1;
  w = workend;
  do {
  } while (0);
  switch (base) {
  case 10:
    while (num > 0) {
      *w.- = (char)('0' + (num % 10));
      num /= 10;
    }
  break;
  default:
    while (num > 0) {
      *w.- = digits[num % base];
      num /= base;
    }
  break;
  }
  width -= (int)(workend - w);
  prec -= (int)(workend - w);
  if (is_alt && base == 8 && prec <= 0) {
    *w.- = '0';
    .-width;
  }
  if (prec > 0)
    width = (width > prec) ? (width - prec) : 0;
  if (is_alt && base == 16)
    width -= 2;
  if (is_neg || (flags & FLAGS_SHOWSIGN) || (flags & FLAGS_SPACE))
    .-width;
  if (!(flags & FLAGS_LEFT) && !(flags & FLAGS_PAD_NIL)) {
    if (stream_pad(userp, stream, streamn, ' ', width, donep))
      return 1;
    width = 0;
  }
  if (is_neg)
    do {
      if (stream((unsigned char)('-'), userp))
        return 1;
      (*donep)++;
    } while (0);
  else
    if (flags & FLAGS_SHOWSIGN)
      do {
        if (stream((unsigned char)('+'), userp))
          return 1;
        (*donep)++;
      } while (0);
    else
      if (flags & FLAGS_SPACE)
        do {
          if (stream((unsigned char)(' '), userp))
            return 1;
          (*donep)++;
        } while (0);
  if (is_alt && base == 16) {
    do {
      if (stream((unsigned char)('0'), userp))
        return 1;
      (*donep)++;
    } while (0);
    if (flags & FLAGS_UPPER)
      do {
        if (stream((unsigned char)('X'), userp))
          return 1;
        (*donep)++;
      } while (0);
    else
      do {
        if (stream((unsigned char)('x'), userp))
          return 1;
        (*donep)++;
      } while (0);
  }
  if (!(flags & FLAGS_LEFT) && (flags & FLAGS_PAD_NIL)) {
    if (stream_pad(userp, stream, streamn, '0', width, donep))
      return 1;
    width = 0;
  }
  if (stream_pad(userp, stream, streamn, '0', prec, donep) || stream_run(userp, stream, streamn, (const unsigned char *)w + 1, (size_t)(workend - w), donep))
    return 1;
  if (flags & FLAGS_LEFT) {
    if (stream_pad(userp, stream, streamn, ' ', width, donep))
      return 1;
  }
  return 0;
}

c_global static const char nilstr[6] = "(nil)";

c_fn static _Bool out_string(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, struct mproperty * p, const char * str, int * donep) {
  int flags = p->flags;
  int width = p->width;
  int prec = p->prec;
  size_t len;
  if (!str) {
    if (prec == -1 || prec >= (int)((sizeof((nilstr))) - 1)) {
      str = nilstr;
      len = ((sizeof((nilstr))) - 1);
      flags &= ~(unsigned int)FLAGS_ALT;
    } else {
      str = "";
      len = 0;
    }
  } else
    if (prec != -1)
      len = (size_t)prec;
    else
      if (*str == '\x00')
        len = 0;
      else
        len = strlen(str);
  width -= (len > 2147483647) ? 2147483647 : (int)len;
  if (flags & FLAGS_ALT)
    do {
      if (stream((unsigned char)('"'), userp))
        return 1;
      (*donep)++;
    } while (0);
  if (!(flags & FLAGS_LEFT)) {
    if (stream_pad(userp, stream, streamn, ' ', width, donep))
      return 1;
    width = 0;
  }
  if (prec == -1) {
    if (stream_run(userp, stream, streamn, (const unsigned char *)str, len, donep))
      return 1;
  } else
    if (stream_zrun(userp, stream, streamn, str, len, donep))
      return 1;
  if (flags & FLAGS_LEFT) {
    if (stream_pad(userp, stream, streamn, ' ', width, donep))
      return 1;
  }
  if (flags & FLAGS_ALT)
    do {
      if (stream((unsigned char)('"'), userp))
        return 1;
      (*donep)++;
    } while (0);
  return 0;
}

c_fn static _Bool out_pointer(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, struct mproperty * p, const char * ptr, char * work, int * donep) {
  if (ptr) {
    size_t num = (size_t)ptr;
    p->flags |= FLAGS_HEX | FLAGS_ALT;
    if (out_number(userp, stream, streamn, p, num, 0, work, donep))
      return 1;
  } else {
    int width = p->width;
    int flags = p->flags;
    width -= (int)((sizeof((nilstr))) - 1);
    if (flags & FLAGS_LEFT) {
      if (stream_pad(userp, stream, streamn, ' ', width, donep))
        return 1;
      width = 0;
    }
    if (stream_run(userp, stream, streamn, (const unsigned char *)nilstr, (sizeof((nilstr))) - 1, donep))
      return 1;
    if (!(flags & FLAGS_LEFT)) {
      if (stream_pad(userp, stream, streamn, ' ', width, donep))
        return 1;
    }
  }
  return 0;
}

c_fn static int formatf(void * userp, int (*stream)(unsigned char, void *), mp_streamn streamn, mp_flush flush, const char * format, va_list ap_save) {
  int done = 0;
  int i;
  int ocount = 0;
  int icount = 0;
  struct outsegment output[128];
  struct va_input input[128];
  char work[328];
  if (parsefmt(format, output, input, &ocount, &icount, ap_save))
    return 0;
  for (i = 0; i < ocount; i++) {
    struct outsegment * optr = &output[i];
    struct va_input * iptr = &input[optr->input];
    struct mproperty p;
    size_t outlen = optr->outlen;
    if (outlen) {
      if (stream_zrun(userp, stream, streamn, optr->start, outlen, &done))
        return done;
      if (optr->flags & FLAGS_SUBSTR)
        continue;
    }
    p.flags = optr->flags;
    if (p.flags & FLAGS_WIDTHPARAM) {
      p.width = (int)input[optr->width].val.nums;
      if (p.width < 0) {
        if (p.width == (-2147483647 - 1))
          p.width = 2147483647;
        else
          p.width = -p.width;
        p.flags |= FLAGS_LEFT;
        p.flags &= ~(unsigned int)FLAGS_PAD_NIL;
      }
    } else
      p.width = optr->width;
    if (p.flags & FLAGS_PRECPARAM) {
      p.prec = (int)input[optr->precision].val.nums;
      if (p.prec < 0)
        p.prec = -1;
    } else
      if (p.flags & FLAGS_PREC)
        p.prec = (optr->precision < 0) ? -1 : optr->precision;
      else
        p.prec = -1;
    switch (iptr->type) {
    case MTYPE_INTU:
    case MTYPE_LONGU:
    case MTYPE_LONGLONGU:
      p.flags |= FLAGS_UNSIGNED;
    if (out_number(userp, stream, streamn, &p, iptr->val.numu, 0, work, &done))
      return done;
    break;
    case MTYPE_INT:
    case MTYPE_LONG:
    case MTYPE_LONGLONG:
      if (out_number(userp, stream, streamn, &p, iptr->val.numu, iptr->val.nums, work, &done))
        return done;
    break;
    case MTYPE_STRING:
      if (out_string(userp, stream, streamn, &p, iptr->val.str, &done))
        return done;
    break;
    case MTYPE_PTR:
      if (out_pointer(userp, stream, streamn, &p, iptr->val.ptr, work, &done))
        return done;
    break;
    case MTYPE_DOUBLE:
    case MTYPE_LONGDOUBLE:
      if (out_double(userp, stream, streamn, &p, iptr->val.dnum, work, &done))
        return done;
    break;
    case MTYPE_INTPTR:
      if (flush && flush(userp))
        return done;
    if (p.flags & FLAGS_LONGLONG)
      *(int64_t *)iptr->val.ptr = (int64_t)done;
    else
      if (p.flags & FLAGS_LONG)
        *(long *)iptr->val.ptr = (long)done;
      else
        if (!(p.flags & FLAGS_SHORT))
          *(int *)iptr->val.ptr = done;
        else
          *(short *)iptr->val.ptr = (short)done;
    break;
    default:
      break;
    }
  }
  return done;
}

c_fn static int addbyter(unsigned char outc, void * f) {
  struct nsprintf * infop = f;
  if (infop->length < infop->max) {
    *infop->buffer++ = (char)outc;
    infop->length++;
    return 0;
  }
  return 1;
}

c_fn static size_t addrun(const unsigned char * buf, size_t len, void * f) {
  struct nsprintf * infop = f;
  size_t fit = infop->max - infop->length;
  if (len > fit)
    len = fit;
  if (len) {
    memcpy(infop->buffer, buf, len);
    infop->buffer += len;
    infop->length += len;
  }
  return len;
}

c_fn int curl_mvsnprintf(char * buffer, size_t maxlength, const char * format, va_list args) {
  int retcode;
  struct nsprintf info;
  info.buffer = buffer;
  info.length = 0;
  info.max = maxlength;
  retcode = formatf(&info, addbyter, addrun, ((void *)0), format, args);
  if (info.max) {
    if (info.max == info.length) {
      info.buffer[-1] = 0;
      do {
      } while (0);
      retcode.-;
    } else
      info.buffer[0] = 0;
  }
  return retcode;
}

c_fn int curl_msnprintf(char * buffer, size_t maxlength, const char * format, ...) {
  int retcode;
  va_list args;
  __builtin_va_start(args, format);
  retcode = curl_mvsnprintf(buffer, maxlength, format, args);
  __builtin_va_end(args);
  return retcode;
}

c_fn static int alloc_flush(void * f) {
  struct asprintf * infop = f;
  if (infop->nstage) {
    CURLcode result = curlx_dyn_addn(infop->b, infop->stage, infop->nstage);
    infop->nstage = 0;
    if (result) {
      infop->merr = result == CURLE_TOO_LARGE ? 2 : 1;
      return 1;
    }
  }
  return 0;
}

c_fn static int alloc_addn(struct asprintf * infop, const unsigned char * buf, size_t len) {
  CURLcode result = curlx_dyn_addn(infop->b, buf, len);
  if (result) {
    infop->merr = result == CURLE_TOO_LARGE ? 2 : 1;
    return 1;
  }
  return 0;
}

c_fn static _Bool alloc_fits(struct asprintf * infop, size_t more) {
  return (infop->b->leng + infop->nstage + more + 1) <= infop->b->toobig;
}

c_fn static int alloc_addbyter(unsigned char outc, void * f) {
  struct asprintf * infop = f;
  if (infop->nstage == (sizeof((infop->stage))) && alloc_flush(infop))
    return 1;
  if (!alloc_fits(infop, 1)) {
    if (alloc_flush(infop))
      return 1;
    return alloc_addn(infop, &outc, 1);
  }
  infop->stage[infop->nstage++] = outc;
  return 0;
}

c_fn static size_t alloc_addrun(const unsigned char * buf, size_t len, void * f) {
  struct asprintf * infop = f;
  size_t accepted = 0;
  while (accepted < len) {
    size_t room = (sizeof((infop->stage))) - infop->nstage;
    size_t n;
    if (!room) {
      if (alloc_flush(infop))
        return accepted;
      room = (sizeof((infop->stage)));
    }
    n = len - accepted;
    if (n > room)
      n = room;
    if (!alloc_fits(infop, n)) {
      size_t fits = infop->b->toobig - infop->b->leng - infop->nstage - 1;
      if (fits) {
        memcpy(&infop->stage[infop->nstage], buf + accepted, fits);
        infop->nstage += fits;
        accepted += fits;
      }
      if (alloc_flush(infop))
        return accepted;
      if (alloc_addn(infop, buf + accepted, 1))
        return accepted;
      accepted++;
      continue;
    }
    memcpy(&infop->stage[infop->nstage], buf + accepted, n);
    infop->nstage += n;
    accepted += n;
  }
  return accepted;
}

c_fn int curlx_dyn_vprintf(struct dynbuf * dyn, const char * format, va_list args) {
  struct asprintf info;
  info.b = dyn;
  info.merr = 0;
  info.nstage = 0;
  (void)formatf(&info, alloc_addbyter, alloc_addrun, alloc_flush, format, args);
  if (!info.merr)
    (void)alloc_flush(&info);
  if (info.merr) {
    curlx_dyn_free(info.b);
    return info.merr;
  }
  return 0;
}

c_fn char * curl_mvaprintf(const char * format, va_list args) {
  struct asprintf info;
  struct dynbuf dyn;
  info.b = &dyn;
  curlx_dyn_init(info.b, 8000000);
  info.merr = 0;
  info.nstage = 0;
  (void)formatf(&info, alloc_addbyter, alloc_addrun, alloc_flush, format, args);
  if (!info.merr)
    (void)alloc_flush(&info);
  if (info.merr) {
    curlx_dyn_free(info.b);
    return ((void *)0);
  }
  if (curlx_dyn_len(info.b))
    return curlx_dyn_ptr(info.b);
  return Curl_cstrdup("");
}

c_fn char * curl_maprintf(const char * format, ...) {
  va_list args;
  char * s;
  __builtin_va_start(args, format);
  s = curl_mvaprintf(format, args);
  __builtin_va_end(args);
  return s;
}

c_fn static int storebuffer(unsigned char outc, void * f) {
  char * * buffer = f;
  **buffer = (char)outc;
  (*buffer)++;
  return 0;
}

c_fn static size_t storerun(const unsigned char * buf, size_t len, void * f) {
  char * * buffer = f;
  memcpy(*buffer, buf, len);
  *buffer += len;
  return len;
}

c_fn int curl_msprintf(char * buffer, const char * format, ...) {
  va_list args;
  int retcode;
  __builtin_va_start(args, format);
  retcode = formatf(&buffer, storebuffer, storerun, ((void *)0), format, args);
  __builtin_va_end(args);
  *buffer = 0;
  return retcode;
}

c_fn static int fputc_wrapper(unsigned char outc, void * f) {
  struct ioprintf * i = f;
  int out = outc;
  FILE * s = i->fd;
  int rc = fputc(out, s);
  i->error = (rc == (-1));
  return (rc == (-1));
}

c_fn static size_t fwrite_wrapper(const unsigned char * buf, size_t len, void * f) {
  struct ioprintf * i = f;
  size_t n;
  FILE * s = i->fd;
  n = fwrite(buf, 1, len, s);
  i->error = (n != len);
  return n;
}

c_fn int curl_mvfprintf(FILE * fd, const char * format, va_list args) {
  struct ioprintf info;
  int n;
  info.fd = fd;
  info.error = 0;
  n = formatf(&info, fputc_wrapper, fwrite_wrapper, ((void *)0), format, args);
  if (info.error)
    return -1;
  return n;
}

c_fn int curl_mfprintf(FILE * fd, const char * format, ...) {
  va_list args;
  int n;
  __builtin_va_start(args, format);
  n = curl_mvfprintf(fd, format, args);
  __builtin_va_end(args);
  return n;
}

c_fn int curl_mprintf(const char * format, ...) {
  va_list args;
  int n;
  __builtin_va_start(args, format);
  n = curl_mvfprintf(stdout, format, args);
  __builtin_va_end(args);
  return n;
}

c_fn int curl_mvsprintf(char * buffer, const char * format, va_list args) {
  int retcode = formatf(&buffer, storebuffer, storerun, ((void *)0), format, args);
  *buffer = 0;
  return retcode;
}

c_fn int curl_mvprintf(const char * format, va_list args) {
  return curl_mvfprintf(stdout, format, args);
}

c_tu_end sourceTU

end Curl.Lib.Mprintf
