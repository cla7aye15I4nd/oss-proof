import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHttp.HttpClient

open C99

c_tu_begin sourceTU "crypto/http/http_client.c"


c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ossl_http_req_ctx_st;

c_typedef struct ossl_http_req_ctx_st OSSL_HTTP_REQ_CTX;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strpbrk(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strpbrk(const char * __s, const char * __accept);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto int BIO_test_flags(const BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_method_type(const BIO * b);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_get_line(BIO * bio, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto const BIO_METHOD * BIO_f_buffer(void);

c_proto int BIO_wait(BIO * bio, time_t max_time, unsigned int nap_milliseconds);

c_proto int BIO_do_connect_retry(BIO * bio, int timeout, int nap_milliseconds);

c_enum BIO_hostserv_priorities { BIO_PARSE_PRIO_HOST, BIO_PARSE_PRIO_SERV };

c_proto int BIO_parse_hostserv(const char * hostserv, char * * host, char * * service, enum BIO_hostserv_priorities hostserv_prio);

c_proto BIO * BIO_new_connect(const char * host_port);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_proto BIO * ASN1_item_i2d_mem_bio(const ASN1_ITEM * it, const ASN1_VALUE * val);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int EVP_EncodeBlock(unsigned char * t, const unsigned char * f, int n);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_error(void);

c_proto void ERR_add_error_data(int num, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto OSSL_HTTP_REQ_CTX * OSSL_HTTP_REQ_CTX_new(BIO * wbio, BIO * rbio, int buf_size);

c_proto void OSSL_HTTP_REQ_CTX_free(OSSL_HTTP_REQ_CTX * rctx);

c_proto int OSSL_HTTP_REQ_CTX_set_request_line(OSSL_HTTP_REQ_CTX * rctx, int method_POST, const char * server, const char * port, const char * path);

c_proto int OSSL_HTTP_REQ_CTX_add1_header(OSSL_HTTP_REQ_CTX * rctx, const char * name, const char * value);

c_proto int OSSL_HTTP_REQ_CTX_set_expected(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, int asn1, int timeout, int keep_alive);

c_proto int OSSL_HTTP_REQ_CTX_nbio(OSSL_HTTP_REQ_CTX * rctx);

c_proto BIO * OSSL_HTTP_REQ_CTX_exchange(OSSL_HTTP_REQ_CTX * rctx);

c_proto int OSSL_HTTP_is_alive(const OSSL_HTTP_REQ_CTX * rctx);

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto OSSL_HTTP_REQ_CTX * OSSL_HTTP_open(const char * server, const char * port, const char * proxy, const char * no_proxy, int use_ssl, BIO * bio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int buf_size, int overall_timeout);

c_proto int OSSL_HTTP_set1_request(OSSL_HTTP_REQ_CTX * rctx, const char * path, const struct stack_st_CONF_VALUE * headers, const char * content_type, BIO * req, const char * expected_content_type, int expect_asn1, size_t max_resp_len, int timeout, int keep_alive);

c_proto BIO * OSSL_HTTP_exchange(OSSL_HTTP_REQ_CTX * rctx, char * * redirection_url);

c_proto int OSSL_HTTP_close(OSSL_HTTP_REQ_CTX * rctx, int ok);

c_proto int OSSL_HTTP_parse_url(const char * url, int * pssl, char * * puser, char * * phost, char * * pport, int * pport_num, char * * ppath, char * * pquery, char * * pfrag);

c_proto const char * OSSL_HTTP_adapt_proxy(const char * proxy, const char * no_proxy, const char * server, int use_ssl);

c_proto int OSSL_trace_string(BIO * out, int text, int full, const unsigned char * data, size_t size);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_struct ossl_http_req_ctx_st {
  int state;
  unsigned char * buf;
  int buf_size;
  int free_wbio;
  BIO * wbio;
  BIO * rbio;
  OSSL_HTTP_bio_cb_t upd_fn;
  void * upd_arg;
  int use_ssl;
  char * proxy;
  char * server;
  char * port;
  BIO * mem;
  BIO * req;
  int method_POST;
  int text;
  char * expected_ct;
  int expect_asn1;
  unsigned char * pos;
  long len_to_send;
  size_t resp_len;
  size_t max_resp_len;
  int keep_alive;
  time_t max_time;
  time_t max_total_time;
  char * redirection_url;
  size_t max_hdr_lines;
  int status_code;
  int got_text;
  int found_expected_ct;
  int found_keep_alive;
  size_t resp_hdr_lines;
  size_t err_content_len;
};

c_fn static int no_crlf(const char * component, const char * value) {
  if (value != ((void *)0) && strpbrk(value, "\x0d\x0a") != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 113, __func__), ERR_set_error)(61, (262 | (2 << 18L)), "CR or LF character in %s", component);
    return 0;
  }
  return 1;
}

c_fn OSSL_HTTP_REQ_CTX * OSSL_HTTP_REQ_CTX_new(BIO * wbio, BIO * rbio, int buf_size) {
  OSSL_HTTP_REQ_CTX * rctx;
  if (wbio == ((void *)0) || rbio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 125, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((rctx = CRYPTO_zalloc((sizeof((*rctx))), "crypto/http/http_client.c", 129)) == ((void *)0))
    return ((void *)0);
  rctx->state = (0 | 4096);
  rctx->buf_size = buf_size > 0 ? buf_size : (4 * 1024);
  rctx->buf = CRYPTO_malloc(rctx->buf_size, "crypto/http/http_client.c", 133);
  rctx->wbio = wbio;
  rctx->rbio = rbio;
  rctx->max_hdr_lines = 256;
  if (rctx->buf == ((void *)0)) {
    CRYPTO_free(rctx, "crypto/http/http_client.c", 138);
    return ((void *)0);
  }
  rctx->max_resp_len = (100 * 1024);
  return rctx;
}

c_fn void OSSL_HTTP_REQ_CTX_free(OSSL_HTTP_REQ_CTX * rctx) {
  if (rctx == ((void *)0))
    return;
  if (rctx->free_wbio)
    BIO_free_all(rctx->wbio);
  BIO_free(rctx->mem);
  BIO_free(rctx->req);
  CRYPTO_free(rctx->buf, "crypto/http/http_client.c", 160);
  CRYPTO_free(rctx->proxy, "crypto/http/http_client.c", 161);
  CRYPTO_free(rctx->server, "crypto/http/http_client.c", 162);
  CRYPTO_free(rctx->port, "crypto/http/http_client.c", 163);
  CRYPTO_free(rctx->expected_ct, "crypto/http/http_client.c", 164);
  CRYPTO_free(rctx, "crypto/http/http_client.c", 165);
}

c_fn BIO * OSSL_HTTP_REQ_CTX_get0_mem_bio(const OSSL_HTTP_REQ_CTX * rctx) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 171, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  return rctx->mem;
}

c_fn size_t OSSL_HTTP_REQ_CTX_get_resp_len(const OSSL_HTTP_REQ_CTX * rctx) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 180, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return rctx->resp_len;
}

c_fn void OSSL_HTTP_REQ_CTX_set_max_response_length(OSSL_HTTP_REQ_CTX * rctx, unsigned long len) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 190, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return;
  }
  rctx->max_resp_len = len != 0 ? (size_t)len : (100 * 1024);
}

c_fn int OSSL_HTTP_REQ_CTX_set_request_line(OSSL_HTTP_REQ_CTX * rctx, int method_POST, const char * server, const char * port, const char * path) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 206, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!no_crlf("server", server) || !no_crlf("port", port) || !no_crlf("path", path))
    return 0;
  BIO_free(rctx->mem);
  if ((rctx->mem = BIO_new(BIO_s_mem())) == ((void *)0))
    return 0;
  rctx->method_POST = method_POST != 0;
  if (BIO_printf(rctx->mem, "%s ", rctx->method_POST ? "POST" : "GET") <= 0)
    return 0;
  if (server != ((void *)0)) {
    if (BIO_printf(rctx->mem, "http://%s", server) <= 0)
      return 0;
    if (port != ((void *)0) && BIO_printf(rctx->mem, ":%s", port) <= 0)
      return 0;
  }
  if (path == ((void *)0)) {
    path = "/";
  } else
    if (strncmp(path, "http://", (sizeof(("http://"))) - 1) == 0) {
      if (server != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 237, __func__), ERR_set_error)((61), ((262 | (2 << 18L))), ((void *)0));
        return 0;
      }
    } else
      if (path[0] != '/' && BIO_printf(rctx->mem, "/") <= 0) {
        return 0;
      }
  if (BIO_printf(rctx->mem, "%s HTTP/1.0\x0d\x0a", path) <= 0)
    return 0;
  rctx->resp_len = 0;
  rctx->state = (1 | 4096);
  return 1;
}

c_fn int OSSL_HTTP_REQ_CTX_add1_header(OSSL_HTTP_REQ_CTX * rctx, const char * name, const char * value) {
  if (rctx == ((void *)0) || name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 259, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rctx->mem == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 263, __func__), ERR_set_error)((61), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!no_crlf("header name", name) || !no_crlf("header value", value))
    return 0;
  if (BIO_puts(rctx->mem, name) <= 0)
    return 0;
  if (value != ((void *)0)) {
    if (BIO_write(rctx->mem, ": ", 2) != 2)
      return 0;
    if (BIO_puts(rctx->mem, value) <= 0)
      return 0;
  }
  return BIO_write(rctx->mem, "\x0d\x0a", 2) == 2;
}

c_fn int OSSL_HTTP_REQ_CTX_set_expected(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, int asn1, int timeout, int keep_alive) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 286, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (keep_alive != 0 && rctx->state != (0 | 4096) && rctx->state != (1 | 4096)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 292, __func__), ERR_set_error)((61), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  CRYPTO_free(rctx->expected_ct, "crypto/http/http_client.c", 296);
  rctx->expected_ct = ((void *)0);
  if (content_type != ((void *)0) && (rctx->expected_ct = CRYPTO_strdup(content_type, "crypto/http/http_client.c", 299)) == ((void *)0))
    return 0;
  rctx->expect_asn1 = asn1;
  if (timeout >= 0)
    rctx->max_time = timeout > 0 ? time(((void *)0)) + timeout : 0;
  else
    rctx->max_time = rctx->max_total_time;
  rctx->keep_alive = keep_alive;
  return 1;
}

c_fn static int set1_content(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, BIO * req) {
  long req_len = 0;
  FILE * fp = ((void *)0);
  if (rctx == ((void *)0) || (req == ((void *)0) && content_type != ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 320, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rctx->keep_alive != 0 && !OSSL_HTTP_REQ_CTX_add1_header(rctx, "Connection", "keep-alive"))
    return 0;
  BIO_free(rctx->req);
  rctx->req = ((void *)0);
  if (req == ((void *)0))
    return 1;
  if (!rctx->method_POST) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 333, __func__), ERR_set_error)((61), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (content_type == ((void *)0)) {
    rctx->text = 1;
  } else {
    if (OPENSSL_strncasecmp(content_type, "text/", (sizeof(("text/"))) - 1) == 0)
      rctx->text = 1;
    if (!OSSL_HTTP_REQ_CTX_add1_header(rctx, "Content-Type", content_type))
      return 0;
  }
  if (BIO_method_type(req) == (2 | 1024)) {
    if (BIO_ctrl(req, 107, 0, (char *)(&fp)) == 1 && fseek(fp, 0, 2) == 0) {
      req_len = ftell(fp);
      (void)fseek(fp, 0, 0);
    } else {
      fp = ((void *)0);
    }
  } else {
    req_len = BIO_ctrl(req, 3, 0, ((void *)0));
  }
  if ((fp != ((void *)0) || req_len > 0) && BIO_printf(rctx->mem, "Content-Length: %ld\x0d\x0a", req_len) < 0)
    return 0;
  if (!BIO_up_ref(req))
    return 0;
  rctx->req = req;
  return 1;
}

c_fn int OSSL_HTTP_REQ_CTX_set1_req(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, const ASN1_ITEM * it, const ASN1_VALUE * req) {
  BIO * mem = ((void *)0);
  int res = 1;
  if (req != ((void *)0))
    res = (mem = ASN1_item_i2d_mem_bio(it, req)) != ((void *)0);
  res = res && set1_content(rctx, content_type, mem);
  BIO_free(mem);
  return res;
}

c_fn void OSSL_HTTP_REQ_CTX_set_max_response_hdr_lines(OSSL_HTTP_REQ_CTX * rctx, size_t count) {
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 397, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return;
  }
  rctx->max_hdr_lines = count;
}

c_fn static int add1_headers(OSSL_HTTP_REQ_CTX * rctx, const struct stack_st_CONF_VALUE * headers, const char * host) {
  int i;
  int add_host = host != ((void *)0) && *host != '\x00';
  CONF_VALUE * hdr;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(headers)); i++) {
    hdr = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(headers), (i)));
    if (add_host && OPENSSL_strcasecmp("host", hdr->name) == 0)
      add_host = 0;
    if (!OSSL_HTTP_REQ_CTX_add1_header(rctx, hdr->name, hdr->value))
      return 0;
  }
  if (add_host && !OSSL_HTTP_REQ_CTX_add1_header(rctx, "Host", host))
    return 0;
  return 1;
}

c_fn static OSSL_HTTP_REQ_CTX * http_req_ctx_new(int free_wbio, BIO * wbio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int use_ssl, const char * proxy, const char * server, const char * port, int buf_size, int overall_timeout) {
  OSSL_HTTP_REQ_CTX * rctx = OSSL_HTTP_REQ_CTX_new(wbio, rbio, buf_size);
  if (rctx == ((void *)0)) {
    if (bio_update_fn != ((void *)0)) {
      BIO * upd = (*bio_update_fn)(wbio, arg, 0, 0);
      if (upd != ((void *)0))
        wbio = upd;
    }
    if (free_wbio)
      BIO_free_all(wbio);
    return ((void *)0);
  }
  rctx->free_wbio = free_wbio;
  rctx->upd_fn = bio_update_fn;
  rctx->upd_arg = arg;
  rctx->use_ssl = use_ssl;
  if (proxy != ((void *)0) && (rctx->proxy = CRYPTO_strdup(proxy, "crypto/http/http_client.c", 449)) == ((void *)0))
    goto err;
  if (server != ((void *)0) && (rctx->server = CRYPTO_strdup(server, "crypto/http/http_client.c", 452)) == ((void *)0))
    goto err;
  if (port != ((void *)0) && (rctx->port = CRYPTO_strdup(port, "crypto/http/http_client.c", 455)) == ((void *)0))
    goto err;
  rctx->max_total_time = overall_timeout > 0 ? time(((void *)0)) + overall_timeout : 0;
  return rctx;
  err:
  (void)OSSL_HTTP_close(rctx, 0);
  return ((void *)0);
}

c_fn static int parse_http_line1(char * line, int * found_keep_alive) {
  int i;
  int retcode;
  char * code;
  char * reason;
  char * end;
  if (!((strncmp(line, "HTTP/1.", (sizeof(("HTTP/1."))) - 1) == 0) ? ((line) += (sizeof(("HTTP/1."))) - 1, 1) : 0))
    goto err;
  *found_keep_alive = *line > '0';
  for (code = line; *code != '\x00' && !(ossl_ctype_check((*code), 8)); code++)
    continue;
  if (*code == '\x00')
    goto err;
  while (*code != '\x00' && (ossl_ctype_check((*code), 8)))
    code++;
  if (*code == '\x00')
    goto err;
  for (reason = code; *reason != '\x00' && !(ossl_ctype_check((*reason), 8)); reason++)
    continue;
  if (*reason == '\x00')
    goto err;
  *reason++ = '\x00';
  retcode = strtoul(code, &end, 10);
  if (*end != '\x00')
    goto err;
  while (*reason != '\x00' && (ossl_ctype_check((*reason), 8)))
    reason++;
  if (*reason != '\x00') {
    for (end = reason + strlen(reason) - 1; (ossl_ctype_check((*end), 8)); end.-)
      *end = '\x00';
  }
  switch (retcode) {
  case 200:
  case 301:
  case 302:
    return retcode;
  default:
    if (retcode == 404 || retcode < 400) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 531, __func__), ERR_set_error)(61, 114, "code=%s", code);
      if (*reason != '\x00')
        ERR_add_error_data(2, ", reason=", reason);
    }
  return retcode;
  }
  err:
  for (i = 0; i < 60 && line[i] != '\x00'; i++)
    if (!(ossl_ctype_check((line[i]), 256)))
      line[i] = ' ';
  line[i] = '\x00';
  (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 543, __func__), ERR_set_error)(61, 126, "content=%s", line);
  return 0;
}

c_fn static int check_max_len(const char * desc, size_t max_len, size_t len) {
  if (max_len != 0 && len > max_len) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 550, __func__), ERR_set_error)(61, 117, "%s length=%zu, max=%zu", desc, len, max_len);
    return 0;
  }
  return 1;
}

c_fn static int check_set_resp_len(const char * desc, OSSL_HTTP_REQ_CTX * rctx, size_t len) {
  if (!check_max_len(desc, rctx->max_resp_len, len))
    return 0;
  if (rctx->resp_len != 0 && rctx->resp_len != len) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 562, __func__), ERR_set_error)(61, 120, "%s length=%zu, Content-Length=%zu", desc, len, rctx->resp_len);
    return 0;
  }
  rctx->resp_len = len;
  return 1;
}

c_fn static int may_still_retry(time_t max_time, int * ptimeout) {
  time_t time_diff;
  time_t now = time(((void *)0));
  if (max_time != 0) {
    if (max_time < now) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 576, __func__), ERR_set_error)((61), (129), ((void *)0));
      return 0;
    }
    time_diff = max_time - now;
    *ptimeout = time_diff > 2147483647 ? 2147483647 : (int)time_diff;
  }
  return 1;
}

c_fn int OSSL_HTTP_REQ_CTX_nbio(OSSL_HTTP_REQ_CTX * rctx) {
  int i;
  long n;
  size_t resp_len;
  const unsigned char * p;
  char * buf;
  char * key;
  char * value;
  char * line_end = ((void *)0);
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 598, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rctx->mem == ((void *)0) || rctx->wbio == ((void *)0) || rctx->rbio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 602, __func__), ERR_set_error)((61), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  rctx->redirection_url = ((void *)0);
  next_io:
  buf = (char *)rctx->buf;
  if ((rctx->state & 4096) == 0) {
    if (rctx->expect_asn1 && (rctx->state == 5 || rctx->state == 6)) {
      n = BIO_read(rctx->rbio, buf, rctx->buf_size);
    } else {
      (void)ERR_set_mark();
      n = BIO_gets(rctx->rbio, buf, rctx->buf_size);
      if (n == -2) {
        (void)ERR_pop_to_mark();
        n = BIO_get_line(rctx->rbio, buf, rctx->buf_size);
      } else {
        (void)ERR_clear_last_mark();
      }
    }
    if (n <= 0) {
      if (rctx->state == 9) {
        if ((0))
          ((void)0);
        (void)check_set_resp_len("error response content", rctx, rctx->err_content_len);
        return 0;
      }
      if (BIO_test_flags(rctx->rbio, 8))
        return -1;
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 633, __func__), ERR_set_error)((61), (128), ((void *)0));
      return 0;
    }
    if (BIO_write(rctx->mem, buf, n) != n)
      return 0;
  }
  switch (rctx->state) {
  case (0 | 4096):
  default:
    return 0;
  case (1 | 4096):
    if (BIO_write(rctx->mem, "\x0d\x0a", 2) != 2) {
      rctx->state = (0 | 4096);
      return 0;
    }
  rctx->state = (2 | 4096);
  case (2 | 4096):
    rctx->len_to_send = BIO_ctrl(rctx->mem, 3, 0, (char *)(&rctx->pos));
  rctx->state = (3 | 4096);
  case (3 | 4096):
  case (4 | 4096):
  case (5 | 4096):
    if (rctx->len_to_send > 0) {
      size_t sz;
      if (!BIO_write_ex(rctx->wbio, rctx->pos, rctx->len_to_send, &sz)) {
        if (BIO_test_flags(rctx->wbio, 8))
          return -1;
        rctx->state = (0 | 4096);
        return 0;
      }
      if ((0)) {
        if (rctx->state == (3 | 4096))
          ((void)0);
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            OSSL_trace_string(trc_out, rctx->state != (5 | 4096) || rctx->text, rctx->state != (5 | 4096), rctx->pos, sz);
          }
        } while (0);
        ((void)0);
      }
      if (rctx->state == (3 | 4096))
        rctx->state = (4 | 4096);
      rctx->pos += sz;
      rctx->len_to_send -= (long)sz;
      goto next_io;
    }
  if (rctx->state == (4 | 4096)) {
    (void)(int)BIO_ctrl(rctx->mem, 1, 0, ((void *)0));
    rctx->state = (5 | 4096);
  }
  if (rctx->req != ((void *)0) && !BIO_eof(rctx->req)) {
    if ((0))
      ((void)0);
    n = BIO_read(rctx->req, rctx->buf, rctx->buf_size);
    if (n <= 0) {
      if (BIO_test_flags(rctx->req, 8))
        return -1;
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 702, __func__), ERR_set_error)((61), (128), ((void *)0));
      return 0;
    }
    rctx->pos = rctx->buf;
    rctx->len_to_send = n;
    goto next_io;
  }
  rctx->state = (6 | 4096);
  case (6 | 4096):
    i = (int)BIO_ctrl(rctx->wbio, 11, 0, ((void *)0));
  if (i > 0) {
    rctx->status_code = 0;
    rctx->got_text = 1;
    rctx->found_expected_ct = 0;
    rctx->found_keep_alive = 0;
    rctx->resp_hdr_lines = 0;
    rctx->err_content_len = 0;
    rctx->state = 1;
    goto next_io;
  }
  if (BIO_test_flags(rctx->wbio, 8))
    return -1;
  rctx->state = (0 | 4096);
  return 0;
  case 1:
  case 2:
  case 3:
  case 4:
  case 9:
    next_line:
    n = BIO_ctrl(rctx->mem, 3, 0, (char *)(&p));
  if (n <= 0 || memchr(p, '\x0a', n) == 0) {
    if (n >= rctx->buf_size) {
      rctx->state = (0 | 4096);
      return 0;
    }
    goto next_io;
  }
  n = BIO_gets(rctx->mem, buf, rctx->buf_size);
  if (n <= 0) {
    if (BIO_test_flags(rctx->mem, 8))
      goto next_io;
    rctx->state = (0 | 4096);
    return 0;
  }
  if (rctx->state == 9) {
    rctx->err_content_len += n;
    if (!check_max_len("error response content", rctx->max_resp_len, rctx->err_content_len))
      return 0;
    if ((0))
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          OSSL_trace_string(trc_out, rctx->got_text, 1, (unsigned char *)buf, n);
        }
      } while (0);
    goto next_line;
  }
  rctx->resp_hdr_lines++;
  if (rctx->max_hdr_lines != 0 && rctx->max_hdr_lines < rctx->resp_hdr_lines) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 779, __func__), ERR_set_error)((61), (130), ((void *)0));
    rctx->state = (0 | 4096);
    return 0;
  }
  if (n == rctx->buf_size) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 786, __func__), ERR_set_error)((61), (113), ((void *)0));
    rctx->state = (0 | 4096);
    return 0;
  }
  if ((0)) {
    if (rctx->state == 1)
      ((void)0);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        OSSL_trace_string(trc_out, 1, 1, (unsigned char *)buf, n);
      }
    } while (0);
  }
  if (rctx->state == 1) {
    rctx->status_code = parse_http_line1(buf, &rctx->found_keep_alive);
    switch (rctx->status_code) {
    case 200:
      rctx->state = 2;
    goto next_line;
    case 301:
    case 302:
      if (!rctx->method_POST) {
        rctx->state = 4;
        goto next_line;
      }
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 811, __func__), ERR_set_error)((61), (116), ((void *)0));
    default:
      rctx->state = rctx->status_code < 400 ? 3 : 2;
    goto next_line;
    }
  }
  key = buf;
  value = strchr(key, ':');
  if (value != ((void *)0)) {
    *(value++) = '\x00';
    while ((ossl_ctype_check((*value), 8)))
      value++;
    line_end = strchr(value, '\x0d');
    if (line_end == ((void *)0))
      line_end = strchr(value, '\x0a');
    if (line_end != ((void *)0))
      *line_end = '\x00';
  }
  if (value != ((void *)0) && line_end != ((void *)0)) {
    if (rctx->state == 4 && OPENSSL_strcasecmp(key, "Location") == 0) {
      rctx->redirection_url = value;
      if ((0))
        ((void)0);
      (void)(int)BIO_ctrl(rctx->rbio, 1, 0, ((void *)0));
      return 0;
    }
    if (OPENSSL_strcasecmp(key, "Content-Type") == 0) {
      rctx->got_text = (OPENSSL_strncasecmp(value, "text/", (sizeof(("text/"))) - 1) == 0);
      if (rctx->got_text && rctx->state == 2 && rctx->expect_asn1 && (rctx->status_code >= 400 || rctx->status_code == 200)) {
        (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 851, __func__), ERR_set_error)(61, 131, "expected ASN.1 content but got http code %d with Content-Type: %s", rctx->status_code, value);
        rctx->state = 3;
        goto next_line;
      }
      if (rctx->state == 2 && rctx->expected_ct != ((void *)0)) {
        const char * semicolon;
        if (OPENSSL_strcasecmp(rctx->expected_ct, value) != 0 && (strchr(rctx->expected_ct, ';') != ((void *)0) || (semicolon = strchr(value, ';')) == ((void *)0) || (size_t)(semicolon - value) != strlen(rctx->expected_ct) || OPENSSL_strncasecmp(rctx->expected_ct, value, semicolon - value) != 0)) {
          (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 869, __func__), ERR_set_error)(61, 118, "expected=%s, actual=%s", rctx->expected_ct, value);
          return 0;
        }
        rctx->found_expected_ct = 1;
      }
    }
    if (OPENSSL_strcasecmp(key, "Connection") == 0) {
      if (OPENSSL_strcasecmp(value, "keep-alive") == 0)
        rctx->found_keep_alive = 1;
      else
        if (OPENSSL_strcasecmp(value, "close") == 0)
          rctx->found_keep_alive = 0;
    } else
      if (OPENSSL_strcasecmp(key, "Content-Length") == 0) {
        size_t content_len = (size_t)strtoul(value, &line_end, 10);
        if (line_end == value || *line_end != '\x00') {
          (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 889, __func__), ERR_set_error)(61, 119, "input=%s", value);
          return 0;
        }
        if (!check_set_resp_len("response content-length", rctx, content_len))
          return 0;
      }
  }
  for (p = rctx->buf; *p != '\x00'; p++) {
    if (*p != '\x0d' && *p != '\x0a')
      break;
  }
  if (*p != '\x00')
    goto next_line;
  if ((0))
    ((void)0);
  if (rctx->keep_alive != 0 && !rctx->found_keep_alive) {
    if (rctx->keep_alive == 2) {
      rctx->keep_alive = 0;
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 915, __func__), ERR_set_error)((61), (127), ((void *)0));
      return 0;
    }
    rctx->keep_alive = 0;
  }
  if (rctx->state == 3) {
    rctx->state = 9;
    if ((0)) {
      ((void)0);
      goto next_line;
    }
    (void)(int)BIO_ctrl(rctx->rbio, 1, 0, ((void *)0));
    return 0;
  }
  if (rctx->expected_ct != ((void *)0) && !rctx->found_expected_ct) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 934, __func__), ERR_set_error)(61, 121, "expected=%s", rctx->expected_ct);
    return 0;
  }
  if (rctx->state == 4) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 940, __func__), ERR_set_error)((61), (111), ((void *)0));
    return 0;
  }
  if (!rctx->expect_asn1) {
    if ((0))
      ((void)0);
    rctx->state = 8;
    return 1;
  }
  if ((0))
    ((void)0);
  rctx->state = 5;
  case 5:
    n = BIO_ctrl(rctx->mem, 3, 0, (char *)(&p));
  if (n < 2)
    goto next_io;
  if (*p++ != (16 | 32)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 969, __func__), ERR_set_error)((61), (110), ((void *)0));
    return 0;
  }
  if ((*p & 128) != 0) {
    if (n < 6)
      goto next_io;
    n = *p & 127;
    if (n == 0 || (n > 4)) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 984, __func__), ERR_set_error)((61), (109), ((void *)0));
      return 0;
    }
    p++;
    resp_len = 0;
    for (i = 0; i < n; i++) {
      resp_len <<= 8;
      resp_len |= *p++;
    }
    resp_len += n + 2;
  } else {
    resp_len = *p + 2;
  }
  if (!check_set_resp_len("ASN.1 DER content", rctx, resp_len))
    return 0;
  if ((0))
    ((void)0);
  rctx->state = 6;
  case 6:
    n = BIO_ctrl(rctx->mem, 3, 0, (char *)(((void *)0)));
  if (n < 0 || (size_t)n < rctx->resp_len)
    goto next_io;
  if ((0))
    ((void)0);
  rctx->state = 7;
  return 1;
  }
}

c_fn int OSSL_HTTP_REQ_CTX_nbio_d2i(OSSL_HTTP_REQ_CTX * rctx, ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  const unsigned char * p;
  int rv;
  *pval = ((void *)0);
  if ((rv = OSSL_HTTP_REQ_CTX_nbio(rctx)) != 1)
    return rv;
  *pval = ASN1_item_d2i(((void *)0), &p, BIO_ctrl(rctx->mem, 3, 0, (char *)(&p)), it);
  return *pval != ((void *)0);
}

c_fn static const char * explict_or_default_port(const char * hostserv, const char * port, int use_ssl) {
  if (port == ((void *)0)) {
    char * service = ((void *)0);
    if (!BIO_parse_hostserv(hostserv, ((void *)0), &service, BIO_PARSE_PRIO_HOST))
      return ((void *)0);
    if (service == ((void *)0))
      port = use_ssl ? "443" : "80";
    CRYPTO_free(service, "crypto/http/http_client.c", 1041);
  }
  return port;
}

c_fn static BIO * http_new_bio(const char * server, const char * server_port, int use_ssl, const char * proxy, const char * proxy_port) {
  const char * host = server;
  const char * port = server_port;
  BIO * cbio;
  if (!__builtin_expect(!!((server != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (proxy != ((void *)0)) {
    host = proxy;
    port = proxy_port;
  }
  port = explict_or_default_port(host, port, use_ssl);
  cbio = BIO_new_connect(host);
  if (cbio == ((void *)0))
    goto end;
  if (port != ((void *)0))
    (void)BIO_ctrl(cbio, 100, 1, (char *)(port));
  end:
  return cbio;
}

c_fn BIO * OSSL_HTTP_REQ_CTX_exchange(OSSL_HTTP_REQ_CTX * rctx) {
  int rv;
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1084, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  for (; ; ) {
    rv = OSSL_HTTP_REQ_CTX_nbio(rctx);
    if (rv != -1)
      break;
    if (BIO_wait(rctx->rbio, rctx->max_time, 100) <= 0)
      return ((void *)0);
  }
  if (rv == 0) {
    if (rctx->redirection_url == ((void *)0)) {
      if (rctx->len_to_send > 0)
        (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1101, __func__), ERR_set_error)((61), (102), ((void *)0));
      else
        (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1103, __func__), ERR_set_error)((61), (103), ((void *)0));
    }
    return ((void *)0);
  }
  return rctx->state == 8 ? rctx->rbio : rctx->mem;
}

c_fn int OSSL_HTTP_is_alive(const OSSL_HTTP_REQ_CTX * rctx) {
  return rctx != ((void *)0) && rctx->keep_alive != 0;
}

c_fn OSSL_HTTP_REQ_CTX * OSSL_HTTP_open(const char * server, const char * port, const char * proxy, const char * no_proxy, int use_ssl, BIO * bio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int buf_size, int overall_timeout) {
  BIO * cbio;
  OSSL_HTTP_REQ_CTX * rctx = ((void *)0);
  if (use_ssl && bio_update_fn == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1128, __func__), ERR_set_error)((61), (107), ((void *)0));
    return ((void *)0);
  }
  if (rbio != ((void *)0) && (bio == ((void *)0) || bio_update_fn != ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1132, __func__), ERR_set_error)((61), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (bio != ((void *)0)) {
    cbio = bio;
    if (proxy != ((void *)0) || no_proxy != ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1139, __func__), ERR_set_error)((61), ((262 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    char * proxy_host = ((void *)0);
    char * proxy_port = ((void *)0);
    if (server == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1147, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return ((void *)0);
    }
    if (port != ((void *)0) && *port == '\x00')
      port = ((void *)0);
    proxy = OSSL_HTTP_adapt_proxy(proxy, no_proxy, server, use_ssl);
    if (proxy != ((void *)0) && !OSSL_HTTP_parse_url(proxy, ((void *)0), ((void *)0), &proxy_host, &proxy_port, ((void *)0), ((void *)0), ((void *)0), ((void *)0)))
      return ((void *)0);
    cbio = http_new_bio(server, port, use_ssl, proxy_host, proxy_port);
    CRYPTO_free(proxy_host, "crypto/http/http_client.c", 1159);
    CRYPTO_free(proxy_port, "crypto/http/http_client.c", 1160);
    if (cbio == ((void *)0))
      return ((void *)0);
  }
  (void)ERR_set_mark();
  if (rbio == ((void *)0) && BIO_do_connect_retry(cbio, overall_timeout, -1) <= 0) {
    if (bio == ((void *)0))
      BIO_free_all(cbio);
    goto end;
  }
  if (bio_update_fn != ((void *)0)) {
    BIO * orig_bio = cbio;
    cbio = (*bio_update_fn)(cbio, arg, 1, use_ssl != 0);
    if (cbio == ((void *)0)) {
      if (bio == ((void *)0))
        BIO_free_all(orig_bio);
      goto end;
    }
  }
  rctx = http_req_ctx_new(bio == ((void *)0), cbio, rbio != ((void *)0) ? rbio : cbio, bio_update_fn, arg, use_ssl, proxy, server, port, buf_size, overall_timeout);
  end:
  if (rctx != ((void *)0))
    (void)ERR_pop_to_mark();
  else
    (void)ERR_clear_last_mark();
  return rctx;
}

c_fn int OSSL_HTTP_set1_request(OSSL_HTTP_REQ_CTX * rctx, const char * path, const struct stack_st_CONF_VALUE * headers, const char * content_type, BIO * req, const char * expected_content_type, int expect_asn1, size_t max_resp_len, int timeout, int keep_alive) {
  int use_http_proxy;
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1213, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  use_http_proxy = rctx->proxy != ((void *)0) && !rctx->use_ssl;
  if (use_http_proxy && rctx->server == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1218, __func__), ERR_set_error)((61), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  rctx->max_resp_len = max_resp_len;
  return OSSL_HTTP_REQ_CTX_set_request_line(rctx, req != ((void *)0), use_http_proxy ? rctx->server : ((void *)0), rctx->port, path) && add1_headers(rctx, headers, rctx->server) && OSSL_HTTP_REQ_CTX_set_expected(rctx, expected_content_type, expect_asn1, timeout, keep_alive) && set1_content(rctx, content_type, req);
}

c_fn BIO * OSSL_HTTP_exchange(OSSL_HTTP_REQ_CTX * rctx, char * * redirection_url) {
  BIO * resp;
  if (rctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1243, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (redirection_url != ((void *)0))
    *redirection_url = ((void *)0);
  resp = OSSL_HTTP_REQ_CTX_exchange(rctx);
  if (resp == ((void *)0)) {
    if (rctx->redirection_url != ((void *)0)) {
      if (redirection_url == ((void *)0))
        (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1254, __func__), ERR_set_error)((61), (116), ((void *)0));
      else
        *redirection_url = CRYPTO_strdup(rctx->redirection_url, "crypto/http/http_client.c", 1257);
    } else {
      char buf[200];
      unsigned long err = ERR_peek_error();
      int lib = ERR_GET_LIB(err);
      int reason = ERR_GET_REASON(err);
      if (lib == 20 || lib == 61 || (lib == 32 && reason == 147) || (lib == 32 && reason == 103) || (lib == 58 && reason == 147)) {
        if (rctx->server != ((void *)0) && *rctx->server != '\x00') {
          snprintf(buf, (sizeof((buf))), "server=http%s://%s%s%s", rctx->use_ssl ? "s" : "", rctx->server, rctx->port != ((void *)0) ? ":" : "", rctx->port != ((void *)0) ? rctx->port : "");
          ERR_add_error_data(1, buf);
        }
        if (rctx->proxy != ((void *)0))
          ERR_add_error_data(2, " proxy=", rctx->proxy);
        if (err == 0) {
          snprintf(buf, (sizeof((buf))), " peer has disconnected%s", rctx->use_ssl ? " violating the protocol" : ", likely because it requires the use of TLS");
          ERR_add_error_data(1, buf);
        }
      }
    }
  }
  if (resp != ((void *)0) && !BIO_up_ref(resp))
    resp = ((void *)0);
  return resp;
}

c_fn static int redirection_ok(int n_redir, int use_ssl, const char * new_url) {
  if (n_redir >= 50) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1298, __func__), ERR_set_error)((61), (115), ((void *)0));
    return 0;
  }
  if (*new_url == '/')
    return 1;
  if (use_ssl && !(strncmp(new_url, "https:", (sizeof(("https:"))) - 1) == 0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1304, __func__), ERR_set_error)((61), (112), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn BIO * OSSL_HTTP_get(const char * url, const char * proxy, const char * no_proxy, BIO * bio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int buf_size, const struct stack_st_CONF_VALUE * headers, const char * expected_ct, int expect_asn1, size_t max_resp_len, int timeout) {
  char * current_url;
  int n_redirs = 0;
  char * host;
  char * port;
  char * path;
  int use_ssl;
  BIO * resp = ((void *)0);
  time_t max_time = timeout > 0 ? time(((void *)0)) + timeout : 0;
  if (url == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1328, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((current_url = CRYPTO_strdup(url, "crypto/http/http_client.c", 1331)) == ((void *)0))
    return ((void *)0);
  for (; ; ) {
    OSSL_HTTP_REQ_CTX * rctx;
    char * redirection_url;
    if (!OSSL_HTTP_parse_url(current_url, &use_ssl, ((void *)0), &host, &port, ((void *)0), &path, ((void *)0), ((void *)0)))
      break;
    rctx = OSSL_HTTP_open(host, port, proxy, no_proxy, use_ssl, bio, rbio, bio_update_fn, arg, buf_size, timeout);
    new_rpath:
    redirection_url = ((void *)0);
    if (rctx != ((void *)0)) {
      if (!OSSL_HTTP_set1_request(rctx, path, headers, ((void *)0), ((void *)0), expected_ct, expect_asn1, max_resp_len, -1, 0)) {
        (void)OSSL_HTTP_close(rctx, 0);
        rctx = ((void *)0);
      } else {
        resp = OSSL_HTTP_exchange(rctx, &redirection_url);
      }
    }
    CRYPTO_free(path, "crypto/http/http_client.c", 1360);
    if (resp == ((void *)0) && redirection_url != ((void *)0)) {
      if (redirection_ok(++n_redirs, use_ssl, redirection_url) && may_still_retry(max_time, &timeout)) {
        (void)(int)BIO_ctrl(bio, 1, 0, ((void *)0));
        CRYPTO_free(current_url, "crypto/http/http_client.c", 1365);
        current_url = redirection_url;
        if (*redirection_url == '/') {
          path = CRYPTO_strdup(redirection_url, "crypto/http/http_client.c", 1368);
          if (path == ((void *)0)) {
            CRYPTO_free(host, "crypto/http/http_client.c", 1370);
            CRYPTO_free(port, "crypto/http/http_client.c", 1371);
            (void)OSSL_HTTP_close(rctx, 1);
            BIO_free(resp);
            CRYPTO_free(current_url, "crypto/http/http_client.c", 1374);
            return ((void *)0);
          }
          goto new_rpath;
        }
        CRYPTO_free(host, "crypto/http/http_client.c", 1379);
        CRYPTO_free(port, "crypto/http/http_client.c", 1380);
        (void)OSSL_HTTP_close(rctx, 1);
        continue;
      }
      CRYPTO_free(redirection_url, "crypto/http/http_client.c", 1385);
    }
    CRYPTO_free(host, "crypto/http/http_client.c", 1387);
    CRYPTO_free(port, "crypto/http/http_client.c", 1388);
    if (!OSSL_HTTP_close(rctx, resp != ((void *)0))) {
      BIO_free(resp);
      resp = ((void *)0);
    }
    break;
  }
  CRYPTO_free(current_url, "crypto/http/http_client.c", 1395);
  return resp;
}

c_fn BIO * OSSL_HTTP_transfer(OSSL_HTTP_REQ_CTX * * prctx, const char * server, const char * port, const char * path, int use_ssl, const char * proxy, const char * no_proxy, BIO * bio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int buf_size, const struct stack_st_CONF_VALUE * headers, const char * content_type, BIO * req, const char * expected_ct, int expect_asn1, size_t max_resp_len, int timeout, int keep_alive) {
  OSSL_HTTP_REQ_CTX * rctx = prctx == ((void *)0) ? ((void *)0) : *prctx;
  BIO * resp = ((void *)0);
  if (rctx == ((void *)0)) {
    rctx = OSSL_HTTP_open(server, port, proxy, no_proxy, use_ssl, bio, rbio, bio_update_fn, arg, buf_size, timeout);
    timeout = -1;
  }
  if (rctx != ((void *)0)) {
    if (OSSL_HTTP_set1_request(rctx, path, headers, content_type, req, expected_ct, expect_asn1, max_resp_len, timeout, keep_alive))
      resp = OSSL_HTTP_exchange(rctx, ((void *)0));
    if (resp == ((void *)0) || !OSSL_HTTP_is_alive(rctx)) {
      if (!OSSL_HTTP_close(rctx, resp != ((void *)0))) {
        BIO_free(resp);
        resp = ((void *)0);
      }
      rctx = ((void *)0);
    }
  }
  if (prctx != ((void *)0))
    *prctx = rctx;
  return resp;
}

c_fn int OSSL_HTTP_close(OSSL_HTTP_REQ_CTX * rctx, int ok) {
  BIO * wbio;
  int ret = 1;
  if (rctx != ((void *)0) && rctx->upd_fn != ((void *)0)) {
    wbio = (*rctx->upd_fn)(rctx->wbio, rctx->upd_arg, 0, ok);
    ret = wbio != ((void *)0);
    if (ret)
      rctx->wbio = wbio;
  }
  OSSL_HTTP_REQ_CTX_free(rctx);
  return ret;
}

c_fn static char * base64encode(const void * buf, size_t len) {
  int i;
  size_t outl;
  char * out;
  if (len > 2147483647)
    return 0;
  outl = (len / 3);
  if (len % 3 > 0)
    outl++;
  outl <<= 2;
  out = CRYPTO_malloc(outl + 1, "crypto/http/http_client.c", 1469);
  if (out == ((void *)0))
    return 0;
  i = EVP_EncodeBlock((unsigned char *)out, buf, (int)len);
  if (!__builtin_expect(!!((0 <= i && (size_t)i <= outl) != 0), 1)) {
    CRYPTO_free(out, "crypto/http/http_client.c", 1475);
    return ((void *)0);
  }
  return out;
}

c_fn int OSSL_HTTP_proxy_connect(BIO * bio, const char * server, const char * port, const char * proxyuser, const char * proxypass, int timeout, BIO * bio_err, const char * prog) {
  char * mbuf = ((void *)0);
  char * mbufp;
  int read_len = 0;
  int ret = 0;
  BIO * fbio = ((void *)0);
  int rv;
  time_t max_time = timeout > 0 ? time(((void *)0)) + timeout : 0;
  if (bio == ((void *)0) || server == ((void *)0) || (bio_err != ((void *)0) && prog == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1502, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  if (port == ((void *)0) || *port == '\x00')
    port = "443";
  if (!no_crlf("server", server) || !no_crlf("port", port))
    goto end;
  if ((mbuf = CRYPTO_malloc((8 * 1024), "crypto/http/http_client.c", 1510)) == ((void *)0) || (fbio = BIO_new(BIO_f_buffer())) == ((void *)0)) {
    BIO_printf(bio_err, "%s: out of memory", prog);
    goto end;
  }
  BIO_push(fbio, bio);
  if (server[0] != '[' && strchr(server, ':') != ((void *)0))
    BIO_printf(fbio, "CONNECT [%s]:%s HTTP/1.0\x0d\x0a", server, port);
  else
    BIO_printf(fbio, "CONNECT %s:%s HTTP/1.0\x0d\x0a", server, port);
  BIO_printf(fbio, "Proxy-Connection: Keep-Alive\x0d\x0a");
  if (proxyuser != ((void *)0)) {
    char * proxyauth = ((void *)0);
    char * proxyauthenc = ((void *)0);
    int len;
    len = ossl_asprintf(&proxyauth, "%s:%s", proxyuser, proxypass != ((void *)0) ? proxypass : "");
    if (len < 0)
      goto end;
    proxyauthenc = base64encode(proxyauth, (size_t)len);
    if (proxyauthenc != ((void *)0)) {
      BIO_printf(fbio, "Proxy-Authorization: Basic %s\x0d\x0a", proxyauthenc);
      CRYPTO_clear_free(proxyauthenc, strlen(proxyauthenc), "crypto/http/http_client.c", 1541);
    }
    CRYPTO_clear_free(proxyauth, (size_t)len, "crypto/http/http_client.c", 1543);
    if (proxyauthenc == ((void *)0))
      goto end;
  }
  BIO_printf(fbio, "\x0d\x0a");
  for (; ; ) {
    if ((int)BIO_ctrl(fbio, 11, 0, ((void *)0)) != 0)
      break;
    if (!BIO_test_flags(fbio, 8))
      break;
  }
  for (; ; ) {
    rv = BIO_wait(fbio, max_time, 100);
    if (rv <= 0) {
      BIO_printf(bio_err, "%s: HTTP CONNECT %s\x0a", prog, rv == 0 ? "timed out" : "failed waiting for data");
      goto end;
    }
    read_len = BIO_gets(fbio, mbuf, (8 * 1024));
    if (read_len < (int)((sizeof(("HTTP/1.x 200\x0a"))) - 1))
      continue;
    mbufp = mbuf;
    if (!((strncmp(mbufp, "HTTP/", (sizeof(("HTTP/"))) - 1) == 0) ? ((mbufp) += (sizeof(("HTTP/"))) - 1, 1) : 0)) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1581, __func__), ERR_set_error)((61), (126), ((void *)0));
      BIO_printf(bio_err, "%s: HTTP CONNECT failed, non-HTTP response\x0a", prog);
      goto end;
    }
    if (!(strncmp(mbufp, "1.", (sizeof(("1."))) - 1) == 0)) {
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1588, __func__), ERR_set_error)((61), (106), ((void *)0));
      BIO_printf(bio_err, "%s: HTTP CONNECT failed, bad HTTP version %.*s\x0a", prog, (int)(sizeof(("1."))), mbufp);
      goto end;
    }
    mbufp += (sizeof(("1.")));
    if (!(strncmp(mbufp, " 2", (sizeof((" 2"))) - 1) == 0)) {
      if ((ossl_ctype_check((*mbufp), 8)))
        mbufp++;
      while (read_len > 0 && (ossl_ctype_check((mbuf[read_len - 1]), 8)))
        read_len.-;
      mbuf[read_len] = '\x00';
      (ERR_new(), ERR_set_debug("crypto/http/http_client.c", 1604, __func__), ERR_set_error)(61, 100, "reason=%s", mbufp);
      BIO_printf(bio_err, "%s: HTTP CONNECT failed, reason=%s\x0a", prog, mbufp);
      goto end;
    }
    ret = 1;
    break;
  }
  do {
    read_len = BIO_gets(fbio, mbuf, (8 * 1024));
  } while (read_len > 2);
  end:
  if (fbio != ((void *)0)) {
    (void)(int)BIO_ctrl(fbio, 11, 0, ((void *)0));
    BIO_pop(fbio);
    BIO_free(fbio);
  }
  CRYPTO_free(mbuf, "crypto/http/http_client.c", 1629);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoHttp.HttpClient
