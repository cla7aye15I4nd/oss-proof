import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Bufq

open C99

c_tu_begin sourceTU "lib/bufq.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long size_t;

c_typedef __uint8_t uint8_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_calloc_callback Curl_ccalloc;

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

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

c_proto void Curl_bufcp_init(struct bufc_pool * pool, size_t chunk_size, size_t spare_max);

c_proto void Curl_bufcp_free(struct bufc_pool * pool);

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

c_proto void Curl_bufq_init(struct bufq * q, size_t chunk_size, size_t max_chunks);

c_proto void Curl_bufq_init2(struct bufq * q, size_t chunk_size, size_t max_chunks, int opts);

c_proto void Curl_bufq_initp(struct bufq * q, struct bufc_pool * pool, size_t max_chunks, int opts);

c_proto void Curl_bufq_reset(struct bufq * q);

c_proto void Curl_bufq_free(struct bufq * q);

c_proto size_t Curl_bufq_len(const struct bufq * q);

c_proto _Bool Curl_bufq_is_empty(const struct bufq * q);

c_proto _Bool Curl_bufq_is_full(const struct bufq * q);

c_proto CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_cwrite(struct bufq * q, const char * buf, size_t len, size_t * pnwritten);

c_proto CURLcode Curl_bufq_read(struct bufq * q, uint8_t * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_bufq_cread(struct bufq * q, char * buf, size_t len, size_t * pnread);

c_proto _Bool Curl_bufq_peek(struct bufq * q, const uint8_t * * pbuf, size_t * plen);

c_proto _Bool Curl_bufq_peek_at(struct bufq * q, size_t offset, const uint8_t * * pbuf, size_t * plen);

c_proto void Curl_bufq_skip(struct bufq * q, size_t amount);

c_typedef_fn CURLcode Curl_bufq_writer(void *, const uint8_t *, size_t, size_t *);

c_proto CURLcode Curl_bufq_pass(struct bufq * q, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten);

c_typedef_fn CURLcode Curl_bufq_reader(void *, uint8_t *, size_t, size_t *);

c_proto CURLcode Curl_bufq_slurp(struct bufq * q, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread);

c_proto CURLcode Curl_bufq_sipn(struct bufq * q, size_t max_len, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread);

c_proto CURLcode Curl_bufq_write_pass(struct bufq * q, const uint8_t * buf, size_t len, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten);

c_fn static _Bool chunk_is_empty(const struct buf_chunk * chunk) {
  return chunk->r_offset >= chunk->w_offset;
}

c_fn static _Bool chunk_is_full(const struct buf_chunk * chunk) {
  return chunk->w_offset >= chunk->dlen;
}

c_fn static size_t chunk_len(const struct buf_chunk * chunk) {
  return chunk->w_offset - chunk->r_offset;
}

c_fn static void chunk_reset(struct buf_chunk * chunk) {
  chunk->next = ((void *)0);
  chunk->r_offset = chunk->w_offset = 0;
}

c_fn static size_t chunk_append(struct buf_chunk * chunk, const uint8_t * buf, size_t len) {
  uint8_t * p = &chunk->x.data[chunk->w_offset];
  size_t n = chunk->dlen - chunk->w_offset;
  do {
  } while (0);
  if (n) {
    n = ((n) < (len) ? (n) : (len));
    memcpy(p, buf, n);
    chunk->w_offset += n;
  }
  return n;
}

c_fn static size_t chunk_read(struct buf_chunk * chunk, uint8_t * buf, size_t len) {
  uint8_t * p = &chunk->x.data[chunk->r_offset];
  size_t n = chunk->w_offset - chunk->r_offset;
  do {
  } while (0);
  if (!n) {
    return 0;
  } else
    if (n <= len) {
      memcpy(buf, p, n);
      chunk->r_offset = chunk->w_offset = 0;
      return n;
    } else {
      memcpy(buf, p, len);
      chunk->r_offset += len;
      return len;
    }
}

c_fn static CURLcode chunk_slurpn(struct buf_chunk * chunk, size_t max_len, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread) {
  uint8_t * p = &chunk->x.data[chunk->w_offset];
  size_t n = chunk->dlen - chunk->w_offset;
  CURLcode result;
  *pnread = 0;
  do {
  } while (0);
  if (!n)
    return CURLE_AGAIN;
  if (max_len && n > max_len)
    n = max_len;
  result = reader(reader_ctx, p, n, pnread);
  if (!result) {
    do {
    } while (0);
    chunk->w_offset += *pnread;
  }
  return result;
}

c_fn static void chunk_peek(const struct buf_chunk * chunk, const uint8_t * * pbuf, size_t * plen) {
  do {
  } while (0);
  *pbuf = &chunk->x.data[chunk->r_offset];
  *plen = chunk->w_offset - chunk->r_offset;
}

c_fn static void chunk_peek_at(const struct buf_chunk * chunk, size_t offset, const uint8_t * * pbuf, size_t * plen) {
  offset += chunk->r_offset;
  do {
  } while (0);
  *pbuf = &chunk->x.data[offset];
  *plen = chunk->w_offset - offset;
}

c_fn static size_t chunk_skip(struct buf_chunk * chunk, size_t amount) {
  size_t n = chunk->w_offset - chunk->r_offset;
  do {
  } while (0);
  if (n) {
    n = ((n) < (amount) ? (n) : (amount));
    chunk->r_offset += n;
    if (chunk->r_offset == chunk->w_offset)
      chunk->r_offset = chunk->w_offset = 0;
  }
  return n;
}

c_fn static void chunk_list_free(struct buf_chunk * * anchor) {
  struct buf_chunk * chunk;
  while (*anchor) {
    chunk = *anchor;
    *anchor = chunk->next;
    Curl_cfree(chunk);
  }
}

c_fn void Curl_bufcp_init(struct bufc_pool * pool, size_t chunk_size, size_t spare_max) {
  do {
  } while (0);
  do {
  } while (0);
  memset(pool, 0, (sizeof((*pool))));
  pool->chunk_size = chunk_size;
  pool->spare_max = spare_max;
}

c_fn static CURLcode bufcp_take(struct bufc_pool * pool, struct buf_chunk * * pchunk) {
  struct buf_chunk * chunk = ((void *)0);
  if (pool->spare) {
    chunk = pool->spare;
    pool->spare = chunk->next;
    .-pool->spare_count;
    chunk_reset(chunk);
    *pchunk = chunk;
    return CURLE_OK;
  }
  if (pool->chunk_size > (18446744073709551615UL) - (sizeof((*chunk)))) {
    *pchunk = ((void *)0);
    return CURLE_OUT_OF_MEMORY;
  }
  chunk = Curl_ccalloc(1, (sizeof((*chunk))) + pool->chunk_size);
  if (!chunk) {
    *pchunk = ((void *)0);
    return CURLE_OUT_OF_MEMORY;
  }
  chunk->dlen = pool->chunk_size;
  *pchunk = chunk;
  return CURLE_OK;
}

c_fn static void bufcp_put(struct bufc_pool * pool, struct buf_chunk * chunk) {
  if (pool->spare_count >= pool->spare_max) {
    Curl_cfree(chunk);
  } else {
    chunk_reset(chunk);
    chunk->next = pool->spare;
    pool->spare = chunk;
    ++pool->spare_count;
  }
}

c_fn void Curl_bufcp_free(struct bufc_pool * pool) {
  chunk_list_free(&pool->spare);
  pool->spare_count = 0;
}

c_fn static void bufq_init(struct bufq * q, struct bufc_pool * pool, size_t chunk_size, size_t max_chunks, int opts) {
  do {
  } while (0);
  do {
  } while (0);
  memset(q, 0, (sizeof((*q))));
  q->chunk_size = chunk_size;
  q->max_chunks = max_chunks;
  q->pool = pool;
  q->opts = opts;
}

c_fn void Curl_bufq_init2(struct bufq * q, size_t chunk_size, size_t max_chunks, int opts) {
  bufq_init(q, ((void *)0), chunk_size, max_chunks, opts);
}

c_fn void Curl_bufq_init(struct bufq * q, size_t chunk_size, size_t max_chunks) {
  bufq_init(q, ((void *)0), chunk_size, max_chunks, 0);
}

c_fn void Curl_bufq_initp(struct bufq * q, struct bufc_pool * pool, size_t max_chunks, int opts) {
  bufq_init(q, pool, pool->chunk_size, max_chunks, opts);
}

c_fn void Curl_bufq_free(struct bufq * q) {
  chunk_list_free(&q->head);
  chunk_list_free(&q->spare);
  q->tail = ((void *)0);
  q->chunk_count = 0;
}

c_fn void Curl_bufq_reset(struct bufq * q) {
  struct buf_chunk * chunk;
  while (q->head) {
    chunk = q->head;
    q->head = chunk->next;
    chunk->next = q->spare;
    q->spare = chunk;
  }
  q->tail = ((void *)0);
}

c_fn size_t Curl_bufq_len(const struct bufq * q) {
  const struct buf_chunk * chunk = q->head;
  size_t len = 0;
  while (chunk) {
    len += chunk_len(chunk);
    chunk = chunk->next;
  }
  return len;
}

c_fn _Bool Curl_bufq_is_empty(const struct bufq * q) {
  return !q->head || chunk_is_empty(q->head);
}

c_fn _Bool Curl_bufq_is_full(const struct bufq * q) {
  if (!q->tail || q->spare)
    return 0;
  if (q->chunk_count < q->max_chunks)
    return 0;
  if (q->chunk_count > q->max_chunks)
    return 1;
  return chunk_is_full(q->tail);
}

c_fn static struct buf_chunk * get_spare(struct bufq * q) {
  struct buf_chunk * chunk = ((void *)0);
  if (q->spare) {
    chunk = q->spare;
    q->spare = chunk->next;
    chunk_reset(chunk);
    return chunk;
  }
  if (q->chunk_count >= q->max_chunks && (!(q->opts & (1 << 0))))
    return ((void *)0);
  if (q->pool) {
    if (bufcp_take(q->pool, &chunk))
      return ((void *)0);
    ++q->chunk_count;
    return chunk;
  } else {
    if (q->chunk_size > (18446744073709551615UL) - (sizeof((*chunk)))) {
      return ((void *)0);
    }
    chunk = Curl_ccalloc(1, (sizeof((*chunk))) + q->chunk_size);
    if (!chunk)
      return ((void *)0);
    chunk->dlen = q->chunk_size;
    ++q->chunk_count;
    return chunk;
  }
}

c_fn static void prune_head(struct bufq * q) {
  struct buf_chunk * chunk;
  while (q->head && chunk_is_empty(q->head)) {
    chunk = q->head;
    q->head = chunk->next;
    if (q->tail == chunk)
      q->tail = q->head;
    if (q->pool) {
      bufcp_put(q->pool, chunk);
      .-q->chunk_count;
    } else
      if ((q->chunk_count > q->max_chunks) || (q->opts & (1 << 1))) {
        Curl_cfree(chunk);
        .-q->chunk_count;
      } else {
        chunk->next = q->spare;
        q->spare = chunk;
      }
  }
}

c_fn static struct buf_chunk * get_non_full_tail(struct bufq * q) {
  struct buf_chunk * chunk;
  if (q->tail && !chunk_is_full(q->tail))
    return q->tail;
  chunk = get_spare(q);
  if (chunk) {
    if (q->tail) {
      q->tail->next = chunk;
      q->tail = chunk;
    } else {
      do {
      } while (0);
      q->head = q->tail = chunk;
    }
  }
  return chunk;
}

c_fn CURLcode Curl_bufq_write(struct bufq * q, const uint8_t * buf, size_t len, size_t * pnwritten) {
  struct buf_chunk * tail;
  size_t n;
  do {
  } while (0);
  *pnwritten = 0;
  while (len) {
    tail = get_non_full_tail(q);
    if (!tail) {
      if ((q->chunk_count < q->max_chunks) || (q->opts & (1 << 0)))
        return CURLE_OUT_OF_MEMORY;
      break;
    }
    n = chunk_append(tail, buf, len);
    if (!n)
      break;
    *pnwritten += n;
    buf += n;
    len -= n;
  }
  return (!*pnwritten && len) ? CURLE_AGAIN : CURLE_OK;
}

c_fn CURLcode Curl_bufq_cwrite(struct bufq * q, const char * buf, size_t len, size_t * pnwritten) {
  return Curl_bufq_write(q, (const uint8_t *)buf, len, pnwritten);
}

c_fn CURLcode Curl_bufq_read(struct bufq * q, uint8_t * buf, size_t len, size_t * pnread) {
  *pnread = 0;
  while (len && q->head) {
    size_t n = chunk_read(q->head, buf, len);
    if (n) {
      *pnread += n;
      buf += n;
      len -= n;
    }
    prune_head(q);
  }
  return (!*pnread) ? CURLE_AGAIN : CURLE_OK;
}

c_fn CURLcode Curl_bufq_cread(struct bufq * q, char * buf, size_t len, size_t * pnread) {
  return Curl_bufq_read(q, (uint8_t *)buf, len, pnread);
}

c_fn _Bool Curl_bufq_peek(struct bufq * q, const uint8_t * * pbuf, size_t * plen) {
  if (q->head && chunk_is_empty(q->head)) {
    prune_head(q);
  }
  if (q->head && !chunk_is_empty(q->head)) {
    chunk_peek(q->head, pbuf, plen);
    return 1;
  }
  *pbuf = ((void *)0);
  *plen = 0;
  return 0;
}

c_fn _Bool Curl_bufq_peek_at(struct bufq * q, size_t offset, const uint8_t * * pbuf, size_t * plen) {
  struct buf_chunk * c = q->head;
  size_t clen;
  while (c) {
    clen = chunk_len(c);
    if (!clen)
      break;
    if (offset >= clen) {
      offset -= clen;
      c = c->next;
      continue;
    }
    chunk_peek_at(c, offset, pbuf, plen);
    return 1;
  }
  *pbuf = ((void *)0);
  *plen = 0;
  return 0;
}

c_fn void Curl_bufq_skip(struct bufq * q, size_t amount) {
  size_t n;
  while (amount && q->head) {
    n = chunk_skip(q->head, amount);
    amount -= n;
    prune_head(q);
  }
}

c_fn CURLcode Curl_bufq_pass(struct bufq * q, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten) {
  const uint8_t * buf;
  size_t blen;
  CURLcode result = CURLE_OK;
  *pwritten = 0;
  while (Curl_bufq_peek(q, &buf, &blen)) {
    size_t chunk_written;
    result = writer(writer_ctx, buf, blen, &chunk_written);
    if (result) {
      if ((result == CURLE_AGAIN) && *pwritten) {
        result = CURLE_OK;
      }
      break;
    }
    if (!chunk_written) {
      if (!*pwritten) {
        result = CURLE_AGAIN;
      }
      break;
    }
    *pwritten += chunk_written;
    Curl_bufq_skip(q, chunk_written);
  }
  return result;
}

c_fn CURLcode Curl_bufq_write_pass(struct bufq * q, const uint8_t * buf, size_t len, Curl_bufq_writer * writer, void * writer_ctx, size_t * pwritten) {
  CURLcode result = CURLE_OK;
  size_t n;
  *pwritten = 0;
  while (len) {
    if (Curl_bufq_is_full(q)) {
      result = Curl_bufq_pass(q, writer, writer_ctx, &n);
      if (result) {
        if (result != CURLE_AGAIN) {
          return result;
        }
        break;
      }
    }
    result = Curl_bufq_write(q, buf, len, &n);
    if (result) {
      if (result != CURLE_AGAIN)
        return result;
      if (*pwritten)
        result = CURLE_OK;
      return result;
    } else
      if (n == 0)
        break;
    buf += n;
    len -= n;
    *pwritten += n;
  }
  return (!*pwritten && len) ? CURLE_AGAIN : CURLE_OK;
}

c_fn CURLcode Curl_bufq_sipn(struct bufq * q, size_t max_len, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread) {
  struct buf_chunk * tail = ((void *)0);
  *pnread = 0;
  tail = get_non_full_tail(q);
  if (!tail) {
    if (q->chunk_count < q->max_chunks)
      return CURLE_OUT_OF_MEMORY;
    return CURLE_AGAIN;
  }
  return chunk_slurpn(tail, max_len, reader, reader_ctx, pnread);
}

c_fn static CURLcode bufq_slurpn(struct bufq * q, size_t max_len, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread) {
  CURLcode result;
  *pnread = 0;
  while (1) {
    size_t n;
    result = Curl_bufq_sipn(q, max_len, reader, reader_ctx, &n);
    if (result) {
      if (!*pnread || result != CURLE_AGAIN) {
        return result;
      }
      result = CURLE_OK;
      break;
    } else
      if (n == 0) {
        break;
      }
    *pnread += n;
    if (max_len) {
      do {
      } while (0);
      max_len -= n;
      if (!max_len)
        break;
    }
    if (q->tail && !chunk_is_full(q->tail))
      break;
  }
  return result;
}

c_fn CURLcode Curl_bufq_slurp(struct bufq * q, Curl_bufq_reader * reader, void * reader_ctx, size_t * pnread) {
  return bufq_slurpn(q, 0, reader, reader_ctx, pnread);
}

c_tu_end sourceTU

end Curl.Lib.Bufq
