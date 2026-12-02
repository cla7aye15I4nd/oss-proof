import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.U32Ptrset

open C99

c_tu_begin sourceTU "lib/u32_ptrset.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long size_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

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

c_typedef_fn void Curl_u32_ptrset_dtor(uint32_t, void *);

c_struct u32_ptrset {
  void * * data;
  uint32_t * ids;
  uint32_t * psl;
  uint32_t slotmask;
  uint32_t count;
  Curl_u32_ptrset_dtor * dtor;
  uint8_t slotbits;
};

c_proto void Curl_u32_ptrset_init(struct u32_ptrset * set, Curl_u32_ptrset_dtor * dtor);

c_proto void Curl_u32_ptrset_clear(struct u32_ptrset * set);

c_proto uint32_t Curl_u32_ptrset_count(struct u32_ptrset * set);

c_proto void * Curl_u32_ptrset_get(struct u32_ptrset * set, uint32_t id);

c_proto CURLcode Curl_u32_ptrset_set(struct u32_ptrset * set, uint32_t id, void * ptr);

c_proto void Curl_u32_ptrset_unset(struct u32_ptrset * set, uint32_t id);

c_typedef_fn _Bool Curl_u32_ptrset_visit_cb(uint32_t, void *, void *);

c_proto void Curl_u32_ptrset_visit(struct u32_ptrset * set, Curl_u32_ptrset_visit_cb * cb, void * user_data);

c_fn void Curl_u32_ptrset_init(struct u32_ptrset * set, Curl_u32_ptrset_dtor * dtor) {
  memset(set, 0, (sizeof((*set))));
  set->dtor = dtor;
}

c_fn void Curl_u32_ptrset_clear(struct u32_ptrset * set) {
  uint32_t i;
  do {
  } while (0);
  if (set->dtor)
    for (i = 0; i < (((set)->slotbits) ? (1U << ((set)->slotbits)) : 0); ++i)
      if (set->data[i])
        set->dtor(set->ids[i], set->data[i]);
  do {
    Curl_cfree(set->data);
    (set->data) = ((void *)0);
  } while (0);
  Curl_u32_ptrset_init(set, set->dtor);
}

c_fn static void u32_ptrset_add(struct u32_ptrset * set, uint32_t id, void * ptr) {
  uint32_t i = (uint32_t)((id) & (set)->slotmask);
  uint32_t psl = 0;
  while (set->data[i]) {
    if (psl > set->psl[i]) {
      void * tmpdata;
      tmpdata = set->data[i];
      set->data[i] = ptr;
      ptr = tmpdata;
      (((set->psl[i]) ^= (psl)), ((psl) ^= (set->psl[i])), ((set->psl[i]) ^= (psl)));
      (((set->ids[i]) ^= (id)), ((id) ^= (set->ids[i])), ((set->ids[i]) ^= (id)));
    }
    i = (uint32_t)((i + 1) & (set)->slotmask);
    ++psl;
  }
  set->ids[i] = id;
  set->data[i] = ptr;
  set->psl[i] = psl;
  ++set->count;
}

c_fn static _Bool u32_ptrset_grow(struct u32_ptrset * set) {
  uint32_t i;
  uint32_t * prev_ids;
  uint8_t nslotbits;
  uint8_t pslotbits;
  void * * prev_data;
  size_t nslots;
  const size_t slot_size = ((sizeof(void *)) + (2 * (sizeof(uint32_t))));
  void * d;
  if (set->slotbits >= 31)
    return 0;
  nslotbits = set->slotbits ? (uint8_t)(set->slotbits + 1) : 5;
  nslots = ((nslotbits) ? (1U << (nslotbits)) : 0);
  if (nslots > ((18446744073709551615UL) / slot_size))
    return 0;
  d = Curl_ccalloc(1, nslots * slot_size);
  if (!d)
    return 0;
  prev_data = set->data;
  prev_ids = set->ids;
  pslotbits = set->slotbits;
  set->data = d;
  set->ids = (uint32_t *)(set->data + nslots);
  set->psl = (uint32_t *)(set->ids + nslots);
  set->slotbits = nslotbits;
  set->slotmask = (uint32_t)((1U << set->slotbits) - 1);
  set->count = 0;
  for (i = 0; i < ((pslotbits) ? (1U << (pslotbits)) : 0); ++i) {
    if (prev_data[i])
      u32_ptrset_add(set, prev_ids[i], prev_data[i]);
  }
  if (prev_data)
    Curl_cfree(prev_data);
  return 1;
}

c_fn static _Bool u32_ptrset_get_index(struct u32_ptrset * set, uint32_t id, uint32_t * pindex) {
  uint32_t i = (uint32_t)((id) & (set)->slotmask);
  uint32_t psl = 0;
  if (!set->data)
    return 0;
  while (set->data[i] && (psl <= set->psl[i])) {
    if (set->ids[i] == id) {
      *pindex = i;
      return 1;
    }
    i = (uint32_t)((i + 1) & (set)->slotmask);
    ++psl;
  }
  *pindex = 0;
  return 0;
}

c_fn uint32_t Curl_u32_ptrset_count(struct u32_ptrset * set) {
  return set->count;
}

c_fn void * Curl_u32_ptrset_get(struct u32_ptrset * set, uint32_t id) {
  uint32_t i;
  do {
  } while (0);
  if (u32_ptrset_get_index(set, id, &i))
    return set->data[i];
  return ((void *)0);
}

c_fn CURLcode Curl_u32_ptrset_set(struct u32_ptrset * set, uint32_t id, void * ptr) {
  uint32_t i;
  do {
  } while (0);
  if (!ptr) {
    Curl_u32_ptrset_unset(set, id);
    return CURLE_OK;
  }
  if (u32_ptrset_get_index(set, id, &i)) {
    if (set->dtor && (set->data[i] != ptr))
      set->dtor(set->ids[i], set->data[i]);
    set->data[i] = ptr;
    return CURLE_OK;
  }
  if ((set->count >= (((set)->slotbits) ? (1U << ((set)->slotbits)) : 0)) && !u32_ptrset_grow(set)) {
    return CURLE_OUT_OF_MEMORY;
  }
  u32_ptrset_add(set, id, ptr);
  return CURLE_OK;
}

c_fn static void u32_ptrset_unset(struct u32_ptrset * set, uint32_t id) {
  uint32_t i;
  uint32_t j;
  do {
  } while (0);
  if (u32_ptrset_get_index(set, id, &i)) {
    if (set->dtor)
      set->dtor(set->ids[i], set->data[i]);
    set->data[i] = ((void *)0);
    set->ids[i] = set->psl[i] = 0;
    .-set->count;
    j = (uint32_t)((i + 1) & (set)->slotmask);
    while (set->data[j] && set->psl[j]) {
      set->data[i] = set->data[j];
      set->ids[i] = set->ids[j];
      set->psl[i] = set->psl[j] - 1;
      set->data[j] = ((void *)0);
      set->ids[j] = set->psl[j] = 0;
      i = j;
      j = (uint32_t)((i + 1) & (set)->slotmask);
    }
  }
}

c_fn void Curl_u32_ptrset_unset(struct u32_ptrset * set, uint32_t id) {
  u32_ptrset_unset(set, id);
}

c_fn void Curl_u32_ptrset_visit(struct u32_ptrset * set, Curl_u32_ptrset_visit_cb * cb, void * user_data) {
  uint32_t i;
  for (i = 0; i < (((set)->slotbits) ? (1U << ((set)->slotbits)) : 0); ++i) {
    if (set->data[i] && !cb(set->ids[i], set->data[i], user_data))
      break;
  }
}

c_tu_end sourceTU

end Curl.Lib.U32Ptrset
