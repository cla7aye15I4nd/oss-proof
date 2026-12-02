import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Hash

open C99

c_tu_begin sourceTU "lib/hash.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long size_t;

c_typedef __uint8_t uint8_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_malloc_callback Curl_cmalloc;

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_calloc_callback Curl_ccalloc;

c_typedef int curl_socket_t;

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

c_typedef void (*Curl_hash_dtor)(void *);

c_typedef void (*Curl_hash_elem_dtor)(const void *, size_t, void *);

c_typedef enum { CURL_HASH_TYPE_BYTES, CURL_HASH_TYPE_SOCKET, CURL_HASH_TYPE_LAST } Curl_hash_type;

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

c_proto CURLcode Curl_hash_global_init(void);

c_proto void Curl_hash_init(struct Curl_hash * h, size_t slots, Curl_hash_type type, Curl_hash_dtor dtor);

c_proto void * Curl_hash_add(struct Curl_hash * h, const void * key, size_t key_len, void * p);

c_proto void * Curl_hash_add2(struct Curl_hash * h, const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor);

c_proto int Curl_hash_delete(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void Curl_hash_destroy(struct Curl_hash * h);

c_proto size_t Curl_hash_count(struct Curl_hash * h);

c_proto void Curl_hash_clean(struct Curl_hash * h);

c_proto void Curl_hash_clean_with_criterium(struct Curl_hash * h, void * user, int (*comp)(void *, void *));

c_fwd struct Curl_easy;

c_proto CURLcode Curl_rand_bytes(struct Curl_easy * data, unsigned char * rnd, size_t num);

c_typedef size_t (*hash_function)(const void *, size_t, size_t);

c_typedef size_t (*comp_function)(const void *, size_t, const void *, size_t);

c_typedef char hash_types_fit_uint8[1];

c_struct hash_functions {
  hash_function hash;
  comp_function compare;
};

c_global static size_t hash_seed;

c_fn CURLcode Curl_hash_global_init(void) {
  static _Bool seeded;
  unsigned char buf[8];
  size_t seed = 0;
  size_t i;
  CURLcode result;
  if (seeded)
    return CURLE_OK;
  result = Curl_rand_bytes(((void *)0), buf, (sizeof((buf))));
  if (result)
    return result;
  for (i = 0; i < (sizeof((buf))); i++)
    seed = (seed << 8) | buf[i];
  hash_seed = seed ? seed : 1;
  seeded = 1;
  return CURLE_OK;
}

c_proto static size_t hash_str_seeded(const void * key, size_t key_length, size_t slots_num, size_t seed);

c_fn static size_t hash_str_seeded(const void * key, size_t key_length, size_t slots_num, size_t seed) {
  const char * key_str = (const char *)key;
  const char * end = key_str + key_length;
  size_t h = 5381 ^ seed;
  while (key_str < end) {
    size_t j = (size_t)*key_str++;
    h += h << 5;
    h ^= j;
  }
  return (h % slots_num);
}

c_proto static size_t hash_str(const void * key, size_t key_length, size_t slots_num);

c_fn static size_t hash_str(const void * key, size_t key_length, size_t slots_num) {
  return hash_str_seeded(key, key_length, slots_num, hash_seed);
}

c_fn static char * hash_elem_key(struct Curl_hash_element * he) {
  return (char *)he + __builtin_offsetof(struct Curl_hash_element, key);
}

c_fn static size_t hash_socket(const void * key, size_t key_length, size_t slots_num) {
  curl_socket_t socket;
  do {
  } while (0);
  if (key_length != (sizeof((socket))))
    return 0;
  memcpy(&socket, key, (sizeof((socket))));
  return (size_t)(socket % (curl_socket_t)slots_num);
}

c_fn static size_t compare_socket(const void * key1, size_t key1_len, const void * key2, size_t key2_len) {
  curl_socket_t socket1;
  curl_socket_t socket2;
  if ((key1_len != (sizeof((socket1)))) || (key2_len != (sizeof((socket2)))))
    return 0;
  memcpy(&socket1, key1, (sizeof((socket1))));
  memcpy(&socket2, key2, (sizeof((socket2))));
  return socket1 == socket2;
}

c_fn static size_t compare_bytes(const void * key1, size_t key1_len, const void * key2, size_t key2_len) {
  return (key1_len == key2_len) && !memcmp(key1, key2, key1_len);
}

c_global static const struct hash_functions hash_functions[2] = { { hash_str, compare_bytes }, { hash_socket, compare_socket } };

c_fn static const struct hash_functions * hash_get_functions(uint8_t type) {
  do {
  } while (0);
  if ((unsigned int)type >= CURL_HASH_TYPE_LAST)
    type = CURL_HASH_TYPE_BYTES;
  return &hash_functions[type];
}

c_fn static _Bool hash_key_is_valid(uint8_t type, size_t key_len) {
  return (type == CURL_HASH_TYPE_BYTES) || ((type == CURL_HASH_TYPE_SOCKET) && (key_len == (sizeof(curl_socket_t))));
}

c_fn void Curl_hash_init(struct Curl_hash * h, size_t slots, Curl_hash_type type, Curl_hash_dtor dtor) {
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  h->table = ((void *)0);
  h->dtor = dtor;
  h->size = 0;
  h->slots = slots;
  h->type = (uint8_t)type;
}

c_fn static struct Curl_hash_element * hash_elem_create(const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor) {
  struct Curl_hash_element * he;
  he = Curl_cmalloc((sizeof(struct Curl_hash_element)) + key_len);
  if (he) {
    he->next = ((void *)0);
    memcpy(hash_elem_key(he), key, key_len);
    he->key_len = key_len;
    he->ptr = p;
    he->dtor = dtor;
  }
  return he;
}

c_fn static void hash_elem_clear_ptr(struct Curl_hash * h, struct Curl_hash_element * he) {
  do {
  } while (0);
  do {
  } while (0);
  if (he->ptr) {
    if (he->dtor)
      he->dtor(hash_elem_key(he), he->key_len, he->ptr);
    else
      h->dtor(he->ptr);
    he->ptr = ((void *)0);
  }
}

c_fn static void hash_elem_destroy(struct Curl_hash * h, struct Curl_hash_element * he) {
  hash_elem_clear_ptr(h, he);
  Curl_cfree(he);
}

c_fn static void hash_elem_unlink(struct Curl_hash * h, struct Curl_hash_element * * he_anchor, struct Curl_hash_element * he) {
  *he_anchor = he->next;
  .-h->size;
}

c_fn static void hash_elem_link(struct Curl_hash * h, struct Curl_hash_element * * he_anchor, struct Curl_hash_element * he) {
  he->next = *he_anchor;
  *he_anchor = he;
  ++h->size;
}

c_fn void * Curl_hash_add2(struct Curl_hash * h, const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor) {
  const struct hash_functions * functions;
  struct Curl_hash_element * he;
  struct Curl_hash_element * * slot;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  if (!hash_key_is_valid(h->type, key_len))
    return ((void *)0);
  if (!h->table) {
    h->table = Curl_ccalloc(h->slots, (sizeof(struct Curl_hash_element *)));
    if (!h->table)
      return ((void *)0);
  }
  functions = hash_get_functions(h->type);
  slot = &h->table[functions->hash(key, key_len, h->slots)];
  for (he = *slot; he; he = he->next) {
    if (functions->compare(hash_elem_key(he), he->key_len, key, key_len)) {
      hash_elem_clear_ptr(h, he);
      he->ptr = p;
      he->dtor = dtor;
      return p;
    }
  }
  he = hash_elem_create(key, key_len, p, dtor);
  if (!he)
    return ((void *)0);
  hash_elem_link(h, slot, he);
  return p;
}

c_fn void * Curl_hash_add(struct Curl_hash * h, const void * key, size_t key_len, void * p) {
  return Curl_hash_add2(h, key, key_len, p, ((void *)0));
}

c_fn int Curl_hash_delete(struct Curl_hash * h, const void * key, size_t key_len) {
  const struct hash_functions * functions;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  if (!hash_key_is_valid(h->type, key_len))
    return 1;
  if (h->table) {
    struct Curl_hash_element * he;
    struct Curl_hash_element * * he_anchor;
    functions = hash_get_functions(h->type);
    he_anchor = &h->table[functions->hash(key, key_len, h->slots)];
    while (*he_anchor) {
      he = *he_anchor;
      if (functions->compare(hash_elem_key(he), he->key_len, key, key_len)) {
        hash_elem_unlink(h, he_anchor, he);
        hash_elem_destroy(h, he);
        return 0;
      }
      he_anchor = &he->next;
    }
  }
  return 1;
}

c_fn void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len) {
  const struct hash_functions * functions;
  do {
  } while (0);
  do {
  } while (0);
  if (!hash_key_is_valid(h->type, key_len))
    return ((void *)0);
  if (h->table) {
    struct Curl_hash_element * he;
    do {
    } while (0);
    functions = hash_get_functions(h->type);
    he = h->table[functions->hash(key, key_len, h->slots)];
    while (he) {
      if (functions->compare(hash_elem_key(he), he->key_len, key, key_len)) {
        return he->ptr;
      }
      he = he->next;
    }
  }
  return ((void *)0);
}

c_fn void Curl_hash_destroy(struct Curl_hash * h) {
  do {
  } while (0);
  if (h->table) {
    Curl_hash_clean(h);
    do {
      Curl_cfree(h->table);
      (h->table) = ((void *)0);
    } while (0);
  }
  do {
  } while (0);
  h->slots = 0;
}

c_fn void Curl_hash_clean(struct Curl_hash * h) {
  if (h && h->table) {
    struct Curl_hash_element * he;
    struct Curl_hash_element * * he_anchor;
    size_t i;
    do {
    } while (0);
    for (i = 0; i < h->slots; ++i) {
      he_anchor = &h->table[i];
      while (*he_anchor) {
        he = *he_anchor;
        hash_elem_unlink(h, he_anchor, he);
        hash_elem_destroy(h, he);
      }
    }
  }
}

c_fn size_t Curl_hash_count(struct Curl_hash * h) {
  do {
  } while (0);
  return h->size;
}

c_fn void Curl_hash_clean_with_criterium(struct Curl_hash * h, void * user, int (*comp)(void *, void *)) {
  size_t i;
  if (!h || !h->table)
    return;
  do {
  } while (0);
  for (i = 0; i < h->slots; ++i) {
    struct Curl_hash_element * he;
    struct Curl_hash_element * * he_anchor = &h->table[i];
    while (*he_anchor) {
      if (!comp || comp(user, (*he_anchor)->ptr)) {
        he = *he_anchor;
        hash_elem_unlink(h, he_anchor, he);
        hash_elem_destroy(h, he);
      } else
        he_anchor = &(*he_anchor)->next;
    }
  }
}

c_tu_end sourceTU

end Curl.Lib.Hash
