import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.UintSpbset

open C99

c_tu_begin sourceTU "lib/uint-spbset.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long size_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef void (*curl_free_callback)(void *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_calloc_callback Curl_ccalloc;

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

c_struct uint32_spbset_chunk {
  struct uint32_spbset_chunk * next;
  uint64_t slots[4];
  uint32_t offset;
};

c_struct uint32_spbset {
  struct uint32_spbset_chunk head;
};

c_proto void Curl_uint32_spbset_init(struct uint32_spbset * bset);

c_proto void Curl_uint32_spbset_destroy(struct uint32_spbset * bset);

c_proto uint32_t Curl_uint32_spbset_count(struct uint32_spbset * bset);

c_proto _Bool Curl_uint32_spbset_add(struct uint32_spbset * bset, uint32_t i);

c_proto void Curl_uint32_spbset_remove(struct uint32_spbset * bset, uint32_t i);

c_proto _Bool Curl_uint32_spbset_contains(struct uint32_spbset * bset, uint32_t i);

c_proto _Bool Curl_uint32_spbset_first(struct uint32_spbset * bset, uint32_t * pfirst);

c_proto _Bool Curl_uint32_spbset_next(struct uint32_spbset * bset, uint32_t last, uint32_t * pnext);

c_fn void Curl_uint32_spbset_init(struct uint32_spbset * bset) {
  memset(bset, 0, (sizeof((*bset))));
}

c_proto static void uint32_spbset_clear(struct uint32_spbset * bset);

c_fn static void uint32_spbset_clear(struct uint32_spbset * bset) {
  struct uint32_spbset_chunk * next;
  struct uint32_spbset_chunk * chunk;
  for (chunk = bset->head.next; chunk; chunk = next) {
    next = chunk->next;
    Curl_cfree(chunk);
  }
  memset(&bset->head, 0, (sizeof((bset->head))));
}

c_fn void Curl_uint32_spbset_destroy(struct uint32_spbset * bset) {
  do {
  } while (0);
  uint32_spbset_clear(bset);
}

c_fn uint32_t Curl_uint32_spbset_count(struct uint32_spbset * bset) {
  struct uint32_spbset_chunk * chunk;
  uint32_t i;
  uint32_t n = 0;
  for (chunk = &bset->head; chunk; chunk = chunk->next) {
    for (i = 0; i < 4; ++i) {
      if (chunk->slots[i])
        n += __builtin_popcountl(chunk->slots[i]);
    }
  }
  return n;
}

c_fn static _Bool uint32_spbset_empty_chunk(struct uint32_spbset_chunk * chunk) {
  uint32_t i;
  for (i = 0; i < 4; ++i) {
    if (chunk->slots[i])
      return 0;
  }
  return 1;
}

c_fn static struct uint32_spbset_chunk * uint32_spbset_unlink_empty(struct uint32_spbset * bset, uint32_t for_offset) {
  struct uint32_spbset_chunk * chunk;
  struct uint32_spbset_chunk * * panchor = ((void *)0);
  for (chunk = &bset->head; chunk; panchor = &chunk->next, chunk = chunk->next) {
    if (uint32_spbset_empty_chunk(chunk))
      break;
  }
  if (chunk) {
    if (chunk == &bset->head) {
      if (!bset->head.next || (for_offset < bset->head.next->offset)) {
        return &bset->head;
      }
      chunk = bset->head.next;
      memcpy(&bset->head, chunk, (sizeof((bset->head))));
      memset(chunk, 0, (sizeof((*chunk))));
    } else {
      *panchor = chunk->next;
      memset(chunk, 0, (sizeof((*chunk))));
    }
  }
  return chunk;
}

c_fn static struct uint32_spbset_chunk * uint32_spbset_insert_chunk(struct uint32_spbset * bset, struct uint32_spbset_chunk * nchunk) {
  struct uint32_spbset_chunk * chunk;
  struct uint32_spbset_chunk * * panchor;
  if (nchunk->offset < bset->head.offset) {
    uint32_t offset = nchunk->offset;
    memcpy(nchunk, &bset->head, (sizeof((*nchunk))));
    memset(&bset->head, 0, (sizeof((bset->head))));
    bset->head.next = nchunk;
    bset->head.offset = offset;
    return &bset->head;
  }
  do {
  } while (0);
  panchor = &bset->head.next;
  for (chunk = *panchor; chunk; panchor = &chunk->next, chunk = chunk->next) {
    if (chunk->offset > nchunk->offset) {
      nchunk->next = chunk;
      *panchor = nchunk;
      return nchunk;
    }
  }
  *panchor = nchunk;
  return nchunk;
}

c_fn static struct uint32_spbset_chunk * uint32_spbset_get_chunk(struct uint32_spbset * bset, uint32_t i, _Bool grow) {
  struct uint32_spbset_chunk * chunk;
  uint32_t i_offset = (i & ~((4 * 64) - 1));
  if (!bset)
    return ((void *)0);
  for (chunk = &bset->head; chunk; chunk = chunk->next) {
    if (chunk->offset == i_offset)
      return chunk;
    else
      if (chunk->offset > i_offset)
        break;
  }
  if (!grow)
    return ((void *)0);
  chunk = uint32_spbset_unlink_empty(bset, i_offset);
  if (chunk) {
    chunk->offset = i_offset;
    if (chunk == &bset->head)
      return &bset->head;
  } else {
    chunk = Curl_ccalloc(1, (sizeof((*chunk))));
    if (!chunk)
      return ((void *)0);
    chunk->offset = i_offset;
  }
  return uint32_spbset_insert_chunk(bset, chunk);
}

c_fn _Bool Curl_uint32_spbset_add(struct uint32_spbset * bset, uint32_t i) {
  struct uint32_spbset_chunk * chunk = uint32_spbset_get_chunk(bset, i, 1);
  if (!chunk)
    return 0;
  do {
  } while (0);
  i -= chunk->offset;
  do {
  } while (0);
  chunk->slots[(i / 64)] |= ((uint64_t)1 << (i % 64));
  return 1;
}

c_fn void Curl_uint32_spbset_remove(struct uint32_spbset * bset, uint32_t i) {
  struct uint32_spbset_chunk * chunk = uint32_spbset_get_chunk(bset, i, 0);
  if (chunk) {
    do {
    } while (0);
    i -= chunk->offset;
    do {
    } while (0);
    chunk->slots[(i / 64)] &= ~((uint64_t)1 << (i % 64));
  }
}

c_fn _Bool Curl_uint32_spbset_contains(struct uint32_spbset * bset, uint32_t i) {
  struct uint32_spbset_chunk * chunk = uint32_spbset_get_chunk(bset, i, 0);
  if (chunk) {
    do {
    } while (0);
    i -= chunk->offset;
    do {
    } while (0);
    return (chunk->slots[i / 64] & ((uint64_t)1 << (i % 64))) != 0;
  }
  return 0;
}

c_fn _Bool Curl_uint32_spbset_first(struct uint32_spbset * bset, uint32_t * pfirst) {
  struct uint32_spbset_chunk * chunk;
  uint32_t i;
  for (chunk = &bset->head; chunk; chunk = chunk->next) {
    for (i = 0; i < 4; ++i) {
      if (chunk->slots[i]) {
        *pfirst = chunk->offset + ((i * 64) + __builtin_ctzl(chunk->slots[i]));
        return 1;
      }
    }
  }
  *pfirst = 0;
  return 0;
}

c_fn static _Bool uint32_spbset_chunk_first(struct uint32_spbset_chunk * chunk, uint32_t * pfirst) {
  uint32_t i;
  for (i = 0; i < 4; ++i) {
    if (chunk->slots[i]) {
      *pfirst = chunk->offset + ((i * 64) + __builtin_ctzl(chunk->slots[i]));
      return 1;
    }
  }
  *pfirst = (4294967295U);
  return 0;
}

c_fn static _Bool uint32_spbset_chunk_next(struct uint32_spbset_chunk * chunk, uint32_t last, uint32_t * pnext) {
  if (chunk->offset <= last) {
    uint64_t x;
    uint32_t i = ((last - chunk->offset) / 64);
    if (i < 4) {
      x = (chunk->slots[i] >> (last % 64));
      if (x) {
        *pnext = last + __builtin_ctzl(x);
        return 1;
      }
      for (i = i + 1; i < 4; ++i) {
        if (chunk->slots[i]) {
          *pnext = chunk->offset + ((i * 64) + __builtin_ctzl(chunk->slots[i]));
          return 1;
        }
      }
    }
  }
  *pnext = (4294967295U);
  return 0;
}

c_fn _Bool Curl_uint32_spbset_next(struct uint32_spbset * bset, uint32_t last, uint32_t * pnext) {
  struct uint32_spbset_chunk * chunk;
  uint32_t last_offset;
  ++last;
  last_offset = (last & ~((4 * 64) - 1));
  for (chunk = &bset->head; chunk; chunk = chunk->next) {
    if (chunk->offset >= last_offset) {
      break;
    }
  }
  if (chunk && (chunk->offset == last_offset)) {
    if (uint32_spbset_chunk_next(chunk, last, pnext))
      return 1;
    chunk = chunk->next;
  }
  while (chunk) {
    if (uint32_spbset_chunk_first(chunk, pnext))
      return 1;
    chunk = chunk->next;
  }
  *pnext = (4294967295U);
  return 0;
}

c_tu_end sourceTU

end Curl.Lib.UintSpbset
