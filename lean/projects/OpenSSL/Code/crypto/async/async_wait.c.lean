import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsync.AsyncWait

open C99

c_tu_begin sourceTU "crypto/async/async_wait.c"


c_typedef unsigned long size_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct async_wait_ctx_st;

c_typedef struct async_wait_ctx_st ASYNC_WAIT_CTX;

c_typedef int (*ASYNC_callback_fn)(void *);

c_struct fd_lookup_st {
  const void * key;
  int fd;
  void * custom_data;
  void (*cleanup)(ASYNC_WAIT_CTX *, const void *, int, void *);
  int add;
  int del;
  struct fd_lookup_st * next;
};

c_struct async_wait_ctx_st {
  struct fd_lookup_st * fds;
  size_t numadd;
  size_t numdel;
  ASYNC_callback_fn callback;
  void * callback_arg;
  int status;
};

c_fn ASYNC_WAIT_CTX * ASYNC_WAIT_CTX_new(void) {
  return CRYPTO_zalloc((sizeof(ASYNC_WAIT_CTX)), "crypto/async/async_wait.c", 17);
}

c_fn void ASYNC_WAIT_CTX_free(ASYNC_WAIT_CTX * ctx) {
  struct fd_lookup_st * curr;
  struct fd_lookup_st * next;
  if (ctx == ((void *)0))
    return;
  curr = ctx->fds;
  while (curr != ((void *)0)) {
    if (!curr->del) {
      if (curr->cleanup != ((void *)0))
        curr->cleanup(ctx, curr->key, curr->fd, curr->custom_data);
    }
    next = curr->next;
    CRYPTO_free(curr, "crypto/async/async_wait.c", 37);
    curr = next;
  }
  CRYPTO_free(ctx, "crypto/async/async_wait.c", 41);
}

c_fn int ASYNC_WAIT_CTX_set_wait_fd(ASYNC_WAIT_CTX * ctx, const void * key, int fd, void * custom_data, void (*cleanup)(ASYNC_WAIT_CTX *, const void *, int, void *)) {
  struct fd_lookup_st * fdlookup;
  if ((fdlookup = CRYPTO_zalloc((sizeof((*fdlookup))), "crypto/async/async_wait.c", 51)) == ((void *)0))
    return 0;
  fdlookup->key = key;
  fdlookup->fd = fd;
  fdlookup->custom_data = custom_data;
  fdlookup->cleanup = cleanup;
  fdlookup->add = 1;
  fdlookup->next = ctx->fds;
  ctx->fds = fdlookup;
  ctx->numadd++;
  return 1;
}

c_fn int ASYNC_WAIT_CTX_get_fd(ASYNC_WAIT_CTX * ctx, const void * key, int * fd, void * * custom_data) {
  struct fd_lookup_st * curr;
  curr = ctx->fds;
  while (curr != ((void *)0)) {
    if (curr->del) {
      curr = curr->next;
      continue;
    }
    if (curr->key == key) {
      *fd = curr->fd;
      *custom_data = curr->custom_data;
      return 1;
    }
    curr = curr->next;
  }
  return 0;
}

c_fn int ASYNC_WAIT_CTX_get_all_fds(ASYNC_WAIT_CTX * ctx, int * fd, size_t * numfds) {
  struct fd_lookup_st * curr;
  curr = ctx->fds;
  *numfds = 0;
  while (curr != ((void *)0)) {
    if (curr->del) {
      curr = curr->next;
      continue;
    }
    if (fd != ((void *)0)) {
      *fd = curr->fd;
      fd++;
    }
    (*numfds)++;
    curr = curr->next;
  }
  return 1;
}

c_fn int ASYNC_WAIT_CTX_get_changed_fds(ASYNC_WAIT_CTX * ctx, int * addfd, size_t * numaddfds, int * delfd, size_t * numdelfds) {
  struct fd_lookup_st * curr;
  *numaddfds = ctx->numadd;
  *numdelfds = ctx->numdel;
  if (addfd == ((void *)0) && delfd == ((void *)0))
    return 1;
  curr = ctx->fds;
  while (curr != ((void *)0)) {
    if (curr->del && !curr->add && (delfd != ((void *)0))) {
      *delfd = curr->fd;
      delfd++;
    }
    if (curr->add && !curr->del && (addfd != ((void *)0))) {
      *addfd = curr->fd;
      addfd++;
    }
    curr = curr->next;
  }
  return 1;
}

c_fn int ASYNC_WAIT_CTX_clear_fd(ASYNC_WAIT_CTX * ctx, const void * key) {
  struct fd_lookup_st * curr;
  struct fd_lookup_st * prev;
  curr = ctx->fds;
  prev = ((void *)0);
  while (curr != ((void *)0)) {
    if (curr->del == 1) {
      prev = curr;
      curr = curr->next;
      continue;
    }
    if (curr->key == key) {
      if (curr->add == 1) {
        if (ctx->fds == curr) {
          ctx->fds = curr->next;
        } else {
          prev->next = curr->next;
        }
        CRYPTO_free(curr, "crypto/async/async_wait.c", 164);
        ctx->numadd.-;
        return 1;
      }
      curr->del = 1;
      ctx->numdel++;
      return 1;
    }
    prev = curr;
    curr = curr->next;
  }
  return 0;
}

c_fn int ASYNC_WAIT_CTX_set_callback(ASYNC_WAIT_CTX * ctx, ASYNC_callback_fn callback, void * callback_arg) {
  if (ctx == ((void *)0))
    return 0;
  ctx->callback = callback;
  ctx->callback_arg = callback_arg;
  return 1;
}

c_fn int ASYNC_WAIT_CTX_get_callback(ASYNC_WAIT_CTX * ctx, ASYNC_callback_fn * callback, void * * callback_arg) {
  if (ctx->callback == ((void *)0))
    return 0;
  *callback = ctx->callback;
  *callback_arg = ctx->callback_arg;
  return 1;
}

c_fn int ASYNC_WAIT_CTX_set_status(ASYNC_WAIT_CTX * ctx, int status) {
  ctx->status = status;
  return 1;
}

c_fn int ASYNC_WAIT_CTX_get_status(ASYNC_WAIT_CTX * ctx) {
  return ctx->status;
}

c_fn void async_wait_ctx_reset_counts(ASYNC_WAIT_CTX * ctx) {
  struct fd_lookup_st * curr;
  struct fd_lookup_st * prev = ((void *)0);
  ctx->numadd = 0;
  ctx->numdel = 0;
  curr = ctx->fds;
  while (curr != ((void *)0)) {
    if (curr->del) {
      if (prev == ((void *)0))
        ctx->fds = curr->next;
      else
        prev->next = curr->next;
      CRYPTO_free(curr, "crypto/async/async_wait.c", 234);
      if (prev == ((void *)0))
        curr = ctx->fds;
      else
        curr = prev->next;
      continue;
    }
    if (curr->add) {
      curr->add = 0;
    }
    prev = curr;
    curr = curr->next;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoAsync.AsyncWait
