import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicSrtm

open C99

c_tu_begin sourceTU "ssl/quic/quic_srtm.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_EncryptInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, const OSSL_PARAM * params);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_fwd struct quic_srtm_st;

c_typedef struct quic_srtm_st QUIC_SRTM;

c_proto void ossl_quic_srtm_free(QUIC_SRTM * srtm);

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_hash_mix64(uint64_t x) {
  x ^= x >> 30;
  x *= 13787848793156543929ULL;
  x ^= x >> 27;
  x *= 10723151780598845931ULL;
  x ^= x >> 31;
  return x;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long ossl_lh_hash_u64(uint64_t x) {
  x = ossl_hash_mix64(x);
  return (unsigned long)x;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long ossl_lh_hash_ptr(const void * p) {
  return ossl_lh_hash_u64((uint64_t)(uintptr_t)p);
}

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct srtm_item_st;

c_typedef struct srtm_item_st SRTM_ITEM;

c_fwd union lh_SRTM_ITEM_dummy;

c_union lh_SRTM_ITEM_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_SRTM_ITEM {
  union lh_SRTM_ITEM_dummy dummy;
};

c_fn static unsigned long lh_SRTM_ITEM_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const SRTM_ITEM *) = (unsigned long (*)(const SRTM_ITEM *))hfn;
  return hfn_conv((const SRTM_ITEM *)data);
}

c_fn static int lh_SRTM_ITEM_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const SRTM_ITEM *, const SRTM_ITEM *) = (int (*)(const SRTM_ITEM *, const SRTM_ITEM *))cfn;
  return cfn_conv((const SRTM_ITEM *)da, (const SRTM_ITEM *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_free(struct lhash_st_SRTM_ITEM * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_flush(struct lhash_st_SRTM_ITEM * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline SRTM_ITEM * lh_SRTM_ITEM_insert(struct lhash_st_SRTM_ITEM * lh, SRTM_ITEM * d) {
  return (SRTM_ITEM *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline SRTM_ITEM * lh_SRTM_ITEM_delete(struct lhash_st_SRTM_ITEM * lh, const SRTM_ITEM * d) {
  return (SRTM_ITEM *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline SRTM_ITEM * lh_SRTM_ITEM_retrieve(struct lhash_st_SRTM_ITEM * lh, const SRTM_ITEM * d) {
  return (SRTM_ITEM *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_SRTM_ITEM_error(struct lhash_st_SRTM_ITEM * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_SRTM_ITEM_num_items(struct lhash_st_SRTM_ITEM * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_SRTM_ITEM_get_down_load(struct lhash_st_SRTM_ITEM * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_set_down_load(struct lhash_st_SRTM_ITEM * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(SRTM_ITEM *) = (void (*)(SRTM_ITEM *))doall;
  doall_conv((SRTM_ITEM *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(SRTM_ITEM *, void *) = (void (*)(SRTM_ITEM *, void *))doall;
  doall_conv((SRTM_ITEM *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_doall(struct lhash_st_SRTM_ITEM * lh, void (*doall)(SRTM_ITEM *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_SRTM_ITEM * lh_SRTM_ITEM_new(unsigned long (*hfn)(const SRTM_ITEM *), int (*cfn)(const SRTM_ITEM *, const SRTM_ITEM *)) {
  return (struct lhash_st_SRTM_ITEM *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_SRTM_ITEM_hfn_thunk, lh_SRTM_ITEM_cfn_thunk, lh_SRTM_ITEM_doall_thunk, lh_SRTM_ITEM_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SRTM_ITEM_doall_arg(struct lhash_st_SRTM_ITEM * lh, void (*doallarg)(SRTM_ITEM *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_SRTM_ITEM;

c_struct srtm_item_st {
  SRTM_ITEM * next_by_srt_blinded;
  SRTM_ITEM * next_by_seq_num;
  void * opaque;
  uint64_t seq_num;
  QUIC_STATELESS_RESET_TOKEN srt;
  unsigned char srt_blinded[16];
};

c_struct quic_srtm_st {
  EVP_CIPHER_CTX * blind_ctx;
  struct lhash_st_SRTM_ITEM * items_fwd;
  struct lhash_st_SRTM_ITEM * items_rev;
  unsigned int alloc_failed : 1;
};

c_fn static unsigned long items_fwd_hash(const SRTM_ITEM * item) {
  return ossl_lh_hash_ptr(item->opaque);
}

c_fn static int items_fwd_cmp(const SRTM_ITEM * a, const SRTM_ITEM * b) {
  return a->opaque != b->opaque;
}

c_fn static unsigned long items_rev_hash(const SRTM_ITEM * item) {
  unsigned long l;
  memcpy(&l, item->srt_blinded, (sizeof((l))));
  return l;
}

c_fn static int items_rev_cmp(const SRTM_ITEM * a, const SRTM_ITEM * b) {
  return memcmp(a->srt_blinded, b->srt_blinded, (sizeof((a->srt_blinded))));
}

c_fn static int srtm_check_lh(QUIC_SRTM * srtm, struct lhash_st_SRTM_ITEM * lh) {
  if (lh_SRTM_ITEM_error(lh)) {
    srtm->alloc_failed = 1;
    return 0;
  }
  return 1;
}

c_fn QUIC_SRTM * ossl_quic_srtm_new(OSSL_LIB_CTX * libctx, const char * propq) {
  QUIC_SRTM * srtm = ((void *)0);
  unsigned char key[16];
  EVP_CIPHER * ecb = ((void *)0);
  if (RAND_priv_bytes_ex(libctx, key, (sizeof((key))), (sizeof((key))) * 8) != 1)
    goto err;
  if ((srtm = CRYPTO_zalloc((sizeof((*srtm))), "ssl/quic/quic_srtm.c", 120)) == ((void *)0))
    return ((void *)0);
  if ((ecb = EVP_CIPHER_fetch(libctx, "AES-128-ECB", propq)) == ((void *)0))
    goto err;
  if ((srtm->blind_ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
    goto err;
  if (!EVP_EncryptInit_ex2(srtm->blind_ctx, ecb, key, ((void *)0), ((void *)0)))
    goto err;
  EVP_CIPHER_free(ecb);
  ecb = ((void *)0);
  if ((srtm->items_fwd = lh_SRTM_ITEM_new(items_fwd_hash, items_fwd_cmp)) == ((void *)0) || (srtm->items_rev = lh_SRTM_ITEM_new(items_rev_hash, items_rev_cmp)) == ((void *)0))
    goto err;
  return srtm;
  err:
  ossl_quic_srtm_free(srtm);
  EVP_CIPHER_free(ecb);
  return ((void *)0);
}

c_fn static void srtm_free_each(SRTM_ITEM * ihead) {
  SRTM_ITEM * inext;
  SRTM_ITEM * item = ihead;
  for (item = item->next_by_seq_num; item != ((void *)0); item = inext) {
    inext = item->next_by_seq_num;
    CRYPTO_free(item, "ssl/quic/quic_srtm.c", 159);
  }
  CRYPTO_free(ihead, "ssl/quic/quic_srtm.c", 162);
}

c_fn void ossl_quic_srtm_free(QUIC_SRTM * srtm) {
  if (srtm == ((void *)0))
    return;
  lh_SRTM_ITEM_free(srtm->items_rev);
  if (srtm->items_fwd != ((void *)0)) {
    lh_SRTM_ITEM_doall(srtm->items_fwd, srtm_free_each);
    lh_SRTM_ITEM_free(srtm->items_fwd);
  }
  EVP_CIPHER_CTX_free(srtm->blind_ctx);
  CRYPTO_free(srtm, "ssl/quic/quic_srtm.c", 182);
}

c_fn static SRTM_ITEM * srtm_find(QUIC_SRTM * srtm, void * opaque, uint64_t seq_num, SRTM_ITEM * * head_p, SRTM_ITEM * * prev_p) {
  SRTM_ITEM key;
  SRTM_ITEM * item = ((void *)0);
  SRTM_ITEM * prev = ((void *)0);
  key.opaque = opaque;
  item = lh_SRTM_ITEM_retrieve(srtm->items_fwd, &key);
  if (head_p != ((void *)0))
    *head_p = item;
  for (; item != ((void *)0); prev = item, item = item->next_by_seq_num)
    if (item->seq_num == seq_num) {
      break;
    } else
      if (item->seq_num < seq_num) {
        item = ((void *)0);
        break;
      }
  if (prev_p != ((void *)0))
    *prev_p = prev;
  return item;
}

c_fn static void sorted_insert_seq_num(SRTM_ITEM * head, SRTM_ITEM * item, SRTM_ITEM * * new_head) {
  uint64_t seq_num = item->seq_num;
  SRTM_ITEM * cur = head;
  SRTM_ITEM * * fixup = new_head;
  *new_head = head;
  while (cur != ((void *)0) && cur->seq_num > seq_num) {
    fixup = &cur->next_by_seq_num;
    cur = cur->next_by_seq_num;
  }
  item->next_by_seq_num = *fixup;
  *fixup = item;
}

c_fn static void sorted_insert_srt(SRTM_ITEM * head, SRTM_ITEM * item, SRTM_ITEM * * new_head) {
  uintptr_t opaque = (uintptr_t)item->opaque;
  SRTM_ITEM * cur = head;
  SRTM_ITEM * * fixup = new_head;
  *new_head = head;
  while (cur != ((void *)0) && (uintptr_t)cur->opaque > opaque) {
    fixup = &cur->next_by_srt_blinded;
    cur = cur->next_by_srt_blinded;
  }
  item->next_by_srt_blinded = *fixup;
  *fixup = item;
}

c_fn static int srtm_compute_blinded(QUIC_SRTM * srtm, SRTM_ITEM * item, const QUIC_STATELESS_RESET_TOKEN * token) {
  int outl = 0;
  if (!EVP_EncryptUpdate(srtm->blind_ctx, item->srt_blinded, &outl, (const unsigned char *)token, (sizeof((*token)))))
    return 0;
  if (!__builtin_expect(!!((outl == (sizeof((*token)))) != 0), 1))
    return 0;
  return 1;
}

c_fn int ossl_quic_srtm_add(QUIC_SRTM * srtm, void * opaque, uint64_t seq_num, const QUIC_STATELESS_RESET_TOKEN * token) {
  SRTM_ITEM * item = ((void *)0);
  SRTM_ITEM * head = ((void *)0);
  SRTM_ITEM * new_head;
  SRTM_ITEM * r_item;
  if (srtm->alloc_failed)
    return 0;
  if ((item = srtm_find(srtm, opaque, seq_num, &head, ((void *)0))) != ((void *)0))
    return 0;
  if ((item = CRYPTO_zalloc((sizeof((*item))), "ssl/quic/quic_srtm.c", 300)) == ((void *)0))
    return 0;
  item->opaque = opaque;
  item->seq_num = seq_num;
  item->srt = *token;
  if (!srtm_compute_blinded(srtm, item, &item->srt)) {
    CRYPTO_free(item, "ssl/quic/quic_srtm.c", 307);
    return 0;
  }
  if (head == ((void *)0)) {
    lh_SRTM_ITEM_insert(srtm->items_fwd, item);
    if (!srtm_check_lh(srtm, srtm->items_fwd)) {
      CRYPTO_free(item, "ssl/quic/quic_srtm.c", 316);
      return 0;
    }
  } else {
    sorted_insert_seq_num(head, item, &new_head);
    if (new_head != head) {
      lh_SRTM_ITEM_insert(srtm->items_fwd, new_head);
      if (!srtm_check_lh(srtm, srtm->items_fwd)) {
        CRYPTO_free(item, "ssl/quic/quic_srtm.c", 324);
        return 0;
      }
    }
  }
  r_item = lh_SRTM_ITEM_retrieve(srtm->items_rev, item);
  if (r_item == ((void *)0)) {
    lh_SRTM_ITEM_insert(srtm->items_rev, item);
    if (!srtm_check_lh(srtm, srtm->items_rev))
      return 0;
  } else {
    sorted_insert_srt(r_item, item, &new_head);
    if (new_head != r_item) {
      lh_SRTM_ITEM_insert(srtm->items_rev, new_head);
      if (!srtm_check_lh(srtm, srtm->items_rev))
        return 0;
    }
  }
  return 1;
}

c_fn static int srtm_remove_from_rev(QUIC_SRTM * srtm, SRTM_ITEM * item) {
  SRTM_ITEM * rh_item;
  rh_item = lh_SRTM_ITEM_retrieve(srtm->items_rev, item);
  ((void)(0));
  if (rh_item == item) {
    if (item->next_by_srt_blinded != ((void *)0)) {
      lh_SRTM_ITEM_insert(srtm->items_rev, item->next_by_srt_blinded);
      if (!srtm_check_lh(srtm, srtm->items_rev))
        return 0;
    } else {
      lh_SRTM_ITEM_delete(srtm->items_rev, item);
    }
  } else {
    for (; rh_item->next_by_srt_blinded != item; rh_item = rh_item->next_by_srt_blinded)
      ;
    rh_item->next_by_srt_blinded = item->next_by_srt_blinded;
  }
  return 1;
}

c_fn int ossl_quic_srtm_remove(QUIC_SRTM * srtm, void * opaque, uint64_t seq_num, uint8_t * match) {
  SRTM_ITEM * item;
  SRTM_ITEM * prev = ((void *)0);
  uint8_t match_sink;
  if (match == ((void *)0))
    match = &match_sink;
  *match = 0;
  if (srtm->alloc_failed)
    return 0;
  if ((item = srtm_find(srtm, opaque, seq_num, ((void *)0), &prev)) == ((void *)0))
    return 1;
  *match = 1;
  if (prev == ((void *)0)) {
    if (item->next_by_seq_num != ((void *)0)) {
      lh_SRTM_ITEM_insert(srtm->items_fwd, item->next_by_seq_num);
      if (!srtm_check_lh(srtm, srtm->items_fwd))
        return 0;
    } else {
      lh_SRTM_ITEM_delete(srtm->items_fwd, item);
    }
  } else {
    prev->next_by_seq_num = item->next_by_seq_num;
  }
  if (!srtm_remove_from_rev(srtm, item))
    return 0;
  CRYPTO_free(item, "ssl/quic/quic_srtm.c", 426);
  return 1;
}

c_fn int ossl_quic_srtm_cull(QUIC_SRTM * srtm, void * opaque) {
  SRTM_ITEM key;
  SRTM_ITEM * item = ((void *)0);
  SRTM_ITEM * inext;
  SRTM_ITEM * ihead;
  key.opaque = opaque;
  if (srtm->alloc_failed)
    return 0;
  if ((ihead = lh_SRTM_ITEM_retrieve(srtm->items_fwd, &key)) == ((void *)0))
    return 1;
  for (item = ihead; item != ((void *)0); item = inext) {
    inext = item->next_by_seq_num;
    if (item != ihead) {
      srtm_remove_from_rev(srtm, item);
      CRYPTO_free(item, "ssl/quic/quic_srtm.c", 446);
    }
  }
  lh_SRTM_ITEM_delete(srtm->items_fwd, ihead);
  srtm_remove_from_rev(srtm, ihead);
  CRYPTO_free(ihead, "ssl/quic/quic_srtm.c", 452);
  return 1;
}

c_fn int ossl_quic_srtm_lookup(QUIC_SRTM * srtm, const QUIC_STATELESS_RESET_TOKEN * token, size_t idx, void * * opaque, uint64_t * seq_num) {
  SRTM_ITEM key;
  SRTM_ITEM * item;
  if (srtm->alloc_failed)
    return 0;
  if (!srtm_compute_blinded(srtm, &key, token))
    return 0;
  item = lh_SRTM_ITEM_retrieve(srtm->items_rev, &key);
  for (; idx > 0 && item != ((void *)0); .-idx, item = item->next_by_srt_blinded)
    ;
  if (item == ((void *)0))
    return 0;
  if (opaque != ((void *)0))
    *opaque = item->opaque;
  if (seq_num != ((void *)0))
    *seq_num = item->seq_num;
  return 1;
}

c_fn void ossl_quic_srtm_check(const QUIC_SRTM * srtm) {
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicSrtm
