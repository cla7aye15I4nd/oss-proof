import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTxtDb.TxtDb

open C99

c_tu_begin sourceTU "crypto/txt_db/txt_db.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef char * OPENSSL_STRING;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_fwd union lh_OPENSSL_STRING_dummy;

c_union lh_OPENSSL_STRING_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_OPENSSL_STRING {
  union lh_OPENSSL_STRING_dummy dummy;
};

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STRING * ossl_check_OPENSSL_STRING_lh_plain_type(OPENSSL_STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STRING * ossl_check_const_OPENSSL_STRING_lh_plain_type(const OPENSSL_STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LHASH * ossl_check_OPENSSL_STRING_lh_type(struct lhash_st_OPENSSL_STRING * lh) {
  return (OPENSSL_LHASH *)lh;
}

c_fwd struct stack_st_OPENSSL_PSTRING;

c_typedef void (*sk_OPENSSL_PSTRING_freefunc)(OPENSSL_STRING *);

c_typedef OPENSSL_STRING * (*sk_OPENSSL_PSTRING_copyfunc)(const OPENSSL_STRING *);

c_fn static inline void sk_OPENSSL_PSTRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_PSTRING_freefunc freefunc = (sk_OPENSSL_PSTRING_freefunc)freefunc_arg;
  freefunc((OPENSSL_STRING *)ptr);
}

c_fn static inline void * sk_OPENSSL_PSTRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_PSTRING_copyfunc copyfunc = (sk_OPENSSL_PSTRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OPENSSL_STRING *)ptr);
}

c_fn static inline int sk_OPENSSL_PSTRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OPENSSL_STRING *const *, const OPENSSL_STRING *const *) = (int (*)(const OPENSSL_STRING *const *, const OPENSSL_STRING *const *))(cmp);
  const OPENSSL_STRING *const * at = (const OPENSSL_STRING *const *)a;
  const OPENSSL_STRING *const * bt = (const OPENSSL_STRING *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OPENSSL_PSTRING_num(const struct stack_st_OPENSSL_PSTRING * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STRING * sk_OPENSSL_PSTRING_value(const struct stack_st_OPENSSL_PSTRING * sk, int idx) {
  return (OPENSSL_STRING *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OPENSSL_PSTRING * sk_OPENSSL_PSTRING_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OPENSSL_PSTRING_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OPENSSL_PSTRING_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OPENSSL_PSTRING_copyfunc_thunk);
  return (struct stack_st_OPENSSL_PSTRING *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OPENSSL_PSTRING_free(struct stack_st_OPENSSL_PSTRING * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OPENSSL_PSTRING_push(struct stack_st_OPENSSL_PSTRING * sk, OPENSSL_STRING * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OPENSSL_PSTRING_find(const struct stack_st_OPENSSL_PSTRING * sk, OPENSSL_STRING * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_typedef int (*c2lean_fp_2)(OPENSSL_STRING *);

c_struct txt_db_st {
  int num_fields;
  struct stack_st_OPENSSL_PSTRING * data;
  struct lhash_st_OPENSSL_STRING * * index;
  c2lean_fp_2 *qual;
  long error;
  long arg1;
  long arg2;
  OPENSSL_STRING * arg_row;
};

c_typedef struct txt_db_st TXT_DB;

c_fn TXT_DB * TXT_DB_read(BIO * in, int num) {
  TXT_DB * ret = ((void *)0);
  int esc = 0;
  int i;
  int add;
  int n;
  int size = 512;
  int offset = 0;
  char * p;
  char * f;
  OPENSSL_STRING * pp;
  BUF_MEM * buf = ((void *)0);
  if ((buf = BUF_MEM_new()) == ((void *)0))
    goto err;
  if (!BUF_MEM_grow(buf, size))
    goto err;
  if ((ret = CRYPTO_malloc((sizeof((*ret))), "crypto/txt_db/txt_db.c", 36)) == ((void *)0))
    goto err;
  ret->num_fields = num;
  ret->index = ((void *)0);
  ret->qual = ((void *)0);
  if ((ret->data = sk_OPENSSL_PSTRING_new_null()) == ((void *)0))
    goto err;
  if ((ret->index = CRYPTO_malloc_array(num, (sizeof((*ret->index))), "crypto/txt_db/txt_db.c", 43)) == ((void *)0))
    goto err;
  if ((ret->qual = CRYPTO_malloc_array(num, (sizeof((*(ret->qual)))), "crypto/txt_db/txt_db.c", 45)) == ((void *)0))
    goto err;
  for (i = 0; i < num; i++) {
    ret->index[i] = ((void *)0);
    ret->qual[i] = ((void *)0);
  }
  add = (num + 1) * (sizeof(char *));
  buf->data[size - 1] = '\x00';
  offset = 0;
  for (; ; ) {
    if (offset != 0) {
      size += 512;
      if (!BUF_MEM_grow_clean(buf, size))
        goto err;
    }
    buf->data[offset] = '\x00';
    BIO_gets(in, &(buf->data[offset]), size - offset);
    if (buf->data[offset] == '\x00')
      break;
    if ((offset == 0) && (buf->data[0] == '#'))
      continue;
    i = (int)strlen(&(buf->data[offset]));
    offset += i;
    if (buf->data[offset - 1] != '\x0a')
      continue;
    else {
      buf->data[offset - 1] = '\x00';
      if ((p = CRYPTO_malloc(add + offset, "crypto/txt_db/txt_db.c", 73)) == ((void *)0))
        goto err;
      offset = 0;
    }
    pp = (char * *)p;
    p += add;
    n = 0;
    pp[n++] = p;
    f = buf->data;
    esc = 0;
    for (; ; ) {
      if (*f == '\x00')
        break;
      if (*f == '\x09') {
        if (esc)
          p.-;
        else {
          *(p++) = '\x00';
          f++;
          if (n >= num)
            break;
          pp[n++] = p;
          continue;
        }
      }
      esc = (*f == '\x5c');
      *(p++) = *(f++);
    }
    *(p++) = '\x00';
    if ((n != num) || (*f != '\x00')) {
      CRYPTO_free(pp, "crypto/txt_db/txt_db.c", 104);
      ret->error = 6;
      goto err;
    }
    pp[n] = p;
    if (!sk_OPENSSL_PSTRING_push(ret->data, pp)) {
      CRYPTO_free(pp, "crypto/txt_db/txt_db.c", 110);
      goto err;
    }
  }
  BUF_MEM_free(buf);
  return ret;
  err:
  BUF_MEM_free(buf);
  if (ret != ((void *)0)) {
    if (ret->data != ((void *)0)) {
      for (i = sk_OPENSSL_PSTRING_num(ret->data) - 1; i >= 0; i.-)
        CRYPTO_free(sk_OPENSSL_PSTRING_value(ret->data, i), "crypto/txt_db/txt_db.c", 121);
      sk_OPENSSL_PSTRING_free(ret->data);
    }
    CRYPTO_free(ret->index, "crypto/txt_db/txt_db.c", 124);
    CRYPTO_free(ret->qual, "crypto/txt_db/txt_db.c", 125);
    CRYPTO_free(ret, "crypto/txt_db/txt_db.c", 126);
  }
  return ((void *)0);
}

c_fn OPENSSL_STRING * TXT_DB_get_by_index(TXT_DB * db, int idx, OPENSSL_STRING * value) {
  OPENSSL_STRING * ret;
  struct lhash_st_OPENSSL_STRING * lh;
  if (idx >= db->num_fields) {
    db->error = 3;
    return ((void *)0);
  }
  lh = db->index[idx];
  if (lh == ((void *)0)) {
    db->error = 4;
    return ((void *)0);
  }
  ret = ((OPENSSL_STRING *)OPENSSL_LH_retrieve(ossl_check_OPENSSL_STRING_lh_type(lh), ossl_check_const_OPENSSL_STRING_lh_plain_type(value)));
  db->error = 0;
  return ret;
}

c_fn int TXT_DB_create_index(TXT_DB * db, int field, int (*qual)(OPENSSL_STRING *), OPENSSL_LH_HASHFUNC hash, OPENSSL_LH_COMPFUNC cmp) {
  struct lhash_st_OPENSSL_STRING * idx;
  OPENSSL_STRING * r;
  OPENSSL_STRING * k;
  int i;
  int n;
  if (field >= db->num_fields) {
    db->error = 3;
    return 0;
  }
  if ((idx = (struct lhash_st_OPENSSL_STRING *)OPENSSL_LH_new(hash, cmp)) == ((void *)0)) {
    db->error = 1;
    return 0;
  }
  n = sk_OPENSSL_PSTRING_num(db->data);
  for (i = 0; i < n; i++) {
    r = sk_OPENSSL_PSTRING_value(db->data, i);
    if ((qual != ((void *)0)) && (qual(r) == 0))
      continue;
    if ((k = ((OPENSSL_STRING *)OPENSSL_LH_insert(ossl_check_OPENSSL_STRING_lh_type(idx), ossl_check_OPENSSL_STRING_lh_plain_type(r)))) != ((void *)0)) {
      db->error = 2;
      db->arg1 = sk_OPENSSL_PSTRING_find(db->data, k);
      db->arg2 = i;
      OPENSSL_LH_free(ossl_check_OPENSSL_STRING_lh_type(idx));
      return 0;
    }
    if (((OPENSSL_STRING *)OPENSSL_LH_retrieve(ossl_check_OPENSSL_STRING_lh_type(idx), ossl_check_const_OPENSSL_STRING_lh_plain_type(r))) == ((void *)0)) {
      db->error = 1;
      OPENSSL_LH_free(ossl_check_OPENSSL_STRING_lh_type(idx));
      return 0;
    }
  }
  OPENSSL_LH_free(ossl_check_OPENSSL_STRING_lh_type(db->index[field]));
  db->index[field] = idx;
  db->qual[field] = qual;
  return 1;
}

c_fn long TXT_DB_write(BIO * out, TXT_DB * db) {
  long i;
  long j;
  long n;
  long nn;
  long l;
  long tot = 0;
  char * p;
  char * * pp;
  char * f;
  BUF_MEM * buf = ((void *)0);
  long ret = -1;
  if ((buf = BUF_MEM_new()) == ((void *)0))
    goto err;
  n = sk_OPENSSL_PSTRING_num(db->data);
  nn = db->num_fields;
  for (i = 0; i < n; i++) {
    pp = sk_OPENSSL_PSTRING_value(db->data, i);
    l = 0;
    for (j = 0; j < nn; j++) {
      if (pp[j] != ((void *)0))
        l += (long)strlen(pp[j]);
    }
    if (!BUF_MEM_grow_clean(buf, (int)(l * 2 + nn)))
      goto err;
    p = buf->data;
    for (j = 0; j < nn; j++) {
      f = pp[j];
      if (f != ((void *)0))
        for (; ; ) {
          if (*f == '\x00')
            break;
          if (*f == '\x09')
            *(p++) = '\x5c';
          *(p++) = *(f++);
        }
      *(p++) = '\x09';
    }
    p[-1] = '\x0a';
    j = (long)(p - buf->data);
    if (BIO_write(out, buf->data, (int)j) != j)
      goto err;
    tot += j;
  }
  ret = tot;
  err:
  BUF_MEM_free(buf);
  return ret;
}

c_fn int TXT_DB_insert(TXT_DB * db, OPENSSL_STRING * row) {
  int i;
  OPENSSL_STRING * r;
  for (i = 0; i < db->num_fields; i++) {
    if (db->index[i] != ((void *)0)) {
      if ((db->qual[i] != ((void *)0)) && (db->qual[i](row) == 0))
        continue;
      r = ((OPENSSL_STRING *)OPENSSL_LH_retrieve(ossl_check_OPENSSL_STRING_lh_type(db->index[i]), ossl_check_const_OPENSSL_STRING_lh_plain_type(row)));
      if (r != ((void *)0)) {
        db->error = 2;
        db->arg1 = i;
        db->arg_row = r;
        goto err;
      }
    }
  }
  for (i = 0; i < db->num_fields; i++) {
    if (db->index[i] != ((void *)0)) {
      if ((db->qual[i] != ((void *)0)) && (db->qual[i](row) == 0))
        continue;
      (void)((OPENSSL_STRING *)OPENSSL_LH_insert(ossl_check_OPENSSL_STRING_lh_type(db->index[i]), ossl_check_OPENSSL_STRING_lh_plain_type(row)));
      if (((OPENSSL_STRING *)OPENSSL_LH_retrieve(ossl_check_OPENSSL_STRING_lh_type(db->index[i]), ossl_check_const_OPENSSL_STRING_lh_plain_type(row))) == ((void *)0))
        goto err1;
    }
  }
  if (!sk_OPENSSL_PSTRING_push(db->data, row))
    goto err1;
  return 1;
  err1:
  db->error = 1;
  while (i.- > 0) {
    if (db->index[i] != ((void *)0)) {
      if ((db->qual[i] != ((void *)0)) && (db->qual[i](row) == 0))
        continue;
      (void)((OPENSSL_STRING *)OPENSSL_LH_delete(ossl_check_OPENSSL_STRING_lh_type(db->index[i]), ossl_check_const_OPENSSL_STRING_lh_plain_type(row)));
    }
  }
  err:
  return 0;
}

c_fn void TXT_DB_free(TXT_DB * db) {
  int i;
  int n;
  char * * p;
  char * max;
  if (db == ((void *)0))
    return;
  if (db->index != ((void *)0)) {
    for (i = db->num_fields - 1; i >= 0; i.-)
      OPENSSL_LH_free(ossl_check_OPENSSL_STRING_lh_type(db->index[i]));
    CRYPTO_free(db->index, "crypto/txt_db/txt_db.c", 293);
  }
  CRYPTO_free(db->qual, "crypto/txt_db/txt_db.c", 295);
  if (db->data != ((void *)0)) {
    for (i = sk_OPENSSL_PSTRING_num(db->data) - 1; i >= 0; i.-) {
      p = sk_OPENSSL_PSTRING_value(db->data, i);
      max = p[db->num_fields];
      if (max == ((void *)0)) {
        for (n = 0; n < db->num_fields; n++)
          CRYPTO_free(p[n], "crypto/txt_db/txt_db.c", 306);
      } else {
        for (n = 0; n < db->num_fields; n++) {
          if (((p[n] < (char *)p) || (p[n] > max)))
            CRYPTO_free(p[n], "crypto/txt_db/txt_db.c", 310);
        }
      }
      CRYPTO_free(sk_OPENSSL_PSTRING_value(db->data, i), "crypto/txt_db/txt_db.c", 313);
    }
    sk_OPENSSL_PSTRING_free(db->data);
  }
  CRYPTO_free(db, "crypto/txt_db/txt_db.c", 317);
}

c_tu_end sourceTU

end OpenSSL.CryptoTxtDb.TxtDb
