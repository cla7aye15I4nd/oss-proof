import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnUtl

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_utl.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_fn int ossl_asn1_get_choice_selector(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  int * sel = (void *)(((char *)*pval) + it->utype);
  return *sel;
}

c_fn int ossl_asn1_get_choice_selector_const(const ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  int * sel = (void *)(((char *)*pval) + it->utype);
  return *sel;
}

c_fn int ossl_asn1_set_choice_selector(ASN1_VALUE * * pval, int value, const ASN1_ITEM * it) {
  int * sel;
  int ret;
  sel = (void *)(((char *)*pval) + it->utype);
  ret = *sel;
  *sel = value;
  return ret;
}

c_fn int ossl_asn1_do_lock(ASN1_VALUE * * pval, int op, const ASN1_ITEM * it) {
  const ASN1_AUX * aux;
  CRYPTO_RWLOCK * * lock;
  CRYPTO_REF_COUNT * refcnt;
  int ret = -1;
  if ((it->itype != 1) && (it->itype != 6))
    return 0;
  aux = it->funcs;
  if (aux == ((void *)0) || (aux->flags & 1) == 0)
    return 0;
  lock = (void *)(((char *)*pval) + aux->ref_lock);
  refcnt = (void *)(((char *)*pval) + aux->ref_offset);
  switch (op) {
  case 0:
    if (!CRYPTO_NEW_REF(refcnt, 1))
      return -1;
  *lock = CRYPTO_THREAD_lock_new();
  if (*lock == ((void *)0)) {
    CRYPTO_FREE_REF(refcnt);
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_utl.c", 91, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  ret = 1;
  break;
  case 1:
    if (!CRYPTO_UP_REF(refcnt, &ret))
      return -1;
  break;
  case -1:
    if (!CRYPTO_DOWN_REF(refcnt, &ret))
      return -1;
  ((void)0);
  ;
  ;
  if (ret == 0) {
    CRYPTO_THREAD_lock_free(*lock);
    *lock = ((void *)0);
    CRYPTO_FREE_REF(refcnt);
  }
  break;
  }
  return ret;
}

c_fn static ASN1_ENCODING * asn1_get_enc_ptr(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  const ASN1_AUX * aux;
  if (pval == ((void *)0) || *pval == ((void *)0))
    return ((void *)0);
  aux = it->funcs;
  if (aux == ((void *)0) || (aux->flags & 2) == 0)
    return ((void *)0);
  return (void *)(((char *)*pval) + aux->enc_offset);
}

c_fn static const ASN1_ENCODING * asn1_get_const_enc_ptr(const ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  const ASN1_AUX * aux;
  if (pval == ((void *)0) || *pval == ((void *)0))
    return ((void *)0);
  aux = it->funcs;
  if (aux == ((void *)0) || (aux->flags & 2) == 0)
    return ((void *)0);
  return (void *)(((char *)*pval) + aux->enc_offset);
}

c_fn void ossl_asn1_enc_init(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  ASN1_ENCODING * enc = asn1_get_enc_ptr(pval, it);
  if (enc != ((void *)0)) {
    enc->enc = ((void *)0);
    enc->len = 0;
    enc->modified = 1;
  }
}

c_fn void ossl_asn1_enc_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  ASN1_ENCODING * enc = asn1_get_enc_ptr(pval, it);
  if (enc != ((void *)0)) {
    CRYPTO_free(enc->enc, "crypto/asn1/tasn_utl.c", 157);
    enc->enc = ((void *)0);
    enc->len = 0;
    enc->modified = 1;
  }
}

c_fn int ossl_asn1_enc_save(ASN1_VALUE * * pval, const unsigned char * in, long inlen, const ASN1_ITEM * it) {
  ASN1_ENCODING * enc = asn1_get_enc_ptr(pval, it);
  if (enc == ((void *)0))
    return 1;
  CRYPTO_free(enc->enc, "crypto/asn1/tasn_utl.c", 173);
  enc->enc = ((void *)0);
  enc->len = 0;
  enc->modified = 1;
  if (inlen <= 0)
    return 0;
  if ((enc->enc = CRYPTO_malloc(inlen, "crypto/asn1/tasn_utl.c", 180)) == ((void *)0))
    return 0;
  memcpy(enc->enc, in, inlen);
  enc->len = inlen;
  enc->modified = 0;
  return 1;
}

c_fn int ossl_asn1_enc_restore(int * len, unsigned char * * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  const ASN1_ENCODING * enc = asn1_get_const_enc_ptr(pval, it);
  if (enc == ((void *)0) || enc->modified)
    return 0;
  if (out) {
    memcpy(*out, enc->enc, enc->len);
    *out += enc->len;
  }
  if (len != ((void *)0))
    *len = enc->len;
  return 1;
}

c_fn ASN1_VALUE * * ossl_asn1_get_field_ptr(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt) {
  ASN1_VALUE * * pvaltmp = (void *)(((char *)*pval) + tt->offset);
  return pvaltmp;
}

c_fn const ASN1_VALUE * * ossl_asn1_get_const_field_ptr(const ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt) {
  return (void *)(((char *)*pval) + tt->offset);
}

c_fn const ASN1_TEMPLATE * ossl_asn1_do_adb(const ASN1_VALUE * val, const ASN1_TEMPLATE * tt, int nullerr) {
  const ASN1_ADB * adb;
  const ASN1_ADB_TABLE * atbl;
  long selector;
  const ASN1_VALUE * * sfld;
  int i;
  if ((tt->flags & (3 << 8)) == 0)
    return tt;
  adb = ((const ASN1_ADB *)((tt->item)()));
  sfld = (void *)(((char *)val) + adb->offset);
  if (*sfld == ((void *)0)) {
    if (adb->null_tt == ((void *)0))
      goto err;
    return adb->null_tt;
  }
  if ((tt->flags & (1 << 8)) != 0)
    selector = OBJ_obj2nid((ASN1_OBJECT *)*sfld);
  else
    selector = ASN1_INTEGER_get((ASN1_INTEGER *)*sfld);
  if (adb->adb_cb != ((void *)0) && adb->adb_cb(&selector) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_utl.c", 266, __func__), ERR_set_error)((13), (164), ((void *)0));
    return ((void *)0);
  }
  for (atbl = adb->tbl, i = 0; i < adb->tblcount; i++, atbl++)
    if (atbl->value == selector)
      return &atbl->tt;
  if (!adb->default_tt)
    goto err;
  return adb->default_tt;
  err:
  if (nullerr)
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_utl.c", 291, __func__), ERR_set_error)((13), (164), ((void *)0));
  return ((void *)0);
}

c_fn int ossl_asn1_call_aux_cb(const ASN1_AUX * aux, int operation, const ASN1_VALUE * * in, const ASN1_ITEM * it, void * exarg) {
  if (aux == ((void *)0))
    return 1;
  if ((aux->flags & 8) != 0) {
    if (aux->asn1_const_cb != ((void *)0))
      return aux->asn1_const_cb(operation, in, it, exarg);
  } else
    if (aux->asn1_cb != ((void *)0)) {
      return aux->asn1_cb(operation, (ASN1_VALUE * *)in, it, exarg);
    }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnUtl
