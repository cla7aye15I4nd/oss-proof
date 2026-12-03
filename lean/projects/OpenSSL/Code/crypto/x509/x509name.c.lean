import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509name

open C99

c_tu_begin sourceTU "crypto/x509/x509name.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int ASN1_PRINTABLE_type(const unsigned char * s, int max);

c_proto ASN1_STRING * ASN1_STRING_set_by_NID(ASN1_STRING * * out, const unsigned char * in, int inlen, int inform, int nid);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME_ENTRY * ossl_check_X509_NAME_ENTRY_type(X509_NAME_ENTRY * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_ENTRY_sk_type(const struct stack_st_X509_NAME_ENTRY * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_ENTRY_sk_type(struct stack_st_X509_NAME_ENTRY * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern X509_NAME_ENTRY * X509_NAME_ENTRY_dup(const X509_NAME_ENTRY * a);

c_proto extern X509_NAME_ENTRY * X509_NAME_ENTRY_new(void);

c_proto extern void X509_NAME_ENTRY_free(X509_NAME_ENTRY * a);

c_proto extern int X509_NAME_get_text_by_OBJ(const X509_NAME * name, const ASN1_OBJECT * obj, char * buf, int len);

c_proto int X509_NAME_get_index_by_OBJ(const X509_NAME * name, const ASN1_OBJECT * obj, int lastpos);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto int X509_NAME_add_entry(X509_NAME * name, const X509_NAME_ENTRY * ne, int loc, int set);

c_proto X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_txt(X509_NAME_ENTRY * * ne, const char * field, int type, const unsigned char * bytes, int len);

c_proto X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_NID(X509_NAME_ENTRY * * ne, int nid, int type, const unsigned char * bytes, int len);

c_proto X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_OBJ(X509_NAME_ENTRY * * ne, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto int X509_NAME_ENTRY_set_object(X509_NAME_ENTRY * ne, const ASN1_OBJECT * obj);

c_proto int X509_NAME_ENTRY_set_data(X509_NAME_ENTRY * ne, int type, const unsigned char * bytes, int len);

c_proto const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_struct X509_name_entry_st {
  ASN1_OBJECT * object;
  ASN1_STRING * value;
  int set;
  int size;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_fn int X509_NAME_get_text_by_NID(const X509_NAME * name, int nid, char * buf, int len) {
  ASN1_OBJECT * obj;
  obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0))
    return -1;
  return X509_NAME_get_text_by_OBJ(name, obj, buf, len);
}

c_fn int X509_NAME_get_text_by_OBJ(const X509_NAME * name, const ASN1_OBJECT * obj, char * buf, int len) {
  int i;
  const ASN1_STRING * data;
  i = X509_NAME_get_index_by_OBJ(name, obj, -1);
  if (i < 0)
    return -1;
  data = X509_NAME_ENTRY_get_data(X509_NAME_get_entry(name, i));
  if (buf == ((void *)0))
    return data->length;
  if (len <= 0)
    return 0;
  i = (data->length > (len - 1)) ? (len - 1) : data->length;
  if (i > 0)
    memcpy(buf, data->data, i);
  buf[i] = '\x00';
  return i;
}

c_fn int X509_NAME_entry_count(const X509_NAME * name) {
  int ret;
  if (name == ((void *)0))
    return 0;
  ret = OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(name->entries));
  return ret > 0 ? ret : 0;
}

c_fn int X509_NAME_get_index_by_NID(const X509_NAME * name, int nid, int lastpos) {
  ASN1_OBJECT * obj;
  obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0))
    return -2;
  return X509_NAME_get_index_by_OBJ(name, obj, lastpos);
}

c_fn int X509_NAME_get_index_by_OBJ(const X509_NAME * name, const ASN1_OBJECT * obj, int lastpos) {
  int n;
  X509_NAME_ENTRY * ne;
  struct stack_st_X509_NAME_ENTRY * sk;
  if (name == ((void *)0))
    return -1;
  if (lastpos < 0)
    lastpos = -1;
  sk = name->entries;
  n = OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(sk));
  if (lastpos >= n)
    return -1;
  for (lastpos++; lastpos < n; lastpos++) {
    ne = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (lastpos)));
    if (OBJ_cmp(ne->object, obj) == 0)
      return lastpos;
  }
  return -1;
}

c_fn const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc) {
  if (name == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(name->entries)) <= loc || loc < 0)
    return ((void *)0);
  return ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(name->entries), (loc)));
}

c_fn X509_NAME_ENTRY * X509_NAME_delete_entry(X509_NAME * name, int loc) {
  X509_NAME_ENTRY * ret;
  int i;
  int n;
  int set_prev;
  int set_next;
  struct stack_st_X509_NAME_ENTRY * sk;
  if (name == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(name->entries)) <= loc || loc < 0)
    return ((void *)0);
  sk = name->entries;
  ret = ((X509_NAME_ENTRY *)OPENSSL_sk_delete(ossl_check_X509_NAME_ENTRY_sk_type(sk), (loc)));
  n = OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(sk));
  name->modified = 1;
  if (loc == n)
    return ret;
  if (loc != 0)
    set_prev = (((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (loc - 1))))->set;
  else
    set_prev = ret->set - 1;
  set_next = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (loc)))->set;
  if (set_prev + 1 < set_next)
    for (i = loc; i < n; i++)
      ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (i)))->set.-;
  return ret;
}

c_fn int X509_NAME_add_entry_by_OBJ(X509_NAME * name, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len, int loc, int set) {
  X509_NAME_ENTRY * ne;
  int ret;
  ne = X509_NAME_ENTRY_create_by_OBJ(((void *)0), obj, type, bytes, len);
  if (!ne)
    return 0;
  ret = X509_NAME_add_entry(name, ne, loc, set);
  X509_NAME_ENTRY_free(ne);
  return ret;
}

c_fn int X509_NAME_add_entry_by_NID(X509_NAME * name, int nid, int type, const unsigned char * bytes, int len, int loc, int set) {
  X509_NAME_ENTRY * ne;
  int ret;
  ne = X509_NAME_ENTRY_create_by_NID(((void *)0), nid, type, bytes, len);
  if (!ne)
    return 0;
  ret = X509_NAME_add_entry(name, ne, loc, set);
  X509_NAME_ENTRY_free(ne);
  return ret;
}

c_fn int X509_NAME_add_entry_by_txt(X509_NAME * name, const char * field, int type, const unsigned char * bytes, int len, int loc, int set) {
  X509_NAME_ENTRY * ne;
  int ret;
  ne = X509_NAME_ENTRY_create_by_txt(((void *)0), field, type, bytes, len);
  if (!ne)
    return 0;
  ret = X509_NAME_add_entry(name, ne, loc, set);
  X509_NAME_ENTRY_free(ne);
  return ret;
}

c_fn int X509_NAME_add_entry(X509_NAME * name, const X509_NAME_ENTRY * ne, int loc, int set) {
  X509_NAME_ENTRY * new_name = ((void *)0);
  int n;
  int i;
  int inc;
  struct stack_st_X509_NAME_ENTRY * sk;
  if (name == ((void *)0))
    return 0;
  sk = name->entries;
  n = OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(sk));
  if (loc > n)
    loc = n;
  else
    if (loc < 0)
      loc = n;
  inc = (set == 0);
  name->modified = 1;
  if (set == -1) {
    if (loc == 0) {
      set = 0;
      inc = 1;
    } else {
      set = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (loc - 1)))->set;
    }
  } else {
    if (loc >= n) {
      if (loc != 0)
        set = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (loc - 1)))->set + 1;
      else
        set = 0;
    } else
      set = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (loc)))->set;
  }
  if ((new_name = X509_NAME_ENTRY_dup(ne)) == ((void *)0))
    goto err;
  new_name->set = set;
  if (!OPENSSL_sk_insert(ossl_check_X509_NAME_ENTRY_sk_type(sk), ossl_check_X509_NAME_ENTRY_type(new_name), (loc))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509name.c", 237, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (inc) {
    n = OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(sk));
    for (i = loc + 1; i < n; i++)
      ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(sk), (i)))->set += 1;
  }
  return 1;
  err:
  X509_NAME_ENTRY_free(new_name);
  return 0;
}

c_fn X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_txt(X509_NAME_ENTRY * * ne, const char * field, int type, const unsigned char * bytes, int len) {
  ASN1_OBJECT * obj;
  X509_NAME_ENTRY * nentry;
  obj = OBJ_txt2obj(field, 0);
  if (obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509name.c", 261, __func__), ERR_set_error)(11, 119, "name=%s", field);
    return ((void *)0);
  }
  nentry = X509_NAME_ENTRY_create_by_OBJ(ne, obj, type, bytes, len);
  ASN1_OBJECT_free(obj);
  return nentry;
}

c_fn X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_NID(X509_NAME_ENTRY * * ne, int nid, int type, const unsigned char * bytes, int len) {
  ASN1_OBJECT * obj;
  X509_NAME_ENTRY * nentry;
  obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509name.c", 280, __func__), ERR_set_error)((11), (109), ((void *)0));
    return ((void *)0);
  }
  nentry = X509_NAME_ENTRY_create_by_OBJ(ne, obj, type, bytes, len);
  ASN1_OBJECT_free(obj);
  return nentry;
}

c_fn X509_NAME_ENTRY * X509_NAME_ENTRY_create_by_OBJ(X509_NAME_ENTRY * * ne, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  X509_NAME_ENTRY * ret;
  if ((ne == ((void *)0)) || (*ne == ((void *)0))) {
    if ((ret = X509_NAME_ENTRY_new()) == ((void *)0))
      return ((void *)0);
  } else
    ret = *ne;
  if (!X509_NAME_ENTRY_set_object(ret, obj))
    goto err;
  if (!X509_NAME_ENTRY_set_data(ret, type, bytes, len))
    goto err;
  if ((ne != ((void *)0)) && (*ne == ((void *)0)))
    *ne = ret;
  return ret;
  err:
  if ((ne == ((void *)0)) || (ret != *ne))
    X509_NAME_ENTRY_free(ret);
  return ((void *)0);
}

c_fn int X509_NAME_ENTRY_set_object(X509_NAME_ENTRY * ne, const ASN1_OBJECT * obj) {
  ASN1_OBJECT * new_obj;
  if ((ne == ((void *)0)) || (obj == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509name.c", 320, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((new_obj = OBJ_dup(obj)) == ((void *)0))
    return 0;
  ASN1_OBJECT_free(ne->object);
  ne->object = new_obj;
  return 1;
}

c_fn int X509_NAME_ENTRY_set_data(X509_NAME_ENTRY * ne, int type, const unsigned char * bytes, int len) {
  int i;
  if ((ne == ((void *)0)) || ((bytes == ((void *)0)) && (len != 0)))
    return 0;
  if ((type > 0) && (type & 4096))
    return ASN1_STRING_set_by_NID(&ne->value, bytes, len, type, OBJ_obj2nid(ne->object)) ? 1 : 0;
  if (len < -1)
    return 0;
  if (len == -1)
    i = ossl_asn1_string_set1_string(ne->value, (const char *)bytes);
  else
    i = ossl_asn1_string_set1_data(ne->value, bytes, (size_t)len);
  if (!i)
    return 0;
  if (type != -1) {
    if (type == -2)
      ne->value->type = ASN1_PRINTABLE_type(bytes, len);
    else
      ne->value->type = type;
  }
  return 1;
}

c_fn const ASN1_OBJECT * X509_NAME_ENTRY_get_object(const X509_NAME_ENTRY * ne) {
  if (ne == ((void *)0))
    return ((void *)0);
  return ne->object;
}

c_fn const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne) {
  if (ne == ((void *)0))
    return ((void *)0);
  return ne->value;
}

c_fn int X509_NAME_ENTRY_set(const X509_NAME_ENTRY * ne) {
  return ne->set;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509name
