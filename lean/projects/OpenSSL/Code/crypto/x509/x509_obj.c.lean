import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Obj

open C99

c_tu_begin sourceTU "crypto/x509/x509_obj.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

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

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto size_t ossl_to_hex(char * buf, uint8_t n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_ENTRY_sk_type(const struct stack_st_X509_NAME_ENTRY * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_fn char * X509_NAME_oneline(const X509_NAME * a, char * buf, int len) {
  const X509_NAME_ENTRY * ne;
  int i;
  int n;
  int lold;
  int l;
  int l1;
  int l2;
  int num;
  int j;
  int type;
  int prev_set = -1;
  const char * s;
  char * p;
  unsigned char * q;
  BUF_MEM * b = ((void *)0);
  int gs_doit[4];
  char tmp_buf[80];
  if (buf == ((void *)0)) {
    if ((b = BUF_MEM_new()) == ((void *)0))
      goto buferr;
    if (!BUF_MEM_grow(b, 200))
      goto buferr;
    b->data[0] = '\x00';
    len = 200;
  } else
    if (len == 0) {
      return ((void *)0);
    }
  if (a == ((void *)0)) {
    if (b) {
      buf = b->data;
      CRYPTO_free(b, "crypto/x509/x509_obj.c", 54);
    }
    strncpy(buf, "NO X509_NAME", len);
    buf[len - 1] = '\x00';
    return buf;
  }
  len.-;
  l = 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries)); i++) {
    ne = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries), (i)));
    n = OBJ_obj2nid(ne->object);
    if ((n == 0) || ((s = OBJ_nid2sn(n)) == ((void *)0))) {
      i2t_ASN1_OBJECT(tmp_buf, (sizeof((tmp_buf))), ne->object);
      s = tmp_buf;
    }
    l1 = (int)strlen(s);
    type = ne->value->type;
    num = ne->value->length;
    if (num > (1024 * 1024)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_obj.c", 75, __func__), ERR_set_error)((11), (134), ((void *)0));
      goto end;
    }
    q = ne->value->data;
    if ((type == 27) && ((num % 4) == 0)) {
      gs_doit[0] = gs_doit[1] = gs_doit[2] = gs_doit[3] = 0;
      for (j = 0; j < num; j++)
        if (q[j] != 0)
          gs_doit[j & 3] = 1;
      if (gs_doit[0] | gs_doit[1] | gs_doit[2])
        gs_doit[0] = gs_doit[1] = gs_doit[2] = gs_doit[3] = 1;
      else {
        gs_doit[0] = gs_doit[1] = gs_doit[2] = 0;
        gs_doit[3] = 1;
      }
    } else
      gs_doit[0] = gs_doit[1] = gs_doit[2] = gs_doit[3] = 1;
    for (l2 = j = 0; j < num; j++) {
      if (!gs_doit[j & 3])
        continue;
      l2++;
      if (q[j] == '/' || q[j] == '+')
        l2++;
      else
        if (((q[j]) < (' ')) || ((q[j]) > ('~')))
          l2 += 3;
    }
    lold = l;
    l += 1 + l1 + 1 + l2;
    if (l > (1024 * 1024)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_obj.c", 116, __func__), ERR_set_error)((11), (134), ((void *)0));
      goto end;
    }
    if (b != ((void *)0)) {
      if (!BUF_MEM_grow(b, l + 1))
        goto buferr;
      p = &(b->data[lold]);
    } else
      if (l > len) {
        break;
      } else
        p = &(buf[lold]);
    *(p++) = prev_set == ne->set ? '+' : '/';
    memcpy(p, s, (unsigned int)l1);
    p += l1;
    *(p++) = '=';
    q = ne->value->data;
    for (j = 0; j < num; j++) {
      if (!gs_doit[j & 3])
        continue;
      n = q[j];
      if ((n < ' ') || (n > '~')) {
        *(p++) = '\x5c';
        *(p++) = 'x';
        p += ossl_to_hex(p, n);
      } else {
        if (n == '/' || n == '+')
          *(p++) = '\x5c';
        *(p++) = n;
      }
    }
    *p = '\x00';
    prev_set = ne->set;
  }
  if (b != ((void *)0)) {
    p = b->data;
    CRYPTO_free(b, "crypto/x509/x509_obj.c", 168);
  } else
    p = buf;
  if (i == 0)
    *p = '\x00';
  return p;
  buferr:
  (ERR_new(), ERR_set_debug("crypto/x509/x509_obj.c", 175, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
  end:
  BUF_MEM_free(b);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Obj
