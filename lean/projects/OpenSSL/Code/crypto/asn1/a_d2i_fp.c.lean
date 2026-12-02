import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AD2iFp

open C99

c_tu_begin sourceTU "crypto/asn1/a_d2i_fp.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_typedef __uint32_t uint32_t;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto void * ASN1_item_d2i_fp_ex(const ASN1_ITEM * it, FILE * in, void * x, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_d2i_bio(void * (*xnew)(void), d2i_of_void * d2i, BIO * in, void * * x);

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb);

c_fn void * ASN1_d2i_fp(void * (*xnew)(void), d2i_of_void * d2i, FILE * in, void * * x) {
  BIO * b;
  void * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 28, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(in));
  ret = ASN1_d2i_bio(xnew, d2i, b, x);
  BIO_free(b);
  return ret;
}

c_fn void * ASN1_d2i_bio(void * (*xnew)(void), d2i_of_void * d2i, BIO * in, void * * x) {
  BUF_MEM * b = ((void *)0);
  const unsigned char * p;
  void * ret = ((void *)0);
  int len;
  len = asn1_d2i_read_bio(in, &b);
  if (len < 0)
    goto err;
  p = (unsigned char *)b->data;
  ret = d2i(x, &p, len);
  err:
  BUF_MEM_free(b);
  return ret;
}

c_fn void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * x, OSSL_LIB_CTX * libctx, const char * propq) {
  BUF_MEM * b = ((void *)0);
  const unsigned char * p;
  void * ret = ((void *)0);
  int len;
  if (in == ((void *)0))
    return ((void *)0);
  len = asn1_d2i_read_bio(in, &b);
  if (len < 0)
    goto err;
  p = (const unsigned char *)b->data;
  ret = ASN1_item_d2i_ex(x, &p, len, it, libctx, propq);
  err:
  BUF_MEM_free(b);
  return ret;
}

c_fn void * ASN1_item_d2i_bio(const ASN1_ITEM * it, BIO * in, void * x) {
  return ASN1_item_d2i_bio_ex(it, in, x, ((void *)0), ((void *)0));
}

c_fn void * ASN1_item_d2i_fp_ex(const ASN1_ITEM * it, FILE * in, void * x, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  void * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 92, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(in));
  ret = ASN1_item_d2i_bio_ex(it, b, x, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn void * ASN1_item_d2i_fp(const ASN1_ITEM * it, FILE * in, void * x) {
  return ASN1_item_d2i_fp_ex(it, in, x, ((void *)0), ((void *)0));
}

c_fn int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb) {
  BUF_MEM * b;
  unsigned char * p;
  size_t want = 2;
  uint32_t eos = 0;
  size_t off = 0;
  size_t len = 0;
  size_t diff;
  const unsigned char * q;
  long slen;
  int inf;
  int tag;
  int xclass;
  b = BUF_MEM_new();
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 125, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    return -1;
  }
  ERR_set_mark();
  for (; ; ) {
    diff = len - off;
    if (want >= diff) {
      int i;
      want -= diff;
      if (len + want < len || !BUF_MEM_grow_clean(b, len + want)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 138, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
        goto err;
      }
      i = BIO_read(in, &(b->data[len]), (int)want);
      if (i <= 0) {
        if (i < 0 || diff != 0 || eos != 0)
          (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 155, __func__), ERR_set_error)((13), (142), ((void *)0));
        goto err;
      }
      if (i > 0) {
        if (len + i < len) {
          (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 161, __func__), ERR_set_error)((13), (155), ((void *)0));
          goto err;
        }
        len += i;
        if ((size_t)i < want)
          continue;
      }
    }
    p = (unsigned char *)&(b->data[off]);
    q = p;
    diff = len - off;
    if (diff < 2) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 177, __func__), ERR_set_error)((13), (142), ((void *)0));
      goto err;
    }
    diff.-;
    if ((*(q++) & 31) == 31) {
      unsigned int i = 0;
      do {
        if (i > 4) {
          (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 188, __func__), ERR_set_error)((13), (123), ((void *)0));
          goto err;
        }
        ++i;
        diff.-;
      } while (diff > 0 && *(q++) & 128);
      if (diff == 0) {
        want = q - p + 2;
        if (*q & 128) {
          want++;
        }
        continue;
      }
    }
    diff.-;
    if (*q & 128) {
      unsigned int i = *q & 127;
      if (i > (sizeof(long))) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 214, __func__), ERR_set_error)((13), (155), ((void *)0));
        goto err;
      }
      if (i > diff) {
        want = q - p + i + 1;
        continue;
      }
    }
    q = p;
    diff = len - off;
    inf = ASN1_get_object(&q, &slen, &tag, &xclass, (int)diff);
    if (inf & 128) {
      unsigned long e;
      e = ERR_GET_REASON(ERR_peek_last_error());
      if (e != 155)
        goto err;
      ERR_pop_to_mark();
      ERR_set_mark();
    }
    off += q - p;
    if (inf & 1) {
      if (eos == (4294967295U)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 244, __func__), ERR_set_error)((13), (123), ((void *)0));
        goto err;
      }
      eos++;
      want = 2;
    } else
      if (eos && (slen == 0) && (tag == 0)) {
        eos.-;
        if (eos == 0)
          break;
        else
          want = 2;
      } else {
        want = slen;
        if (want > (len - off)) {
          size_t chunk_max = (16 * 1024);
          want -= (len - off);
          if (want > 2147483647 || len + want < len) {
            (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 264, __func__), ERR_set_error)((13), (155), ((void *)0));
            goto err;
          }
          while (want > 0) {
            size_t chunk = want > chunk_max ? chunk_max : want;
            int i;
            if (!BUF_MEM_grow_clean(b, len + chunk)) {
              (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 278, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
              goto err;
            }
            want -= chunk;
            while (chunk > 0) {
              i = BIO_read(in, &(b->data[len]), (int)chunk);
              if (i <= 0) {
                (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 285, __func__), ERR_set_error)((13), (142), ((void *)0));
                goto err;
              }
              len += i;
              chunk -= i;
            }
            if (chunk_max < 2147483647 / 2)
              chunk_max *= 2;
          }
        }
        if (off + slen < off) {
          (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 300, __func__), ERR_set_error)((13), (155), ((void *)0));
          goto err;
        }
        off += slen;
        if (eos == 0) {
          break;
        } else
          want = 2;
      }
  }
  if (off > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_d2i_fp.c", 312, __func__), ERR_set_error)((13), (155), ((void *)0));
    goto err;
  }
  *pb = b;
  ERR_clear_last_mark();
  return (int)off;
  err:
  ERR_clear_last_mark();
  BUF_MEM_free(b);
  return -1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AD2iFp
