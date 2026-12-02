import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EckPrn

open C99

c_tu_begin sourceTU "crypto/ec/eck_prn.c"


c_typedef unsigned long size_t;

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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto BIGNUM * BN_new(void);

c_proto void BN_free(BIGNUM * a);

c_proto int ASN1_bn_print(BIO * bp, const char * number, const BIGNUM * num, unsigned char * buf, int off);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * OBJ_nid2sn(int n);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * arg0);

c_proto unsigned char * EC_GROUP_get0_seed(const EC_GROUP * x);

c_proto size_t EC_GROUP_get_seed_len(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto const char * EC_curve_nid2nist(int nid);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto int EC_GROUP_get_basis_type(const EC_GROUP * arg0);

c_proto extern int ECPKParameters_print(BIO * bp, const EC_GROUP * x, int off);

c_proto extern int ECParameters_print(BIO * bp, const EC_KEY * key);

c_proto extern int EC_KEY_print(BIO * bp, const EC_KEY * key, int off);

c_fn int ECPKParameters_print_fp(FILE * fp, const EC_GROUP * x, int off) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/eck_prn.c", 27, __func__), ERR_set_error)((16), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = ECPKParameters_print(b, x, off);
  BIO_free(b);
  return ret;
}

c_fn int EC_KEY_print_fp(FILE * fp, const EC_KEY * x, int off) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/eck_prn.c", 42, __func__), ERR_set_error)((16), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = EC_KEY_print(b, x, off);
  BIO_free(b);
  return ret;
}

c_fn int ECParameters_print_fp(FILE * fp, const EC_KEY * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/eck_prn.c", 57, __func__), ERR_set_error)((16), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = ECParameters_print(b, x);
  BIO_free(b);
  return ret;
}

c_proto static int print_bin(BIO * fp, const char * str, const unsigned char * num, size_t len, int off);

c_fn int ECPKParameters_print(BIO * bp, const EC_GROUP * x, int off) {
  int ret = 0;
  int reason = (32 | (2 << 18L));
  BN_CTX * ctx = ((void *)0);
  const EC_POINT * point = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  unsigned char * gen_buf = ((void *)0);
  const BIGNUM * order = ((void *)0);
  const BIGNUM * cofactor = ((void *)0);
  const unsigned char * seed;
  size_t seed_len = 0;
  size_t gen_buf_len = 0;
  static const char * gen_compressed = "Generator (compressed):";
  static const char * gen_uncompressed = "Generator (uncompressed):";
  static const char * gen_hybrid = "Generator (hybrid):";
  if (!x) {
    reason = (258 | ((1 << 18L) | (2 << 18L)));
    goto err;
  }
  ctx = BN_CTX_new();
  if (ctx == ((void *)0)) {
    reason = (3 | (2 << 18L));
    goto err;
  }
  if (EC_GROUP_get_asn1_flag(x)) {
    int nid;
    const char * nname;
    if (!BIO_indent(bp, off, 128))
      goto err;
    nid = EC_GROUP_get_curve_name(x);
    if (nid == 0)
      goto err;
    if (BIO_printf(bp, "ASN1 OID: %s", OBJ_nid2sn(nid)) <= 0)
      goto err;
    if (BIO_printf(bp, "\x0a") <= 0)
      goto err;
    nname = EC_curve_nid2nist(nid);
    if (nname) {
      if (!BIO_indent(bp, off, 128))
        goto err;
      if (BIO_printf(bp, "NIST CURVE: %s\x0a", nname) <= 0)
        goto err;
    }
  } else {
    const char * form_str;
    int is_char_two = 0;
    point_conversion_form_t form;
    int tmp_nid = EC_GROUP_get_field_type(x);
    if (tmp_nid == 407)
      is_char_two = 1;
    if ((p = BN_new()) == ((void *)0) || (a = BN_new()) == ((void *)0) || (b = BN_new()) == ((void *)0)) {
      reason = (3 | (2 << 18L));
      goto err;
    }
    if (!EC_GROUP_get_curve(x, p, a, b, ctx)) {
      reason = (16 | (2 << 18L));
      goto err;
    }
    if ((point = EC_GROUP_get0_generator(x)) == ((void *)0)) {
      reason = (16 | (2 << 18L));
      goto err;
    }
    order = EC_GROUP_get0_order(x);
    cofactor = EC_GROUP_get0_cofactor(x);
    if (order == ((void *)0)) {
      reason = (16 | (2 << 18L));
      goto err;
    }
    form = EC_GROUP_get_point_conversion_form(x);
    gen_buf_len = EC_POINT_point2buf(x, point, form, &gen_buf, ctx);
    if (gen_buf_len == 0) {
      reason = (16 | (2 << 18L));
      goto err;
    }
    if ((seed = EC_GROUP_get0_seed(x)) != ((void *)0))
      seed_len = EC_GROUP_get_seed_len(x);
    if (!BIO_indent(bp, off, 128))
      goto err;
    if (BIO_printf(bp, "Field Type: %s\x0a", OBJ_nid2sn(tmp_nid)) <= 0)
      goto err;
    if (is_char_two) {
      int basis_type = EC_GROUP_get_basis_type(x);
      if (basis_type == 0)
        goto err;
      if (!BIO_indent(bp, off, 128))
        goto err;
      if (BIO_printf(bp, "Basis Type: %s\x0a", OBJ_nid2sn(basis_type)) <= 0)
        goto err;
      if ((p != ((void *)0)) && !ASN1_bn_print(bp, "Polynomial:", p, ((void *)0), off))
        goto err;
    } else {
      if ((p != ((void *)0)) && !ASN1_bn_print(bp, "Prime:", p, ((void *)0), off))
        goto err;
    }
    if ((a != ((void *)0)) && !ASN1_bn_print(bp, "A:   ", a, ((void *)0), off))
      goto err;
    if ((b != ((void *)0)) && !ASN1_bn_print(bp, "B:   ", b, ((void *)0), off))
      goto err;
    if (form == POINT_CONVERSION_COMPRESSED)
      form_str = gen_compressed;
    else
      if (form == POINT_CONVERSION_UNCOMPRESSED)
        form_str = gen_uncompressed;
      else
        form_str = gen_hybrid;
    if (gen_buf != ((void *)0) && !print_bin(bp, form_str, gen_buf, gen_buf_len, off))
      goto err;
    if ((order != ((void *)0)) && !ASN1_bn_print(bp, "Order: ", order, ((void *)0), off))
      goto err;
    if ((cofactor != ((void *)0)) && !ASN1_bn_print(bp, "Cofactor: ", cofactor, ((void *)0), off))
      goto err;
    if (seed && !print_bin(bp, "Seed:", seed, seed_len, off))
      goto err;
  }
  ret = 1;
  err:
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/ec/eck_prn.c", 214, __func__), ERR_set_error)((16), (reason), ((void *)0));
  BN_free(p);
  BN_free(a);
  BN_free(b);
  CRYPTO_clear_free(gen_buf, gen_buf_len, "crypto/ec/eck_prn.c", 218);
  BN_CTX_free(ctx);
  return ret;
}

c_fn static int print_bin(BIO * fp, const char * name, const unsigned char * buf, size_t len, int off) {
  size_t i;
  char str[133];
  if (buf == ((void *)0))
    return 1;
  if (off > 0) {
    if (off > 128)
      off = 128;
    memset(str, ' ', off);
    if (BIO_write(fp, str, off) <= 0)
      return 0;
  } else {
    off = 0;
  }
  if (BIO_printf(fp, "%s", name) <= 0)
    return 0;
  for (i = 0; i < len; i++) {
    if ((i % 16) == 0) {
      str[0] = '\x0a';
      memset(&(str[1]), ' ', off + 4);
      if (BIO_write(fp, str, off + 1 + 4) <= 0)
        return 0;
    }
    if (BIO_printf(fp, "%02x%s", buf[i], ((i + 1) == len) ? "" : ":") <= 0)
      return 0;
  }
  if (BIO_write(fp, "\x0a", 1) <= 0)
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EckPrn
