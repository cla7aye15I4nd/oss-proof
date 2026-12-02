import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.BioNdef

open C99

c_tu_begin sourceTU "crypto/asn1/bio_ndef.c"


c_typedef unsigned long size_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int asn1_ps_func(BIO *, unsigned char * *, int *, void *);

c_proto int BIO_asn1_set_prefix(BIO * b, asn1_ps_func * prefix, asn1_ps_func * prefix_free);

c_proto int BIO_asn1_set_suffix(BIO * b, asn1_ps_func * suffix, asn1_ps_func * suffix_free);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto int ASN1_item_ndef_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto const BIO_METHOD * BIO_f_asn1(void);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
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

c_struct ASN1_STREAM_ARG_st {
  BIO * out;
  BIO * ndef_bio;
  unsigned char * * boundary;
};

c_typedef struct ASN1_STREAM_ARG_st ASN1_STREAM_ARG;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct ndef_aux_st {
  ASN1_VALUE * val;
  const ASN1_ITEM * it;
  BIO * ndef_bio;
  BIO * out;
  ASN1_STRING * content;
  unsigned char * derbuf;
};

c_typedef struct ndef_aux_st NDEF_SUPPORT;

c_proto static int ndef_prefix(BIO * b, unsigned char * * pbuf, int * plen, void * parg);

c_proto static int ndef_prefix_free(BIO * b, unsigned char * * pbuf, int * plen, void * parg);

c_proto static int ndef_suffix(BIO * b, unsigned char * * pbuf, int * plen, void * parg);

c_proto static int ndef_suffix_free(BIO * b, unsigned char * * pbuf, int * plen, void * parg);

c_fn BIO * BIO_new_NDEF(BIO * out, ASN1_VALUE * val, const ASN1_ITEM * it) {
  NDEF_SUPPORT * ndef_aux = ((void *)0);
  BIO * asn_bio = ((void *)0);
  const ASN1_AUX * aux = it->funcs;
  ASN1_STREAM_ARG sarg;
  BIO * pop_bio = ((void *)0);
  ASN1_STRING * content = ((void *)0);
  if (!aux || !aux->asn1_cb) {
    (ERR_new(), ERR_set_debug("crypto/asn1/bio_ndef.c", 70, __func__), ERR_set_error)((13), (202), ((void *)0));
    return ((void *)0);
  }
  ndef_aux = CRYPTO_zalloc((sizeof((*ndef_aux))), "crypto/asn1/bio_ndef.c", 73);
  asn_bio = BIO_new(BIO_f_asn1());
  if (ndef_aux == ((void *)0) || asn_bio == ((void *)0))
    goto err;
  out = BIO_push(asn_bio, out);
  if (out == ((void *)0))
    goto err;
  pop_bio = asn_bio;
  if (BIO_asn1_set_prefix(asn_bio, ndef_prefix, ndef_prefix_free) <= 0 || BIO_asn1_set_suffix(asn_bio, ndef_suffix, ndef_suffix_free) <= 0 || BIO_ctrl(asn_bio, 153, 0, ndef_aux) <= 0)
    goto err;
  sarg.out = out;
  sarg.ndef_bio = ((void *)0);
  sarg.boundary = ((void *)0);
  if (aux->asn1_cb(10, &val, it, &sarg) <= 0) {
    ndef_aux = ((void *)0);
    goto err;
  }
  if (aux->asn1_cb(18, &val, it, &content) > 0 && content != ((void *)0))
    content->flags |= 16;
  else
    content = ((void *)0);
  ndef_aux->val = val;
  ndef_aux->it = it;
  ndef_aux->ndef_bio = sarg.ndef_bio;
  ndef_aux->content = content;
  ndef_aux->out = out;
  return sarg.ndef_bio;
  err:
  (void)BIO_pop(pop_bio);
  BIO_free(asn_bio);
  CRYPTO_free(ndef_aux, "crypto/asn1/bio_ndef.c", 134);
  return ((void *)0);
}

c_fn static int ndef_prefix(BIO * b, unsigned char * * pbuf, int * plen, void * parg) {
  NDEF_SUPPORT * ndef_aux;
  unsigned char * p;
  int derlen;
  int outlen;
  if (parg == ((void *)0))
    return 0;
  ndef_aux = *(NDEF_SUPPORT * *)parg;
  derlen = ASN1_item_ndef_i2d(ndef_aux->val, ((void *)0), ndef_aux->it);
  if (derlen < 0)
    return 0;
  if ((p = CRYPTO_malloc(derlen, "crypto/asn1/bio_ndef.c", 152)) == ((void *)0))
    return 0;
  ndef_aux->derbuf = p;
  *pbuf = p;
  outlen = ASN1_item_ndef_i2d(ndef_aux->val, &p, ndef_aux->it);
  if (outlen != derlen || p != *pbuf + derlen)
    return 0;
  if (ndef_aux->content == ((void *)0) || ndef_aux->content->data == ((void *)0))
    return 0;
  *plen = (int)(ndef_aux->content->data - *pbuf);
  return 1;
}

c_fn static int ndef_prefix_free(BIO * b, unsigned char * * pbuf, int * plen, void * parg) {
  NDEF_SUPPORT * ndef_aux;
  if (parg == ((void *)0))
    return 0;
  ndef_aux = *(NDEF_SUPPORT * *)parg;
  if (ndef_aux == ((void *)0))
    return 0;
  CRYPTO_free(ndef_aux->derbuf, "crypto/asn1/bio_ndef.c", 182);
  ndef_aux->derbuf = ((void *)0);
  *pbuf = ((void *)0);
  *plen = 0;
  return 1;
}

c_fn static int ndef_suffix_free(BIO * b, unsigned char * * pbuf, int * plen, void * parg) {
  NDEF_SUPPORT * * pndef_aux = (NDEF_SUPPORT * *)parg;
  if (!ndef_prefix_free(b, pbuf, plen, parg))
    return 0;
  CRYPTO_free(*pndef_aux, "crypto/asn1/bio_ndef.c", 196);
  *pndef_aux = ((void *)0);
  return 1;
}

c_fn static int ndef_suffix(BIO * b, unsigned char * * pbuf, int * plen, void * parg) {
  NDEF_SUPPORT * ndef_aux;
  unsigned char * p;
  int derlen;
  int outlen;
  const ASN1_AUX * aux;
  ASN1_STREAM_ARG sarg;
  if (parg == ((void *)0))
    return 0;
  ndef_aux = *(NDEF_SUPPORT * *)parg;
  aux = ndef_aux->it->funcs;
  sarg.ndef_bio = ndef_aux->ndef_bio;
  sarg.out = ndef_aux->out;
  sarg.boundary = ((void *)0);
  if (aux->asn1_cb(11, &ndef_aux->val, ndef_aux->it, &sarg) <= 0)
    return 0;
  derlen = ASN1_item_ndef_i2d(ndef_aux->val, ((void *)0), ndef_aux->it);
  if (derlen < 0)
    return 0;
  if ((p = CRYPTO_malloc(derlen, "crypto/asn1/bio_ndef.c", 228)) == ((void *)0))
    return 0;
  ndef_aux->derbuf = p;
  *pbuf = p;
  outlen = ASN1_item_ndef_i2d(ndef_aux->val, &p, ndef_aux->it);
  if (outlen != derlen || p != *pbuf + derlen)
    return 0;
  if (ndef_aux->content == ((void *)0) || ndef_aux->content->data == ((void *)0))
    return 0;
  *pbuf = ndef_aux->content->data;
  *plen = derlen - (int)(ndef_aux->content->data - ndef_aux->derbuf);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.BioNdef
