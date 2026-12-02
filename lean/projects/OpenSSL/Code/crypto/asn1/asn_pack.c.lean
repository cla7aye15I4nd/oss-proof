import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AsnPack

open C99

c_tu_begin sourceTU "crypto/asn1/asn_pack.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fn ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_STRING * * oct) {
  ASN1_STRING * octmp;
  if (oct == ((void *)0) || *oct == ((void *)0)) {
    if ((octmp = ASN1_STRING_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_pack.c", 24, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    octmp = *oct;
  }
  ASN1_STRING_set0(octmp, ((void *)0), 0);
  if ((octmp->length = ASN1_item_i2d(obj, &octmp->data, it)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_pack.c", 34, __func__), ERR_set_error)((13), (112), ((void *)0));
    goto err;
  }
  if (octmp->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_pack.c", 38, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (oct != ((void *)0) && *oct == ((void *)0))
    *oct = octmp;
  return octmp;
  err:
  if (oct == ((void *)0) || *oct == ((void *)0))
    ASN1_STRING_free(octmp);
  return ((void *)0);
}

c_fn void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it) {
  const unsigned char * p;
  void * ret;
  p = oct->data;
  if ((ret = ASN1_item_d2i(((void *)0), &p, oct->length, it)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_pack.c", 61, __func__), ERR_set_error)((13), (110), ((void *)0));
  return ret;
}

c_fn void * ASN1_item_unpack_ex(const ASN1_STRING * oct, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p;
  void * ret;
  p = oct->data;
  if ((ret = ASN1_item_d2i_ex(((void *)0), &p, oct->length, it, libctx, propq)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_pack.c", 75, __func__), ERR_set_error)((13), (110), ((void *)0));
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AsnPack
