import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AOctet

open C99

c_tu_begin sourceTU "crypto/asn1/a_octet.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_fn ASN1_OCTET_STRING * ASN1_OCTET_STRING_dup(const ASN1_OCTET_STRING * x) {
  return ASN1_STRING_dup(x);
}

c_fn int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b) {
  return ASN1_STRING_cmp(a, b);
}

c_fn int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * x, const unsigned char * d, int len) {
  if (len < -1) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_octet.c", 30, __func__), ERR_set_error)((13), (224), ((void *)0));
    return 0;
  }
  if (len == -1)
    return ossl_asn1_string_set1_string(x, (const char *)d);
  return ossl_asn1_string_set1_data(x, d, len);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AOctet
