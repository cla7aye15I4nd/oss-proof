import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EcSupport

open C99

c_tu_begin sourceTU "crypto/evp/ec_support.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 };

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_ec_curve_nist2nid_int(const char * name);

c_struct ec_name2nid_st {
  const char * name;
  int nid;
};

c_typedef struct ec_name2nid_st EC_NAME2NID;

c_global static const EC_NAME2NID curve_list[82] = {
  { "secp112r1", 704 }, { "secp112r2", 705 }, { "secp128r1", 706 }, { "secp128r2", 707 }, { "secp160k1", 708 }, { "secp160r1", 709 }, { "secp160r2", 710 }, { "secp192k1", 711 },
  { "secp224k1", 712 }, { "secp224r1", 713 }, { "secp256k1", 714 }, { "secp384r1", 715 }, { "secp521r1", 716 }, { "prime192v1", 409 }, { "prime192v2", 410 }, { "prime192v3", 411 },
  { "prime239v1", 412 }, { "prime239v2", 413 }, { "prime239v3", 414 }, { "prime256v1", 415 }, { "sect113r1", 717 }, { "sect113r2", 718 }, { "sect131r1", 719 }, { "sect131r2", 720 },
  { "sect163k1", 721 }, { "sect163r1", 722 }, { "sect163r2", 723 }, { "sect193r1", 724 }, { "sect193r2", 725 }, { "sect233k1", 726 }, { "sect233r1", 727 }, { "sect239k1", 728 },
  { "sect283k1", 729 }, { "sect283r1", 730 }, { "sect409k1", 731 }, { "sect409r1", 732 }, { "sect571k1", 733 }, { "sect571r1", 734 }, { "c2pnb163v1", 684 }, { "c2pnb163v2", 685 },
  { "c2pnb163v3", 686 }, { "c2pnb176v1", 687 }, { "c2tnb191v1", 688 }, { "c2tnb191v2", 689 }, { "c2tnb191v3", 690 }, { "c2pnb208w1", 693 }, { "c2tnb239v1", 694 }, { "c2tnb239v2", 695 },
  { "c2tnb239v3", 696 }, { "c2pnb272w1", 699 }, { "c2pnb304w1", 700 }, { "c2tnb359v1", 701 }, { "c2pnb368w1", 702 }, { "c2tnb431r1", 703 }, { "wap-wsg-idm-ecid-wtls1", 735 }, { "wap-wsg-idm-ecid-wtls3", 736 },
  { "wap-wsg-idm-ecid-wtls4", 737 }, { "wap-wsg-idm-ecid-wtls5", 738 }, { "wap-wsg-idm-ecid-wtls6", 739 }, { "wap-wsg-idm-ecid-wtls7", 740 }, { "wap-wsg-idm-ecid-wtls8", 741 }, { "wap-wsg-idm-ecid-wtls9", 742 }, { "wap-wsg-idm-ecid-wtls10", 743 }, { "wap-wsg-idm-ecid-wtls11", 744 },
  { "wap-wsg-idm-ecid-wtls12", 745 }, { "Oakley-EC2N-3", 749 }, { "Oakley-EC2N-4", 750 }, { "brainpoolP160r1", 921 }, { "brainpoolP160t1", 922 }, { "brainpoolP192r1", 923 }, { "brainpoolP192t1", 924 }, { "brainpoolP224r1", 925 },
  { "brainpoolP224t1", 926 }, { "brainpoolP256r1", 927 }, { "brainpoolP256t1", 928 }, { "brainpoolP320r1", 929 }, { "brainpoolP320t1", 930 }, { "brainpoolP384r1", 931 }, { "brainpoolP384t1", 932 }, { "brainpoolP512r1", 933 },
  { "brainpoolP512t1", 934 }, { "SM2", 1172 }
};

c_fn const char * OSSL_EC_curve_nid2name(int nid) {
  size_t i;
  if (nid <= 0)
    return ((void *)0);
  for (i = 0; i < ((sizeof((curve_list))) / (sizeof(((curve_list)[0])))); i++) {
    if (curve_list[i].nid == nid)
      return curve_list[i].name;
  }
  return ((void *)0);
}

c_fn int ossl_ec_curve_name2nid(const char * name) {
  size_t i;
  int nid;
  if (name != ((void *)0)) {
    if ((nid = ossl_ec_curve_nist2nid_int(name)) != 0)
      return nid;
    for (i = 0; i < ((sizeof((curve_list))) / (sizeof(((curve_list)[0])))); i++) {
      if (OPENSSL_strcasecmp(curve_list[i].name, name) == 0)
        return curve_list[i].nid;
    }
  }
  return 0;
}

c_global static const EC_NAME2NID nist_curves[15] = {
  { "B-163", 723 }, { "B-233", 727 }, { "B-283", 730 }, { "B-409", 732 }, { "B-571", 734 }, { "K-163", 721 }, { "K-233", 726 }, { "K-283", 729 },
  { "K-409", 731 }, { "K-571", 733 }, { "P-192", 409 }, { "P-224", 713 }, { "P-256", 415 }, { "P-384", 715 }, { "P-521", 716 }
};

c_fn const char * ossl_ec_curve_nid2nist_int(int nid) {
  size_t i;
  for (i = 0; i < ((sizeof((nist_curves))) / (sizeof(((nist_curves)[0])))); i++) {
    if (nist_curves[i].nid == nid)
      return nist_curves[i].name;
  }
  return ((void *)0);
}

c_fn int ossl_ec_curve_nist2nid_int(const char * name) {
  size_t i;
  for (i = 0; i < ((sizeof((nist_curves))) / (sizeof(((nist_curves)[0])))); i++) {
    if (strcmp(nist_curves[i].name, name) == 0)
      return nist_curves[i].nid;
  }
  return 0;
}

c_fn int EVP_EC_affine2oct(const BIGNUM * x, const BIGNUM * y, size_t field_len, unsigned char * * pbuf, size_t * pbsize) {
  unsigned char * buf = ((void *)0);
  size_t buflen = 0;
  if (x == ((void *)0) || y == ((void *)0) || pbuf == ((void *)0) || pbsize == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_support.c", 198, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (field_len > 2048) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_support.c", 203, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "The value of field_len is unreasonably large");
    return 0;
  }
  if (((BN_num_bits(x) + 7) / 8) > (int)field_len || ((BN_num_bits(y) + 7) / 8) > (int)field_len) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_support.c", 210, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "EC affine coordinate exceeds field length");
    return 0;
  }
  buflen = 1 + 2 * field_len;
  buf = CRYPTO_malloc(buflen, "crypto/evp/ec_support.c", 217);
  if (buf == ((void *)0))
    return 0;
  buf[0] = POINT_CONVERSION_UNCOMPRESSED;
  if (BN_bn2binpad(x, buf + 1, (int)field_len) < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_support.c", 222, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "failed to encode X coordinate");
    CRYPTO_free(buf, "crypto/evp/ec_support.c", 224);
    return 0;
  }
  if (BN_bn2binpad(y, buf + 1 + field_len, (int)field_len) < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_support.c", 228, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "failed to encode Y coordinate");
    CRYPTO_free(buf, "crypto/evp/ec_support.c", 230);
    return 0;
  }
  *pbuf = buf;
  *pbsize = buflen;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EcSupport
