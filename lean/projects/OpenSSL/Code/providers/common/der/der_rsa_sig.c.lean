import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerRsaSig

open C99

c_tu_begin sourceTU "providers/common/der/der_rsa_sig.c"


c_typedef unsigned long size_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_proto int ossl_DER_w_precompiled(WPACKET * pkt, int tag, const unsigned char * precompiled, size_t precompiled_n);

c_proto int ossl_DER_w_null(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_global extern const unsigned char ossl_der_oid_md2WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_md5WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha1WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha224WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha256WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha384WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha512WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha512_224WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_sha512_256WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_224[11];

c_global extern const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_256[11];

c_global extern const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_384[11];

c_global extern const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_512[11];

c_global extern const unsigned char ossl_der_oid_md4WithRSAEncryption[11];

c_global extern const unsigned char ossl_der_oid_ripemd160WithRSAEncryption[8];

c_global extern const unsigned char ossl_der_oid_mdc2WithRSASignature[7];

c_fn int ossl_DER_w_algorithmIdentifier_MDWithRSAEncryption(WPACKET * pkt, int tag, int mdnid) {
  const unsigned char * precompiled = ((void *)0);
  size_t precompiled_sz = 0;
  switch (mdnid) {
  case 3:
    precompiled = ossl_der_oid_md2WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_md2WithRSAEncryption)));
  break;
  ;
  case 4:
    precompiled = ossl_der_oid_md5WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_md5WithRSAEncryption)));
  break;
  ;
  case 257:
    precompiled = ossl_der_oid_md4WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_md4WithRSAEncryption)));
  break;
  ;
  case 117:
    precompiled = ossl_der_oid_ripemd160WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_ripemd160WithRSAEncryption)));
  break;
  ;
  case 95:
    precompiled = ossl_der_oid_mdc2WithRSASignature;
  precompiled_sz = (sizeof((ossl_der_oid_mdc2WithRSASignature)));
  break;
  ;
  case 64:
    precompiled = ossl_der_oid_sha1WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha1WithRSAEncryption)));
  break;
  ;
  case 675:
    precompiled = ossl_der_oid_sha224WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha224WithRSAEncryption)));
  break;
  ;
  case 672:
    precompiled = ossl_der_oid_sha256WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha256WithRSAEncryption)));
  break;
  ;
  case 673:
    precompiled = ossl_der_oid_sha384WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha384WithRSAEncryption)));
  break;
  ;
  case 674:
    precompiled = ossl_der_oid_sha512WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha512WithRSAEncryption)));
  break;
  ;
  case 1094:
    precompiled = ossl_der_oid_sha512_224WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha512_224WithRSAEncryption)));
  break;
  ;
  case 1095:
    precompiled = ossl_der_oid_sha512_256WithRSAEncryption;
  precompiled_sz = (sizeof((ossl_der_oid_sha512_256WithRSAEncryption)));
  break;
  ;
  case 1096:
    precompiled = ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_224;
  precompiled_sz = (sizeof((ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_224)));
  break;
  ;
  case 1097:
    precompiled = ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_256;
  precompiled_sz = (sizeof((ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_256)));
  break;
  ;
  case 1098:
    precompiled = ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_384;
  precompiled_sz = (sizeof((ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_384)));
  break;
  ;
  case 1099:
    precompiled = ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_512;
  precompiled_sz = (sizeof((ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_512)));
  break;
  ;
  default:
    return -1;
  }
  return ossl_DER_w_begin_sequence(pkt, tag) && ossl_DER_w_null(pkt, -1) && ossl_DER_w_precompiled(pkt, -1, precompiled, precompiled_sz) && ossl_DER_w_end_sequence(pkt, tag);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerRsaSig
