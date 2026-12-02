import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerEcSig

open C99

c_tu_begin sourceTU "providers/common/der/der_ec_sig.c"


c_typedef unsigned long size_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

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

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_global extern const unsigned char ossl_der_oid_ecdsa_with_SHA1[9];

c_global extern const unsigned char ossl_der_oid_ecdsa_with_SHA224[10];

c_global extern const unsigned char ossl_der_oid_ecdsa_with_SHA256[10];

c_global extern const unsigned char ossl_der_oid_ecdsa_with_SHA384[10];

c_global extern const unsigned char ossl_der_oid_ecdsa_with_SHA512[10];

c_global extern const unsigned char ossl_der_oid_id_ecdsa_with_sha3_224[11];

c_global extern const unsigned char ossl_der_oid_id_ecdsa_with_sha3_256[11];

c_global extern const unsigned char ossl_der_oid_id_ecdsa_with_sha3_384[11];

c_global extern const unsigned char ossl_der_oid_id_ecdsa_with_sha3_512[11];

c_fn int ossl_DER_w_algorithmIdentifier_ECDSA_with_MD(WPACKET * pkt, int cont, EC_KEY * ec, int mdnid) {
  const unsigned char * precompiled = ((void *)0);
  size_t precompiled_sz = 0;
  switch (mdnid) {
  case 64:
    precompiled = ossl_der_oid_ecdsa_with_SHA1;
  precompiled_sz = (sizeof((ossl_der_oid_ecdsa_with_SHA1)));
  break;
  ;
  case 675:
    precompiled = ossl_der_oid_ecdsa_with_SHA224;
  precompiled_sz = (sizeof((ossl_der_oid_ecdsa_with_SHA224)));
  break;
  ;
  case 672:
    precompiled = ossl_der_oid_ecdsa_with_SHA256;
  precompiled_sz = (sizeof((ossl_der_oid_ecdsa_with_SHA256)));
  break;
  ;
  case 673:
    precompiled = ossl_der_oid_ecdsa_with_SHA384;
  precompiled_sz = (sizeof((ossl_der_oid_ecdsa_with_SHA384)));
  break;
  ;
  case 674:
    precompiled = ossl_der_oid_ecdsa_with_SHA512;
  precompiled_sz = (sizeof((ossl_der_oid_ecdsa_with_SHA512)));
  break;
  ;
  case 1096:
    precompiled = ossl_der_oid_id_ecdsa_with_sha3_224;
  precompiled_sz = (sizeof((ossl_der_oid_id_ecdsa_with_sha3_224)));
  break;
  ;
  case 1097:
    precompiled = ossl_der_oid_id_ecdsa_with_sha3_256;
  precompiled_sz = (sizeof((ossl_der_oid_id_ecdsa_with_sha3_256)));
  break;
  ;
  case 1098:
    precompiled = ossl_der_oid_id_ecdsa_with_sha3_384;
  precompiled_sz = (sizeof((ossl_der_oid_id_ecdsa_with_sha3_384)));
  break;
  ;
  case 1099:
    precompiled = ossl_der_oid_id_ecdsa_with_sha3_512;
  precompiled_sz = (sizeof((ossl_der_oid_id_ecdsa_with_sha3_512)));
  break;
  ;
  default:
    return 0;
  }
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, precompiled, precompiled_sz) && ossl_DER_w_end_sequence(pkt, cont);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerEcSig
