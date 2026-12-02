import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerSlhDsaKey

open C99

c_tu_begin sourceTU "providers/common/der/der_slh_dsa_key.c"


c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto int ossl_slh_dsa_key_get_type(const SLH_DSA_KEY * key);

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_128s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_128f[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_192s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_192f[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_256s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_sha2_256f[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_128s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_128f[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_192s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_192f[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_256s[11];

c_global extern const unsigned char ossl_der_oid_id_slh_dsa_shake_256f[11];

c_fn int ossl_DER_w_algorithmIdentifier_SLH_DSA(WPACKET * pkt, int tag, SLH_DSA_KEY * key) {
  const uint8_t * alg;
  size_t len;
  int nid = ossl_slh_dsa_key_get_type(key);
  switch (nid) {
  case 1460:
    alg = ossl_der_oid_id_slh_dsa_sha2_128s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_128s)));
  break;
  case 1461:
    alg = ossl_der_oid_id_slh_dsa_sha2_128f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_128f)));
  break;
  case 1462:
    alg = ossl_der_oid_id_slh_dsa_sha2_192s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_192s)));
  break;
  case 1463:
    alg = ossl_der_oid_id_slh_dsa_sha2_192f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_192f)));
  break;
  case 1464:
    alg = ossl_der_oid_id_slh_dsa_sha2_256s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_256s)));
  break;
  case 1465:
    alg = ossl_der_oid_id_slh_dsa_sha2_256f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_sha2_256f)));
  break;
  case 1466:
    alg = ossl_der_oid_id_slh_dsa_shake_128s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_128s)));
  break;
  case 1467:
    alg = ossl_der_oid_id_slh_dsa_shake_128f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_128f)));
  break;
  case 1468:
    alg = ossl_der_oid_id_slh_dsa_shake_192s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_192s)));
  break;
  case 1469:
    alg = ossl_der_oid_id_slh_dsa_shake_192f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_192f)));
  break;
  case 1470:
    alg = ossl_der_oid_id_slh_dsa_shake_256s;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_256s)));
  break;
  case 1471:
    alg = ossl_der_oid_id_slh_dsa_shake_256f;
  len = (sizeof((ossl_der_oid_id_slh_dsa_shake_256f)));
  break;
  default:
    return 0;
  }
  return ossl_DER_w_begin_sequence(pkt, tag) && ossl_DER_w_precompiled(pkt, -1, alg, len) && ossl_DER_w_end_sequence(pkt, tag);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerSlhDsaKey
