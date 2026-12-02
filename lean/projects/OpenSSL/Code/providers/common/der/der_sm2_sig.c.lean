import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerSm2Sig

open C99

c_tu_begin sourceTU "providers/common/der/der_sm2_sig.c"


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

c_global extern const unsigned char ossl_der_oid_sm2_with_SM3[10];

c_fn int ossl_DER_w_algorithmIdentifier_SM2_with_MD(WPACKET * pkt, int cont, EC_KEY * ec, int mdnid) {
  const unsigned char * precompiled = ((void *)0);
  size_t precompiled_sz = 0;
  switch (mdnid) {
  case 1143:
    precompiled = ossl_der_oid_sm2_with_SM3;
  precompiled_sz = (sizeof((ossl_der_oid_sm2_with_SM3)));
  break;
  ;
  default:
    return 0;
  }
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, precompiled, precompiled_sz) && ossl_DER_w_end_sequence(pkt, cont);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerSm2Sig
