import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerEcxKey

open C99

c_tu_begin sourceTU "providers/common/der/der_ecx_key.c"


c_typedef unsigned long size_t;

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_global extern const unsigned char ossl_der_oid_id_X25519[5];

c_global extern const unsigned char ossl_der_oid_id_X448[5];

c_global extern const unsigned char ossl_der_oid_id_Ed25519[5];

c_global extern const unsigned char ossl_der_oid_id_Ed448[5];

c_fn int ossl_DER_w_algorithmIdentifier_X25519(WPACKET * pkt, int cont, ECX_KEY * ec) {
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, ossl_der_oid_id_X25519, (sizeof((ossl_der_oid_id_X25519)))) && ossl_DER_w_end_sequence(pkt, cont);
}

c_fn int ossl_DER_w_algorithmIdentifier_X448(WPACKET * pkt, int cont, ECX_KEY * ec) {
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, ossl_der_oid_id_X448, (sizeof((ossl_der_oid_id_X448)))) && ossl_DER_w_end_sequence(pkt, cont);
}

c_fn int ossl_DER_w_algorithmIdentifier_ED25519(WPACKET * pkt, int cont, ECX_KEY * ec) {
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, ossl_der_oid_id_Ed25519, (sizeof((ossl_der_oid_id_Ed25519)))) && ossl_DER_w_end_sequence(pkt, cont);
}

c_fn int ossl_DER_w_algorithmIdentifier_ED448(WPACKET * pkt, int cont, ECX_KEY * ec) {
  return ossl_DER_w_begin_sequence(pkt, cont) && ossl_DER_w_precompiled(pkt, -1, ossl_der_oid_id_Ed448, (sizeof((ossl_der_oid_id_Ed448)))) && ossl_DER_w_end_sequence(pkt, cont);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerEcxKey
