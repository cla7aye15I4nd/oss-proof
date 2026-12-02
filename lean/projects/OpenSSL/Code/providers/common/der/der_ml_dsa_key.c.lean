import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerMlDsaKey

open C99

c_tu_begin sourceTU "providers/common/der/der_ml_dsa_key.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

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

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto const char * ossl_ml_dsa_key_get_name(const ML_DSA_KEY * key);

c_global extern const unsigned char ossl_der_oid_id_ml_dsa_44[11];

c_global extern const unsigned char ossl_der_oid_id_ml_dsa_65[11];

c_global extern const unsigned char ossl_der_oid_id_ml_dsa_87[11];

c_global extern const unsigned char ossl_der_oid_id_sha256[11];

c_global extern const unsigned char ossl_der_oid_id_sha384[11];

c_global extern const unsigned char ossl_der_oid_id_sha512[11];

c_global extern const unsigned char ossl_der_oid_id_sha224[11];

c_global extern const unsigned char ossl_der_oid_id_sha3_224[11];

c_global extern const unsigned char ossl_der_oid_id_sha3_256[11];

c_global extern const unsigned char ossl_der_oid_id_sha3_384[11];

c_global extern const unsigned char ossl_der_oid_id_sha3_512[11];

c_global extern const unsigned char ossl_der_oid_id_shake128[11];

c_global extern const unsigned char ossl_der_oid_id_shake256[11];

c_fn int ossl_DER_w_algorithmIdentifier_ML_DSA(WPACKET * pkt, int tag, ML_DSA_KEY * key) {
  const uint8_t * oid;
  size_t oidlen;
  const char * name = ossl_ml_dsa_key_get_name(key);
  if (OPENSSL_strcasecmp(name, "ML-DSA-44") == 0) {
    (oid) = ossl_der_oid_id_ml_dsa_44;
    (oidlen) = (sizeof((ossl_der_oid_id_ml_dsa_44)));
  } else
    if (OPENSSL_strcasecmp(name, "ML-DSA-65") == 0) {
      (oid) = ossl_der_oid_id_ml_dsa_65;
      (oidlen) = (sizeof((ossl_der_oid_id_ml_dsa_65)));
    } else
      if (OPENSSL_strcasecmp(name, "ML-DSA-87") == 0) {
        (oid) = ossl_der_oid_id_ml_dsa_87;
        (oidlen) = (sizeof((ossl_der_oid_id_ml_dsa_87)));
      } else {
        return 0;
      }
  return ossl_DER_w_begin_sequence(pkt, tag) && ossl_DER_w_precompiled(pkt, -1, oid, oidlen) && ossl_DER_w_end_sequence(pkt, tag);
}

c_fn int ossl_der_oid_pq_dsa_prehash_digest(const char * oid_digest_name, const uint8_t * * oid, size_t * oidlen, size_t * sz) {
  if (OPENSSL_strcasecmp(oid_digest_name, "SHAKE-256") == 0) {
    (*oid) = ossl_der_oid_id_shake256;
    (*oidlen) = (sizeof((ossl_der_oid_id_shake256)));
    *sz = 64;
  } else
    if (OPENSSL_strcasecmp(oid_digest_name, "SHAKE-128") == 0) {
      (*oid) = ossl_der_oid_id_shake128;
      (*oidlen) = (sizeof((ossl_der_oid_id_shake128)));
      *sz = 32;
    } else
      if (OPENSSL_strcasecmp(oid_digest_name, "SHA-224") == 0) {
        (*oid) = ossl_der_oid_id_sha224;
        (*oidlen) = (sizeof((ossl_der_oid_id_sha224)));
        *sz = 28;
      } else
        if (OPENSSL_strcasecmp(oid_digest_name, "SHA-256") == 0) {
          (*oid) = ossl_der_oid_id_sha256;
          (*oidlen) = (sizeof((ossl_der_oid_id_sha256)));
          *sz = 32;
        } else
          if (OPENSSL_strcasecmp(oid_digest_name, "SHA-384") == 0) {
            (*oid) = ossl_der_oid_id_sha384;
            (*oidlen) = (sizeof((ossl_der_oid_id_sha384)));
            *sz = 48;
          } else
            if (OPENSSL_strcasecmp(oid_digest_name, "SHA-512") == 0) {
              (*oid) = ossl_der_oid_id_sha512;
              (*oidlen) = (sizeof((ossl_der_oid_id_sha512)));
              *sz = 64;
            } else
              if (OPENSSL_strcasecmp(oid_digest_name, "SHA3-224") == 0) {
                (*oid) = ossl_der_oid_id_sha3_224;
                (*oidlen) = (sizeof((ossl_der_oid_id_sha3_224)));
                *sz = 28;
              } else
                if (OPENSSL_strcasecmp(oid_digest_name, "SHA3-256") == 0) {
                  (*oid) = ossl_der_oid_id_sha3_256;
                  (*oidlen) = (sizeof((ossl_der_oid_id_sha3_256)));
                  *sz = 32;
                } else
                  if (OPENSSL_strcasecmp(oid_digest_name, "SHA3-384") == 0) {
                    (*oid) = ossl_der_oid_id_sha3_384;
                    (*oidlen) = (sizeof((ossl_der_oid_id_sha3_384)));
                    *sz = 48;
                  } else
                    if (OPENSSL_strcasecmp(oid_digest_name, "SHA3-512") == 0) {
                      (*oid) = ossl_der_oid_id_sha3_512;
                      (*oidlen) = (sizeof((ossl_der_oid_id_sha3_512)));
                      *sz = 64;
                    } else {
                      return 0;
                    }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerMlDsaKey
