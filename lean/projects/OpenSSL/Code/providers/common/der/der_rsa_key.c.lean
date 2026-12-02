import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerRsaKey

open C99

c_tu_begin sourceTU "providers/common/der/der_rsa_key.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_proto RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_trailerfield(const RSA_PSS_PARAMS_30 * rsa_pss_params);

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

c_proto int ossl_DER_w_uint32(WPACKET * pkt, int tag, uint32_t v);

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_global extern const unsigned char ossl_der_oid_rsaEncryption[11];

c_global extern const unsigned char ossl_der_oid_id_RSASSA_PSS[11];

c_proto int ossl_DER_w_RSASSA_PSS_params(WPACKET * pkt, int tag, const RSA_PSS_PARAMS_30 * pss);

c_proto int ossl_DER_w_algorithmIdentifier_RSA_PSS(WPACKET * pkt, int tag, int rsa_type, const RSA_PSS_PARAMS_30 * pss);

c_global extern const unsigned char ossl_der_aid_sha1Identifier[];

c_global const unsigned char ossl_der_aid_sha1Identifier[11] = {
  16 | 32, 7 + 2, 6, 5, 43, 14, 3, 2,
  26, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha224Identifier[];

c_global const unsigned char ossl_der_aid_sha224Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 4, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha256Identifier[];

c_global const unsigned char ossl_der_aid_sha256Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 1, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha384Identifier[];

c_global const unsigned char ossl_der_aid_sha384Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 2, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha512Identifier[];

c_global const unsigned char ossl_der_aid_sha512Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 3, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha512_224Identifier[];

c_global const unsigned char ossl_der_aid_sha512_224Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 5, 5, 0
};

c_global extern const unsigned char ossl_der_aid_sha512_256Identifier[];

c_global const unsigned char ossl_der_aid_sha512_256Identifier[15] = {
  16 | 32, 11 + 2, 6, 9, 96, 134, 72, 1,
  101, 3, 4, 2, 6, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA224Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha224Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 4, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA256Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha256Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 1, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA384Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha384Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 2, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA512Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha512Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 3, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA512_224Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha512_224Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 5, 5, 0
};

c_global static const unsigned char der_aid_mgf1SHA512_256Identifier[28] = {
  16 | 32, 11 + (sizeof((ossl_der_aid_sha512_256Identifier))), 6, 9, 42, 134, 72, 134,
  247, 13, 1, 1, 8, 16 | 32, 11 + 2, 6,
  9, 96, 134, 72, 1, 101, 3, 4,
  2, 6, 5, 0
};

c_fn static int DER_w_MaskGenAlgorithm(WPACKET * pkt, int tag, const RSA_PSS_PARAMS_30 * pss) {
  if (pss != ((void *)0) && ossl_rsa_pss_params_30_maskgenalg(pss) == 911) {
    int maskgenhashalg_nid = ossl_rsa_pss_params_30_maskgenhashalg(pss);
    const unsigned char * maskgenalg = ((void *)0);
    size_t maskgenalg_sz = 0;
    switch (maskgenhashalg_nid) {
    case 64:
      break;
    case 675:
      maskgenalg = der_aid_mgf1SHA224Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA224Identifier)));
    break;
    ;
    case 672:
      maskgenalg = der_aid_mgf1SHA256Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA256Identifier)));
    break;
    ;
    case 673:
      maskgenalg = der_aid_mgf1SHA384Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA384Identifier)));
    break;
    ;
    case 674:
      maskgenalg = der_aid_mgf1SHA512Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA512Identifier)));
    break;
    ;
    case 1094:
      maskgenalg = der_aid_mgf1SHA512_224Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA512_224Identifier)));
    break;
    ;
    case 1095:
      maskgenalg = der_aid_mgf1SHA512_256Identifier;
    maskgenalg_sz = (sizeof((der_aid_mgf1SHA512_256Identifier)));
    break;
    ;
    default:
      return 0;
    }
    if (maskgenalg == ((void *)0))
      return 1;
    return ossl_DER_w_precompiled(pkt, tag, maskgenalg, maskgenalg_sz);
  }
  return 0;
}

c_fn int ossl_DER_w_RSASSA_PSS_params(WPACKET * pkt, int tag, const RSA_PSS_PARAMS_30 * pss) {
  int hashalg_nid;
  int default_hashalg_nid;
  int saltlen;
  int default_saltlen;
  int trailerfield;
  int default_trailerfield;
  const unsigned char * hashalg = ((void *)0);
  size_t hashalg_sz = 0;
  if (!__builtin_expect(!!((pss != ((void *)0) && !ossl_rsa_pss_params_30_is_unrestricted(pss)) != 0), 1))
    return 0;
  hashalg_nid = ossl_rsa_pss_params_30_hashalg(pss);
  saltlen = ossl_rsa_pss_params_30_saltlen(pss);
  trailerfield = ossl_rsa_pss_params_30_trailerfield(pss);
  if (saltlen < 0) {
    (ERR_new(), ERR_set_debug("providers/common/der/der_rsa_key.c", 308, __func__), ERR_set_error)((4), (150), ((void *)0));
    return 0;
  }
  if (trailerfield != 1) {
    (ERR_new(), ERR_set_debug("providers/common/der/der_rsa_key.c", 312, __func__), ERR_set_error)((4), (139), ((void *)0));
    return 0;
  }
  default_hashalg_nid = ossl_rsa_pss_params_30_hashalg(((void *)0));
  default_saltlen = ossl_rsa_pss_params_30_saltlen(((void *)0));
  default_trailerfield = ossl_rsa_pss_params_30_trailerfield(((void *)0));
  switch (hashalg_nid) {
  case 64:
    hashalg = ossl_der_aid_sha1Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha1Identifier)));
  break;
  ;
  case 675:
    hashalg = ossl_der_aid_sha224Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha224Identifier)));
  break;
  ;
  case 672:
    hashalg = ossl_der_aid_sha256Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha256Identifier)));
  break;
  ;
  case 673:
    hashalg = ossl_der_aid_sha384Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha384Identifier)));
  break;
  ;
  case 674:
    hashalg = ossl_der_aid_sha512Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha512Identifier)));
  break;
  ;
  case 1094:
    hashalg = ossl_der_aid_sha512_224Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha512_224Identifier)));
  break;
  ;
  case 1095:
    hashalg = ossl_der_aid_sha512_256Identifier;
  hashalg_sz = (sizeof((ossl_der_aid_sha512_256Identifier)));
  break;
  ;
  default:
    return 0;
  }
  return ossl_DER_w_begin_sequence(pkt, tag) && (trailerfield == default_trailerfield || ossl_DER_w_uint32(pkt, 3, (uint32_t)trailerfield)) && (saltlen == default_saltlen || ossl_DER_w_uint32(pkt, 2, (uint32_t)saltlen)) && DER_w_MaskGenAlgorithm(pkt, 1, pss) && (hashalg_nid == default_hashalg_nid || ossl_DER_w_precompiled(pkt, 0, hashalg, hashalg_sz)) && ossl_DER_w_end_sequence(pkt, tag);
}

c_fn int ossl_DER_w_algorithmIdentifier_RSA_PSS(WPACKET * pkt, int tag, int rsa_type, const RSA_PSS_PARAMS_30 * pss) {
  int rsa_nid = 0;
  const unsigned char * rsa_oid = ((void *)0);
  size_t rsa_oid_sz = 0;
  switch (rsa_type) {
  case 0:
    rsa_nid = 6;
  rsa_oid = ossl_der_oid_rsaEncryption;
  rsa_oid_sz = (sizeof((ossl_der_oid_rsaEncryption)));
  break;
  ;
  case 4096:
    rsa_nid = 912;
  rsa_oid = ossl_der_oid_id_RSASSA_PSS;
  rsa_oid_sz = (sizeof((ossl_der_oid_id_RSASSA_PSS)));
  break;
  ;
  }
  if (rsa_oid == ((void *)0))
    return 0;
  return ossl_DER_w_begin_sequence(pkt, tag) && (rsa_nid != 912 || ossl_rsa_pss_params_30_is_unrestricted(pss) || ossl_DER_w_RSASSA_PSS_params(pkt, -1, pss)) && ossl_DER_w_precompiled(pkt, -1, rsa_oid, rsa_oid_sz) && ossl_DER_w_end_sequence(pkt, tag);
}

c_fn int ossl_DER_w_algorithmIdentifier_RSA(WPACKET * pkt, int tag, RSA * rsa) {
  int rsa_type = RSA_test_flags(rsa, 61440);
  RSA_PSS_PARAMS_30 * pss_params = ossl_rsa_get0_pss_params_30(rsa);
  return ossl_DER_w_algorithmIdentifier_RSA_PSS(pkt, tag, rsa_type, pss_params);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerRsaKey
