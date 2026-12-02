import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhAdrs

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_adrs.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u32_be(unsigned char * out, uint32_t val) {
  uint32_t t = __bswap_32(val);
  memcpy(out, (unsigned char *)&t, 4);
  return out + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_be(unsigned char * out, uint64_t val) {
  uint64_t t = __bswap_64(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_typedef_fn void OSSL_SLH_ADRS_FUNC_zero(uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_copy(uint8_t *, const uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_copy_keypair_address(uint8_t *, const uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_address(uint8_t *, uint64_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_layer_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_type_and_clear(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_keypair_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_chain_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_height(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_hash_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_index(uint8_t *, uint32_t);

c_struct slh_adrs_func_st {
  OSSL_SLH_ADRS_FUNC_set_layer_address * set_layer_address;
  OSSL_SLH_ADRS_FUNC_set_tree_address * set_tree_address;
  OSSL_SLH_ADRS_FUNC_set_type_and_clear * set_type_and_clear;
  OSSL_SLH_ADRS_FUNC_set_keypair_address * set_keypair_address;
  OSSL_SLH_ADRS_FUNC_copy_keypair_address * copy_keypair_address;
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address;
  OSSL_SLH_ADRS_FUNC_set_tree_height * set_tree_height;
  OSSL_SLH_ADRS_FUNC_set_hash_address * set_hash_address;
  OSSL_SLH_ADRS_FUNC_set_tree_index * set_tree_index;
  OSSL_SLH_ADRS_FUNC_zero * zero;
  OSSL_SLH_ADRS_FUNC_copy * copy;
};

c_typedef struct slh_adrs_func_st SLH_ADRS_FUNC;

c_proto static void slh_adrs_set_layer_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrs_set_tree_address(uint8_t * arg0, uint64_t arg1);

c_proto static void slh_adrs_set_type_and_clear(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrs_set_keypair_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrs_copy_keypair_address(uint8_t * arg0, const uint8_t * arg1);

c_proto static void slh_adrs_set_chain_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrs_set_hash_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrs_zero(uint8_t * arg0);

c_proto static void slh_adrs_copy(uint8_t * arg0, const uint8_t * arg1);

c_proto static void slh_adrsc_set_layer_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrsc_set_tree_address(uint8_t * arg0, uint64_t arg1);

c_proto static void slh_adrsc_set_type_and_clear(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrsc_set_keypair_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrsc_copy_keypair_address(uint8_t * arg0, const uint8_t * arg1);

c_proto static void slh_adrsc_set_chain_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrsc_set_hash_address(uint8_t * arg0, uint32_t arg1);

c_proto static void slh_adrsc_zero(uint8_t * arg0);

c_proto static void slh_adrsc_copy(uint8_t * arg0, const uint8_t * arg1);

c_fn static void slh_adrs_set_layer_address(uint8_t * adrs, uint32_t layer) {
  OPENSSL_store_u32_be(adrs + 0, layer);
}

c_fn static void slh_adrs_set_tree_address(uint8_t * adrs, uint64_t address) {
  OPENSSL_store_u64_be(adrs + 4 + 4, address);
}

c_fn static void slh_adrs_set_type_and_clear(uint8_t * adrs, uint32_t type) {
  OPENSSL_store_u32_be(adrs + 16, type);
  memset(adrs + 16 + 4, 0, 32 - (16 + 4));
}

c_fn static void slh_adrs_set_keypair_address(uint8_t * adrs, uint32_t in) {
  OPENSSL_store_u32_be(adrs + 20, in);
}

c_fn static void slh_adrs_copy_keypair_address(uint8_t * dst, const uint8_t * src) {
  memcpy(dst + 20, src + 20, 4);
}

c_fn static void slh_adrs_set_chain_address(uint8_t * adrs, uint32_t in) {
  OPENSSL_store_u32_be(adrs + 24, in);
}

c_fn static void slh_adrs_set_hash_address(uint8_t * adrs, uint32_t in) {
  OPENSSL_store_u32_be(adrs + 28, in);
}

c_fn static void slh_adrs_zero(uint8_t * adrs) {
  memset(adrs, 0, 32);
}

c_fn static void slh_adrs_copy(uint8_t * dst, const uint8_t * src) {
  memcpy(dst, src, 32);
}

c_fn static void slh_adrsc_set_layer_address(uint8_t * adrsc, uint32_t layer) {
  adrsc[0] = (uint8_t)layer;
}

c_fn static void slh_adrsc_set_tree_address(uint8_t * adrsc, uint64_t in) {
  OPENSSL_store_u64_be(adrsc + 1, in);
}

c_fn static void slh_adrsc_set_type_and_clear(uint8_t * adrsc, uint32_t type) {
  adrsc[9] = (uint8_t)type;
  memset(adrsc + 9 + 1, 0, 32 - (16 + 4));
}

c_fn static void slh_adrsc_set_keypair_address(uint8_t * adrsc, uint32_t in) {
  OPENSSL_store_u32_be(adrsc + 10, in);
}

c_fn static void slh_adrsc_copy_keypair_address(uint8_t * dst, const uint8_t * src) {
  memcpy(dst + 10, src + 10, 4);
}

c_fn static void slh_adrsc_set_chain_address(uint8_t * adrsc, uint32_t in) {
  OPENSSL_store_u32_be(adrsc + 14, in);
}

c_fn static void slh_adrsc_set_hash_address(uint8_t * adrsc, uint32_t in) {
  OPENSSL_store_u32_be(adrsc + 18, in);
}

c_fn static void slh_adrsc_zero(uint8_t * adrsc) {
  memset(adrsc, 0, 22);
}

c_fn static void slh_adrsc_copy(uint8_t * dst, const uint8_t * src) {
  memcpy(dst, src, 22);
}

c_fn const SLH_ADRS_FUNC * ossl_slh_get_adrs_fn(int is_compressed) {
  static const SLH_ADRS_FUNC methods[2] = { {
      slh_adrs_set_layer_address, slh_adrs_set_tree_address, slh_adrs_set_type_and_clear, slh_adrs_set_keypair_address, slh_adrs_copy_keypair_address, slh_adrs_set_chain_address, slh_adrs_set_chain_address, slh_adrs_set_hash_address,
      slh_adrs_set_hash_address, slh_adrs_zero, slh_adrs_copy
    }, {
      slh_adrsc_set_layer_address, slh_adrsc_set_tree_address, slh_adrsc_set_type_and_clear, slh_adrsc_set_keypair_address, slh_adrsc_copy_keypair_address, slh_adrsc_set_chain_address, slh_adrsc_set_chain_address, slh_adrsc_set_hash_address,
      slh_adrsc_set_hash_address, slh_adrsc_zero, slh_adrsc_copy
    } };
  return &methods[is_compressed == 0 ? 0 : 1];
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhAdrs
