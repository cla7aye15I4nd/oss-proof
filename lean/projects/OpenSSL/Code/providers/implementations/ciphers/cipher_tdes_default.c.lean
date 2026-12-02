import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefault

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_tdes_default.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto int ossl_cipher_generic_block_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_block_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto void * ossl_tdes_newctx(void * provctx, int mode, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags, const PROV_CIPHER_HW * hw);

c_proto int ossl_tdes_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void * ossl_tdes_dupctx(void * arg0);

c_proto void ossl_tdes_freectx(void * arg0);

c_proto int ossl_tdes_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_tdes_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_tdes_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_tdes_gettable_params(void * arg0);

c_proto const OSSL_PARAM * ossl_tdes_gettable_ctx_params(void * arg0, void * arg1);

c_proto int ossl_tdes_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_tdes_settable_ctx_params(void * arg0, void * arg1);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_ofb(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb1(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb8(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_cbc(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_ecb(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_ofb(void);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_cfb(void);

c_proto static void * tdes_ede3_ofb_newctx(void * arg0);

c_fn static void * tdes_ede3_ofb_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 4, 64 * 3, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede3_ofb());
}

c_proto static int tdes_ede3_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede3_ofb_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 4, 16, 64 * 3, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede3_ofb_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede3_ofb_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede3_ofb_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede3_cfb_newctx(void * arg0);

c_fn static void * tdes_ede3_cfb_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 3, 64 * 3, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede3_cfb());
}

c_proto static int tdes_ede3_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede3_cfb_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 3, 16, 64 * 3, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede3_cfb_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede3_cfb_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede3_cfb_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede3_cfb1_newctx(void * arg0);

c_fn static void * tdes_ede3_cfb1_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 3, 64 * 3, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede3_cfb1());
}

c_proto static int tdes_ede3_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede3_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 3, 16, 64 * 3, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede3_cfb1_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede3_cfb1_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede3_cfb1_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede3_cfb8_newctx(void * arg0);

c_fn static void * tdes_ede3_cfb8_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 3, 64 * 3, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede3_cfb8());
}

c_proto static int tdes_ede3_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede3_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 3, 16, 64 * 3, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede3_cfb8_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede3_cfb8_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede3_cfb8_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede2_ecb_newctx(void * arg0);

c_fn static void * tdes_ede2_ecb_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 1, 64 * 2, 64, 0, 16, ossl_prov_cipher_hw_tdes_ede2_ecb());
}

c_proto static int tdes_ede2_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede2_ecb_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 1, 16, 64 * 2, 64, 0);
}

c_global const OSSL_DISPATCH ossl_tdes_ede2_ecb_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede2_ecb_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede2_ecb_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede2_cbc_newctx(void * arg0);

c_fn static void * tdes_ede2_cbc_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 2, 64 * 2, 64, 64, 16, ossl_prov_cipher_hw_tdes_ede2_cbc());
}

c_proto static int tdes_ede2_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede2_cbc_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 2, 16, 64 * 2, 64, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede2_cbc_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede2_cbc_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede2_cbc_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede2_ofb_newctx(void * arg0);

c_fn static void * tdes_ede2_ofb_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 4, 64 * 2, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede2_ofb());
}

c_proto static int tdes_ede2_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede2_ofb_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 4, 16, 64 * 2, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede2_ofb_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede2_ofb_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede2_ofb_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * tdes_ede2_cfb_newctx(void * arg0);

c_fn static void * tdes_ede2_cfb_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 3, 64 * 2, 8, 64, 16, ossl_prov_cipher_hw_tdes_ede2_cfb());
}

c_proto static int tdes_ede2_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_ede2_cfb_get_params(OSSL_PARAM * params) {
  return ossl_tdes_get_params(params, 3, 16, 64 * 2, 8, 64);
}

c_global const OSSL_DISPATCH ossl_tdes_ede2_cfb_functions[15] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher }, { 1, (void (*)(void))tdes_ede2_cfb_newctx }, { 8, (void (*)(void))ossl_tdes_dupctx }, { 7, (void (*)(void))ossl_tdes_freectx },
  { 9, (void (*)(void))tdes_ede2_cfb_get_params }, { 12, (void (*)(void))ossl_tdes_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_tdes_set_ctx_params }, { 14, (void (*)(void))ossl_tdes_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefault
