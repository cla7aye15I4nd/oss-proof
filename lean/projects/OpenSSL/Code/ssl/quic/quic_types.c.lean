import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicTypes

open C99

c_tu_begin sourceTU "ssl/quic/quic_types.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn int ossl_quic_gen_rand_conn_id(OSSL_LIB_CTX * libctx, size_t len, QUIC_CONN_ID * cid) {
  if (len > 20)
    return 0;
  cid->id_len = (unsigned char)len;
  if (RAND_bytes_ex(libctx, cid->id, len, 0) != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_types.c", 23, __func__), ERR_set_error)((20), ((36 | (2 << 18L))), ((void *)0));
    cid->id_len = 0;
    return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicTypes
