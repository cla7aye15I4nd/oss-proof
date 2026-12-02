import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemOth

open C99

c_tu_begin sourceTU "crypto/pem/pem_oth.c"

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_fn void * PEM_ASN1_read_bio(d2i_of_void * d2i, const char * name, BIO * bp, void * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  char * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), name, bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_oth.c", 33, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_oth.c", 34);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemOth
