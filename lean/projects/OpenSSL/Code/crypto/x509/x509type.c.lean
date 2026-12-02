import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509type

open C99

c_tu_begin sourceTU "crypto/x509/x509type.c"

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int X509_get_signature_nid(const X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_fn int X509_certificate_type(const X509 * x, const EVP_PKEY * pkey) {
  const EVP_PKEY * pk;
  int ret = 0;
  int i;
  if (x == ((void *)0))
    return 0;
  if (pkey == ((void *)0))
    pk = X509_get0_pubkey(x);
  else
    pk = pkey;
  if (pk == ((void *)0))
    return 0;
  switch (EVP_PKEY_get_id(pk)) {
  case 6:
    ret = 1 | 16;
  ret |= 32;
  break;
  case 912:
    ret = 1 | 16;
  break;
  case 116:
    ret = 2 | 16;
  break;
  case 408:
    ret = 8 | 16 | 64;
  break;
  case 1088:
  case 1087:
    ret = 16;
  break;
  case 28:
    ret = 4 | 64;
  break;
  case 811:
  case 979:
  case 980:
    ret = 64 | 16;
  break;
  default:
    break;
  }
  i = X509_get_signature_nid(x);
  if (i && OBJ_find_sigid_algs(i, ((void *)0), &i)) {
    switch (i) {
    case 6:
    case 19:
      ret |= 256;
    break;
    case 116:
    case 67:
      ret |= 512;
    break;
    case 408:
      ret |= 1024;
    break;
    default:
      break;
    }
  }
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509type
