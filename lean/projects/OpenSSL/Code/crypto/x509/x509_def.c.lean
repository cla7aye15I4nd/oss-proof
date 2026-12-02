import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Def

open C99

c_tu_begin sourceTU "crypto/x509/x509_def.c"

c_fn const char * X509_get_default_private_dir(void) {
  return "/usr/local/ssl/private";
}

c_fn const char * X509_get_default_cert_area(void) {
  return "/usr/local/ssl";
}

c_fn const char * X509_get_default_cert_dir(void) {
  return "/usr/local/ssl/certs";
}

c_fn const char * X509_get_default_cert_file(void) {
  return "/usr/local/ssl/cert.pem";
}

c_fn const char * X509_get_default_cert_dir_env(void) {
  return "SSL_CERT_DIR";
}

c_fn const char * X509_get_default_cert_file_env(void) {
  return "SSL_CERT_FILE";
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Def
