import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509D2

open C99

c_tu_begin sourceTU "crypto/x509/x509_d2.c"

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void ERR_clear_error(void);

c_proto X509_LOOKUP * X509_STORE_add_lookup(X509_STORE * xs, X509_LOOKUP_METHOD * m);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_hash_dir(void);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_file(void);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_store(void);

c_proto int X509_LOOKUP_ctrl(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret);

c_proto int X509_LOOKUP_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_path(X509_STORE * xs, const char * path);

c_proto int X509_STORE_load_file_ex(X509_STORE * xs, const char * file, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_store_ex(X509_STORE * xs, const char * store, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_locations_ex(X509_STORE * xs, const char * file, const char * dir, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_set_default_paths_ex(X509_STORE * xs, OSSL_LIB_CTX * libctx, const char * propq);

c_fn int X509_STORE_set_default_paths_ex(X509_STORE * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_LOOKUP * lookup;
  lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_file());
  if (lookup == ((void *)0))
    return 0;
  X509_LOOKUP_ctrl_ex((lookup), 1, (((void *)0)), (long)(3), ((void *)0), (libctx), (propq));
  lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_hash_dir());
  if (lookup == ((void *)0))
    return 0;
  X509_LOOKUP_ctrl((lookup), 2, (((void *)0)), (long)(3), ((void *)0));
  lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_store());
  if (lookup == ((void *)0))
    return 0;
  X509_LOOKUP_ctrl_ex((lookup), 3, (((void *)0)), 0, ((void *)0), (libctx), (propq));
  ERR_clear_error();
  return 1;
}

c_fn int X509_STORE_set_default_paths(X509_STORE * ctx) {
  return X509_STORE_set_default_paths_ex(ctx, ((void *)0), ((void *)0));
}

c_fn int X509_STORE_load_file_ex(X509_STORE * ctx, const char * file, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_LOOKUP * lookup;
  if (file == ((void *)0) || (lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_file())) == ((void *)0) || X509_LOOKUP_ctrl_ex((lookup), 1, (file), (long)(1), ((void *)0), (libctx), (propq)) <= 0)
    return 0;
  return 1;
}

c_fn int X509_STORE_load_file(X509_STORE * ctx, const char * file) {
  return X509_STORE_load_file_ex(ctx, file, ((void *)0), ((void *)0));
}

c_fn int X509_STORE_load_path(X509_STORE * ctx, const char * path) {
  X509_LOOKUP * lookup;
  if (path == ((void *)0) || (lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_hash_dir())) == ((void *)0) || X509_LOOKUP_ctrl((lookup), 2, (path), (long)(1), ((void *)0)) <= 0)
    return 0;
  return 1;
}

c_fn int X509_STORE_load_store_ex(X509_STORE * ctx, const char * uri, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_LOOKUP * lookup;
  if (uri == ((void *)0) || (lookup = X509_STORE_add_lookup(ctx, X509_LOOKUP_store())) == ((void *)0) || X509_LOOKUP_ctrl_ex((lookup), 3, (uri), 0, ((void *)0), (libctx), (propq)) == 0)
    return 0;
  return 1;
}

c_fn int X509_STORE_load_store(X509_STORE * ctx, const char * uri) {
  return X509_STORE_load_store_ex(ctx, uri, ((void *)0), ((void *)0));
}

c_fn int X509_STORE_load_locations_ex(X509_STORE * ctx, const char * file, const char * path, OSSL_LIB_CTX * libctx, const char * propq) {
  if (file == ((void *)0) && path == ((void *)0))
    return 0;
  if (file != ((void *)0) && !X509_STORE_load_file_ex(ctx, file, libctx, propq))
    return 0;
  if (path != ((void *)0) && !X509_STORE_load_path(ctx, path))
    return 0;
  return 1;
}

c_fn int X509_STORE_load_locations(X509_STORE * ctx, const char * file, const char * path) {
  return X509_STORE_load_locations_ex(ctx, file, path, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509D2
