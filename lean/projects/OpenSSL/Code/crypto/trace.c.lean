import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Trace

open C99

c_tu_begin sourceTU "crypto/trace.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_typedef size_t (*OSSL_trace_cb)(const char *, size_t, int, int, void *);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_struct trace_category_st {
  const char *const name;
  const int num;
};

c_global static const struct trace_category_st trace_categories[19] = {
  { "ALL", 0 }, { "TRACE", 1 }, { "INIT", 2 }, { "TLS", 3 }, { "TLS_CIPHER", 4 }, { "CONF", 5 }, { "PKCS5V2", 6 }, { "PKCS12_KEYGEN", 7 },
  { "PKCS12_DECRYPT", 8 }, { "X509V3_POLICY", 9 }, { "BN_CTX", 10 }, { "CMP", 11 }, { "STORE", 12 }, { "DECODER", 13 }, { "ENCODER", 14 }, { "REF_COUNT", 15 },
  { "HTTP", 16 }, { "PROVIDER", 17 }, { "QUERY", 18 }
};

c_fn const char * OSSL_trace_get_category_name(int num) {
  if (num < 0 || (size_t)num >= ((sizeof((trace_categories))) / (sizeof(((trace_categories)[0])))))
    return ((void *)0);
  if (!__builtin_expect(!!((trace_categories[num].name != ((void *)0)) != 0), 1) || !__builtin_expect(!!((trace_categories[num].num == num) != 0), 1))
    return ((void *)0);
  return trace_categories[num].name;
}

c_fn int OSSL_trace_get_category_num(const char * name) {
  size_t i;
  if (name == ((void *)0))
    return -1;
  for (i = 0; i < ((sizeof((trace_categories))) / (sizeof(((trace_categories)[0])))); i++)
    if (OPENSSL_strcasecmp(name, trace_categories[i].name) == 0)
      return trace_categories[i].num;
  return -1;
}

c_fn void ossl_trace_cleanup(void) {
}

c_fn int OSSL_trace_set_channel(int category, BIO * channel) {
  return 0;
}

c_fn int OSSL_trace_set_callback(int category, OSSL_trace_cb callback, void * data) {
  return 0;
}

c_fn int OSSL_trace_set_prefix(int category, const char * prefix) {
  return 0;
}

c_fn int OSSL_trace_set_suffix(int category, const char * suffix) {
  return 0;
}

c_fn int OSSL_trace_enabled(int category) {
  int ret = 0;
  return ret;
}

c_fn BIO * OSSL_trace_begin(int category) {
  BIO * channel = ((void *)0);
  return channel;
}

c_fn void OSSL_trace_end(int category, BIO * channel) {
}

c_fn int OSSL_trace_string(BIO * out, int text, int full, const unsigned char * data, size_t size) {
  unsigned char buf[81];
  int len;
  int i;
  if (!full && size > 80) {
    BIO_printf(out, "[len %zu limited to %d]: ", size, 80);
    len = 80;
  } else {
    len = (int)size;
  }
  if (!text) {
    for (i = 0; i < len; i++, data++)
      buf[i] = (char)*data != '\x0a' && (ossl_ctype_check(((int)*data), 64)) ? ' ' : *data;
    if (len == 0 || data[-1] != '\x0a')
      buf[len++] = '\x0a';
    data = buf;
  }
  return BIO_printf(out, "%.*s", len, data);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Trace
