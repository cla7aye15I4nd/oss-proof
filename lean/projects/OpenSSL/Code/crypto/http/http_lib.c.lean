import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHttp.HttpLib

open C99

c_tu_begin sourceTU "crypto/http/http_lib.c"


c_typedef unsigned long size_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sscanf(const char * __s, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __asm__(\"__isoc99_sscanf\") __attribute__((nothrow));"

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strpbrk(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strpbrk(const char * __s, const char * __accept);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_parse_url(const char * url, char * * pscheme, char * * puser, char * * phost, char * * pport, int * pport_num, char * * ppath, char * * pquery, char * * pfrag);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto char * ossl_safe_getenv(const char * name);

c_fn static void init_pstring(char * * pstr) {
  if (pstr != ((void *)0)) {
    *pstr = ((void *)0);
  }
}

c_fn static void init_pint(int * pint) {
  if (pint != ((void *)0)) {
    *pint = 0;
  }
}

c_fn static int copy_substring(char * * dest, const char * start, const char * end) {
  return dest == ((void *)0) || (*dest = CRYPTO_strndup(start, end - start, "crypto/http/http_lib.c", 42)) != ((void *)0);
}

c_fn static void free_pstring(char * * pstr) {
  if (pstr != ((void *)0)) {
    CRYPTO_free(*pstr, "crypto/http/http_lib.c", 48);
    *pstr = ((void *)0);
  }
}

c_fn int OSSL_parse_url(const char * url, char * * pscheme, char * * puser, char * * phost, char * * pport, int * pport_num, char * * ppath, char * * pquery, char * * pfrag) {
  const char * p;
  const char * tmp;
  const char * authority_end;
  const char * scheme;
  const char * scheme_end;
  const char * user;
  const char * user_end;
  const char * host;
  const char * host_end;
  const char * port;
  const char * port_end;
  unsigned int portnum = 0;
  const char * path;
  const char * path_end;
  const char * query;
  const char * query_end;
  const char * frag;
  const char * frag_end;
  init_pstring(pscheme);
  init_pstring(puser);
  init_pstring(phost);
  init_pstring(pport);
  init_pint(pport_num);
  init_pstring(ppath);
  init_pstring(pfrag);
  init_pstring(pquery);
  if (url == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/http/http_lib.c", 78, __func__), ERR_set_error)((61), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  scheme = scheme_end = p = url;
  if ((ossl_ctype_check((*p), (1 | 2)))) {
    do {
      if ((ossl_ctype_check((*(p)), (1 | 2))))
        while (*(p) != '\x00' && ((ossl_ctype_check((*(p)), ((1 | 2) | 4))) || strchr("+-.", *(p)) != ((void *)0)))
          (p)++;
    } while (0);
    if (strncmp(p, "://", (sizeof(("://"))) - 1) == 0) {
      scheme_end = p;
      p += (sizeof(("://"))) - 1;
    } else {
      p = url;
    }
  }
  user = user_end = host = p;
  authority_end = strpbrk(p, "/?#");
  if (authority_end == ((void *)0))
    authority_end = p + strlen(p);
  host = memchr(p, '@', authority_end - p);
  if (host != ((void *)0))
    user_end = host++;
  else
    host = p;
  if (host[0] == '[') {
    host_end = memchr(host + 1, ']', authority_end - host - 1);
    if (host_end == ((void *)0))
      goto parse_err;
    p = ++host_end;
  } else {
    host_end = strpbrk(host, ":/?#");
    if (host_end == ((void *)0))
      host_end = host + strlen(host);
    p = host_end;
  }
  port = "0";
  if (*p == ':')
    port = ++p;
  if (sscanf(port, "%u", &portnum) <= 0 || portnum > 65535) {
    (ERR_new(), ERR_set_debug("crypto/http/http_lib.c", 127, __func__), ERR_set_error)(61, 123, "%s", port);
    goto err;
  }
  for (port_end = port; '0' <= *port_end && *port_end <= '9'; port_end++)
    ;
  if (port == p)
    p += port_end - port;
  path = p;
  if (*path != '\x00' && *path != '/' && *path != '?' && *path != '#') {
    (ERR_new(), ERR_set_debug("crypto/http/http_lib.c", 138, __func__), ERR_set_error)((61), (125), ((void *)0));
    goto parse_err;
  }
  path_end = query = query_end = frag = frag_end = path + strlen(path);
  tmp = strchr(p, '?');
  if (tmp != ((void *)0)) {
    p = tmp;
    if (pquery != ((void *)0)) {
      path_end = p;
      query = p + 1;
    }
  }
  tmp = strchr(p, '#');
  if (tmp != ((void *)0)) {
    if (query == path_end)
      path_end = tmp;
    query_end = tmp;
    frag = tmp + 1;
  }
  if (!copy_substring(pscheme, scheme, scheme_end) || !copy_substring(phost, host, host_end) || !copy_substring(pport, port, port_end) || !copy_substring(puser, user, user_end) || !copy_substring(pquery, query, query_end) || !copy_substring(pfrag, frag, frag_end))
    goto err;
  if (pport_num != ((void *)0))
    *pport_num = (int)portnum;
  if (*path == '/') {
    if (!copy_substring(ppath, path, path_end))
      goto err;
  } else
    if (ppath != ((void *)0)) {
      size_t buflen = 1 + path_end - path + 1;
      if ((*ppath = CRYPTO_malloc(buflen, "crypto/http/http_lib.c", 177)) == ((void *)0))
        goto err;
      snprintf(*ppath, buflen, "/%s", path);
    }
  return 1;
  parse_err:
  (ERR_new(), ERR_set_debug("crypto/http/http_lib.c", 184, __func__), ERR_set_error)((61), (101), ((void *)0));
  err:
  free_pstring(pscheme);
  free_pstring(puser);
  free_pstring(phost);
  free_pstring(pport);
  free_pstring(ppath);
  free_pstring(pquery);
  free_pstring(pfrag);
  return 0;
}

c_fn int OSSL_HTTP_parse_url(const char * url, int * pssl, char * * puser, char * * phost, char * * pport, int * pport_num, char * * ppath, char * * pquery, char * * pfrag) {
  char * scheme;
  char * port;
  int ssl = 0;
  int portnum;
  init_pstring(pport);
  if (pssl != ((void *)0))
    *pssl = 0;
  if (!OSSL_parse_url(url, &scheme, puser, phost, &port, pport_num, ppath, pquery, pfrag))
    return 0;
  if (strcmp(scheme, "https") == 0) {
    ssl = 1;
    if (pssl != ((void *)0))
      *pssl = ssl;
  } else
    if (*scheme != '\x00' && strcmp(scheme, "http") != 0) {
      (ERR_new(), ERR_set_debug("crypto/http/http_lib.c", 219, __func__), ERR_set_error)((61), (124), ((void *)0));
      CRYPTO_free(scheme, "crypto/http/http_lib.c", 220);
      CRYPTO_free(port, "crypto/http/http_lib.c", 221);
      goto err;
    }
  CRYPTO_free(scheme, "crypto/http/http_lib.c", 224);
  if (strcmp(port, "0") == 0) {
    CRYPTO_free(port, "crypto/http/http_lib.c", 228);
    port = ssl ? "443" : "80";
    if (!__builtin_expect(!!((sscanf(port, "%d", &portnum) == 1) != 0), 1))
      goto err;
    if (pport_num != ((void *)0))
      *pport_num = portnum;
    if (pport != ((void *)0)) {
      *pport = CRYPTO_strdup(port, "crypto/http/http_lib.c", 235);
      if (*pport == ((void *)0))
        goto err;
    }
  } else {
    if (pport != ((void *)0))
      *pport = port;
    else
      CRYPTO_free(port, "crypto/http/http_lib.c", 243);
  }
  return 1;
  err:
  free_pstring(puser);
  free_pstring(phost);
  free_pstring(ppath);
  free_pstring(pquery);
  free_pstring(pfrag);
  return 0;
}

c_fn static int use_proxy(const char * no_proxy, const char * server) {
  size_t sl;
  const char * found = ((void *)0);
  char host[1025];
  if (!__builtin_expect(!!((server != ((void *)0)) != 0), 1))
    return 0;
  sl = strlen(server);
  if (sl >= 2 && sl < (sizeof((host))) + 2 && server[0] == '[' && server[sl - 1] == ']') {
    sl -= 2;
    strncpy(host, server + 1, sl);
    host[sl] = '\x00';
    server = host;
  }
  if (sl == 0)
    return 1;
  if (no_proxy == ((void *)0))
    no_proxy = ossl_safe_getenv("no_proxy");
  if (no_proxy == ((void *)0))
    no_proxy = ossl_safe_getenv("NO_PROXY");
  if (no_proxy != ((void *)0))
    found = strstr(no_proxy, server);
  while (found != ((void *)0) && ((found != no_proxy && !(ossl_ctype_check((found[-1]), 8)) && found[-1] != ',') || (found[sl] != '\x00' && !(ossl_ctype_check((found[sl]), 8)) && found[sl] != ',')))
    found = strstr(found + 1, server);
  return found == ((void *)0);
}

c_fn const char * OSSL_HTTP_adapt_proxy(const char * proxy, const char * no_proxy, const char * server, int use_ssl) {
  if (proxy == ((void *)0))
    proxy = ossl_safe_getenv(use_ssl ? "https_proxy" : "http_proxy");
  if (proxy == ((void *)0))
    proxy = ossl_safe_getenv(use_ssl ? "HTTPS_PROXY" : "HTTP_PROXY");
  if (proxy == ((void *)0) || *proxy == '\x00' || !use_proxy(no_proxy, server))
    return ((void *)0);
  return proxy;
}

c_tu_end sourceTU

end OpenSSL.CryptoHttp.HttpLib
