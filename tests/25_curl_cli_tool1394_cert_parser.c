/* Curl CLI test: upstream `curl/tests/tunit/tool1394.c` (-E / --cert parser).
 * Directly adapts `parse_cert_parameter` from `curl/src/tool_getparam.c` and
 * runs all 16 POSIX vectors from `curl/tests/tunit/tool1394.c`!
 */
#include <stdlib.h>
#include <string.h>
#include <stddef.h>

static int ascii_strncaseeq(const char *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) {
    unsigned char ca = (unsigned char)a[i];
    unsigned char cb = (unsigned char)b[i];
    if (ca >= 'A' && ca <= 'Z') ca = (unsigned char)(ca - 'A' + 'a');
    if (cb >= 'A' && cb <= 'Z') cb = (unsigned char)(cb - 'A' + 'a');
    if (ca != cb) return 0;
    if (ca == '\0') return 1;
  }
  return 1;
}

static char *dup_str(const char *s) {
  size_t n = strlen(s) + 1;
  char *p = (char *)malloc(n);
  if (p) memcpy(p, s, n);
  return p;
}

static int parse_cert_parameter(const char *cert_parameter,
                                char **certname,
                                char **passphrase) {
  size_t param_length = strlen(cert_parameter);
  size_t span;
  const char *param_place = NULL;
  char *certname_place = NULL;
  *certname = NULL;
  *passphrase = NULL;

  if (param_length == 0) return 0;

  if (ascii_strncaseeq(cert_parameter, "pkcs11:", 7)) {
    *certname = dup_str(cert_parameter);
    return *certname ? 0 : 1;
  }

  *certname = (char *)malloc(param_length + 1);
  if (!*certname) return 1;
  certname_place = *certname;
  param_place = cert_parameter;

  while (*param_place) {
    span = strcspn(param_place, ":\\");
    memcpy(certname_place, param_place, span);
    param_place += span;
    certname_place += span;
    switch (*param_place) {
    case '\0':
      break;
    case '\\':
      param_place++;
      switch (*param_place) {
      case '\0':
        *certname_place++ = '\\';
        break;
      case '\\':
        *certname_place++ = '\\';
        param_place++;
        break;
      case ':':
        *certname_place++ = ':';
        param_place++;
        break;
      default:
        *certname_place++ = '\\';
        *certname_place++ = *param_place;
        param_place++;
        break;
      }
      break;
    case ':':
      param_place++;
      if (*param_place) {
        *passphrase = dup_str(param_place);
        if (!*passphrase) {
          free(*certname);
          *certname = NULL;
          return 1;
        }
      }
      goto done;
    }
  }
done:
  *certname_place = '\0';
  return 0;
}

struct cert_vec {
  const char *param;
  const char *cert;
  const char *passwd;
};

int main(void) {
  static const struct cert_vec values[] = {
    {"foo:bar:baz",        "foo",            "bar:baz"},
    {"foo\\:bar:baz",      "foo:bar",        "baz"},
    {"foo\\\\:bar:baz",    "foo\\",          "bar:baz"},
    {"foo:bar\\:baz",      "foo",            "bar\\:baz"},
    {"foo:bar\\\\:baz",    "foo",            "bar\\\\:baz"},
    {"foo\\bar\\baz",      "foo\\bar\\baz",  NULL},
    {"foo\\\\bar\\\\baz",  "foo\\bar\\baz",  NULL},
    {"foo\\",              "foo\\",          NULL},
    {"foo\\\\",            "foo\\",          NULL},
    {"foo:bar\\",          "foo",            "bar\\"},
    {"foo:bar\\\\",        "foo",            "bar\\\\"},
    {"foo:bar:",           "foo",            "bar:"},
    {"foo\\::bar\\:",      "foo:",           "bar\\:"},
    {"pkcs11:foobar",      "pkcs11:foobar",  NULL},
    {"PKCS11:foobar",      "PKCS11:foobar",  NULL},
    {"PkCs11:foobar",      "PkCs11:foobar",  NULL},
    {NULL, NULL, NULL}
  };

  for (int i = 0; values[i].param != NULL; i++) {
    char *cert = NULL;
    char *pass = NULL;
    int err = parse_cert_parameter(values[i].param, &cert, &pass);
    if (err != 0) { free(cert); free(pass); return 10 + i; }
    if (!cert || strcmp(cert, values[i].cert) != 0) { free(cert); free(pass); return 30 + i; }
    if (values[i].passwd) {
      if (!pass || strcmp(pass, values[i].passwd) != 0) { free(cert); free(pass); return 50 + i; }
    } else {
      if (pass != NULL) { free(cert); free(pass); return 70 + i; }
    }
    free(cert);
    free(pass);
  }
  return 0;
}
