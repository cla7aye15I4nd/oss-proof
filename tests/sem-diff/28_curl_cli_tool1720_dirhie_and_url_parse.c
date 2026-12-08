/* Curl CLI test: upstream `curl/tests/tunit/tool1720.c` (--create-dirs path
 * hierarchy split), `tool1621.c` (stripcredentials), and `tests/data/test1260,
 * 1263,1264,1281` (URL scheme/host/port/control-char validation).
 */
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

/* Split path into directory components like `tool_dirhie.c:create_dir_hierarchy` */
static int count_dir_components(const char *path, char *out_joined, size_t out_cap) {
  size_t len = strlen(path);
  char *buf = (char *)malloc(len + 1);
  if (!buf) return -1;
  memcpy(buf, path, len + 1);

  int count = 0;
  size_t pos = 0;
  char *p = buf;
  while (*p) {
    while (*p == '/') p++;
    if (!*p) break;
    char *slash = strchr(p, '/');
    if (!slash) break; /* final filename, not a directory */
    size_t seglen = (size_t)(slash - p);
    if (pos + seglen + 2 < out_cap) {
      if (count > 0) out_joined[pos++] = '|';
      memcpy(out_joined + pos, p, seglen);
      pos += seglen;
      out_joined[pos] = '\0';
    }
    count++;
    p = slash + 1;
  }
  if (count == 0 && out_cap > 0) out_joined[0] = '\0';
  free(buf);
  return count;
}

/* Portable substring finder for "://" */
static const char *find_scheme_sep(const char *s) {
  for (; *s; s++) {
    if (s[0] == ':' && s[1] == '/' && s[2] == '/') return s;
  }
  return NULL;
}

/* Strip user:pass@ from URL like `tool_urlglob` / `tool1621:stripcredentials` */
static int strip_credentials(const char *url, char *out, size_t cap) {
  const char *scheme_end = find_scheme_sep(url);
  if (!scheme_end) return -1;
  const char *auth = scheme_end + 3;
  const char *path = strchr(auth, '/');
  const char *at = strchr(auth, '@');
  if (at && (!path || at < path)) {
    size_t pre = (size_t)(auth - url);
    size_t tail = strlen(at + 1);
    if (pre + tail + 1 > cap) return -2;
    memcpy(out, url, pre);
    memcpy(out + pre, at + 1, tail + 1);
    return 1;
  }
  size_t n = strlen(url);
  if (n + 1 > cap) return -2;
  memcpy(out, url, n + 1);
  return 0;
}

/* Validate URL port & control chars (tests/data/test1263, 1264, 1281) */
static int validate_url(const char *url) {
  for (const unsigned char *c = (const unsigned char *)url; *c; c++) {
    if (*c < 0x20 || *c == 0x7f) return 3; /* CURLE_URL_MALFORMAT */
  }
  const char *sep = find_scheme_sep(url);
  if (!sep || sep == url) return 3;
  const char *host = sep + 3;
  if (*host == '\0' || *host == '/') return 3;
  const char *slash = strchr(host, '/');
  const char *colon = strchr(host, ':');
  if (colon && (!slash || colon < slash)) {
    const char *p = colon + 1;
    if (*p == '\0' || p == slash) return 3;
    int port = 0;
    while (*p && p != slash) {
      if (*p < '0' || *p > '9') return 3;
      port = port * 10 + (*p - '0');
      if (port > 65535) return 3;
      p++;
    }
    if (port == 0) return 3;
  }
  return 0;
}

int main(void) {
  /* 1. tool1720: directory hierarchy components */
  char joined[64];
  if (count_dir_components("a/b/c/file.txt", joined, sizeof(joined)) != 3) return 1;
  if (strcmp(joined, "a|b|c") != 0) return 2;
  if (count_dir_components("/var//tmp/out.bin", joined, sizeof(joined)) != 2) return 3;
  if (strcmp(joined, "var|tmp") != 0) return 4;
  if (count_dir_components("plain.txt", joined, sizeof(joined)) != 0) return 5;

  /* 2. tool1621: stripcredentials */
  char clean[128];
  if (strip_credentials("https://user:secret@example.com/a@b", clean, sizeof(clean)) != 1) return 6;
  if (strcmp(clean, "https://example.com/a@b") != 0) return 7;
  if (strip_credentials("http://example.com/path@x", clean, sizeof(clean)) != 0) return 8;
  if (strcmp(clean, "http://example.com/path@x") != 0) return 9;

  /* 3. test1263/1264/1281: URL validation */
  if (validate_url("http://example.com:8080/ok") != 0) return 10;
  if (validate_url("http://example.com:65536/badport") != 3) return 11;
  if (validate_url("http://example.com:abc/badport") != 3) return 12;
  if (validate_url("http://example.com/bad\r\n") != 3) return 13;
  if (validate_url("://nohost") != 3) return 14;
  return 0;
}
