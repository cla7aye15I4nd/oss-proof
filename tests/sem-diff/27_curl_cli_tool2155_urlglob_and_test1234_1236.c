/* Curl CLI test: upstream `curl/tests/tunit/tool2155.c` + `tests/data/test1234,1236`
 * Exercises URL globbing (`{a,b,c}`, `[a-g:2]`, escaped `\,`, Cartesian product
 * count with `__builtin_mul_overflow` guard, and `strpbrk` delimiter scanning)
 * plus heap growth via `realloc`.
 */
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

enum GlobKind { GK_LIT = 0, GK_SET = 1, GK_CHAR_RANGE = 2 };

struct GlobPart {
  enum GlobKind kind;
  char *items[8];
  int count;
  int idx;
  char lo, hi;
  int step;
};

struct DynBuf {
  char *buf;
  size_t len;
  size_t cap;
};

static int db_append(struct DynBuf *db, const char *s, size_t n) {
  if (db->len + n + 1 > db->cap) {
    size_t ncap = db->cap ? db->cap * 2 : 16;
    while (ncap < db->len + n + 1) ncap *= 2;
    char *nb = (char *)realloc(db->buf, ncap);
    if (!nb) return -1;
    db->buf = nb;
    db->cap = ncap;
  }
  memcpy(db->buf + db->len, s, n);
  db->len += n;
  db->buf[db->len] = '\0';
  return 0;
}

static char *dup_n(const char *s, size_t n) {
  char *p = (char *)malloc(n + 1);
  if (!p) return NULL;
  memcpy(p, s, n);
  p[n] = '\0';
  return p;
}

static int parse_glob(const char *pat, struct GlobPart *parts, int *nparts, int64_t *total) {
  int np = 0;
  int64_t mult = 1;
  const char *p = pat;
  while (*p && np < 8) {
    if (*p == '{') {
      p++;
      parts[np].kind = GK_SET;
      parts[np].count = 0;
      parts[np].idx = 0;
      struct DynBuf cur = { NULL, 0, 0 };
      int closed = 0;
      while (*p) {
        if (*p == '\\' && p[1] != '\0') {
          if (db_append(&cur, p + 1, 1) != 0) { free(cur.buf); return -1; }
          p += 2;
        } else if (*p == ',' || *p == '}') {
          if (parts[np].count >= 8) { free(cur.buf); return -1; }
          parts[np].items[parts[np].count++] = dup_n(cur.buf ? cur.buf : "", cur.len);
          cur.len = 0;
          if (*p == '}') { closed = 1; p++; break; }
          p++;
        } else {
          if (db_append(&cur, p, 1) != 0) { free(cur.buf); return -1; }
          p++;
        }
      }
      free(cur.buf);
      if (!closed || parts[np].count == 0) return -1;
      if (__builtin_mul_overflow(mult, (int64_t)parts[np].count, &mult)) return -2;
      np++;
    } else if (*p == '[') {
      if (p[1] == '\0' || p[2] != '-' || p[3] == '\0') return -1;
      char lo = p[1], hi = p[3];
      int step = 1;
      const char *q = p + 4;
      if (*q == ':') {
        q++;
        if (*q < '1' || *q > '9') return -1;
        step = *q - '0';
        q++;
      }
      if (*q != ']' || lo > hi) return -1;
      parts[np].kind = GK_CHAR_RANGE;
      parts[np].lo = lo;
      parts[np].hi = hi;
      parts[np].step = step;
      parts[np].count = ((int)(hi - lo) / step) + 1;
      parts[np].idx = 0;
      if (__builtin_mul_overflow(mult, (int64_t)parts[np].count, &mult)) return -2;
      np++;
      p = q + 1;
    } else {
      const char *next = strpbrk(p, "{[");
      size_t span = next ? (size_t)(next - p) : strlen(p);
      parts[np].kind = GK_LIT;
      parts[np].items[0] = dup_n(p, span);
      parts[np].count = 1;
      parts[np].idx = 0;
      np++;
      p += span;
    }
  }
  *nparts = np;
  *total = mult;
  return 0;
}

static void free_parts(struct GlobPart *parts, int nparts) {
  for (int i = 0; i < nparts; i++) {
    if (parts[i].kind != GK_CHAR_RANGE) {
      for (int j = 0; j < parts[i].count; j++) free(parts[i].items[j]);
    }
  }
}

static char *render_cur(struct GlobPart *parts, int nparts) {
  struct DynBuf db = { NULL, 0, 0 };
  for (int i = 0; i < nparts; i++) {
    if (parts[i].kind == GK_CHAR_RANGE) {
      char c = (char)(parts[i].lo + parts[i].idx * parts[i].step);
      if (db_append(&db, &c, 1) != 0) { free(db.buf); return NULL; }
    } else {
      const char *s = parts[i].items[parts[i].idx];
      if (db_append(&db, s, strlen(s)) != 0) { free(db.buf); return NULL; }
    }
  }
  return db.buf;
}

static int advance(struct GlobPart *parts, int nparts) {
  for (int i = nparts - 1; i >= 0; i--) {
    parts[i].idx++;
    if (parts[i].idx < parts[i].count) return 1;
    parts[i].idx = 0;
  }
  return 0;
}

int main(void) {
  struct GlobPart parts[8];
  int nparts = 0;
  int64_t total = 0;

  /* 1. tool2155: escaped comma + char range with step */
  if (parse_glob("http://h/{a\\,b,c}/[a-e:2]", parts, &nparts, &total) != 0) return 1;
  if (total != 6) { free_parts(parts, nparts); return 2; }
  const char *exp[6] = {
    "http://h/a,b/a", "http://h/a,b/c", "http://h/a,b/e",
    "http://h/c/a",   "http://h/c/c",   "http://h/c/e"
  };
  for (int i = 0; i < 6; i++) {
    char *u = render_cur(parts, nparts);
    if (!u || strcmp(u, exp[i]) != 0) { free(u); free_parts(parts, nparts); return 10 + i; }
    free(u);
    int more = advance(parts, nparts);
    if ((i < 5 && !more) || (i == 5 && more)) { free_parts(parts, nparts); return 20 + i; }
  }
  free_parts(parts, nparts);

  /* 2. test1234 / tool2155: unclosed brace error */
  memset(parts, 0, sizeof(parts));
  if (parse_glob("http://h/{a,b", parts, &nparts, &total) == 0) {
    free_parts(parts, nparts);
    return 30;
  }
  free_parts(parts, nparts);
  return 0;
}
