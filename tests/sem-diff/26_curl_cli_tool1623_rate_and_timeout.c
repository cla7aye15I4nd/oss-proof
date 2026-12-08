/* Curl CLI test: upstream `curl/tests/tunit/tool1623.c` + `tests/data/test1269,1409,1410`
 * Exercises curl's `--limit-rate` (`GetSizeParameter`) and `--max-time` /
 * `--connect-timeout` (`secs2ms`) fixed-point decimal/unit/overflow parsers
 * on exact upstream `tool1623.c` vectors (including INT64_MAX boundary checks!).
 */
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum ParamErr {
  P_OK = 0,
  P_BAD_USE = 1,
  P_BAD_NUM = 2,
  P_TOO_LARGE = 3
};

static int parse_u64_prefix(const char **sp, int64_t *out, int64_t maxv) {
  const char *p = *sp;
  if (*p < '0' || *p > '9') return P_BAD_NUM;
  int64_t acc = 0;
  while (*p >= '0' && *p <= '9') {
    int d = *p - '0';
    if (acc > (maxv - d) / 10) return P_TOO_LARGE;
    acc = acc * 10 + d;
    p++;
  }
  *sp = p;
  *out = acc;
  return P_OK;
}

static int get_size_param(const char *arg, int64_t *val) {
  const char *p = arg;
  int64_t whole = 0;
  int err = parse_u64_prefix(&p, &whole, INT64_MAX);
  if (err != P_OK) return err;

  int64_t frac = 0;
  int64_t frac_scale = 1;
  int has_frac = 0;
  if (*p == '.') {
    has_frac = 1;
    p++;
    if (*p < '0' || *p > '9') return P_BAD_USE;
    while (*p >= '0' && *p <= '9') {
      if (frac_scale < 1000000000LL) {
        frac = frac * 10 + (*p - '0');
        frac_scale *= 10;
      }
      p++;
    }
  }

  int64_t mult = 1;
  char u = *p;
  if (u != '\0') {
    if (p[1] != '\0') return P_BAD_USE;
    switch (u) {
    case 'b': case 'B': mult = 1LL; break;
    case 'k': case 'K': mult = 1024LL; break;
    case 'm': case 'M': mult = 1024LL * 1024LL; break;
    case 'g': case 'G': mult = 1024LL * 1024LL * 1024LL; break;
    case 't': case 'T': mult = 1024LL * 1024LL * 1024LL * 1024LL; break;
    case 'p': case 'P': mult = 1024LL * 1024LL * 1024LL * 1024LL * 1024LL; break;
    default: return P_BAD_USE;
    }
  }
  if (has_frac && mult == 1LL) return P_BAD_USE;

  int64_t total = 0;
  if (__builtin_mul_overflow(whole, mult, &total)) return P_TOO_LARGE;
  if (has_frac) {
    /* Exact 128-bit fractional contribution (frac * mult) / frac_scale */
    __int128 add = ((__int128)frac * (__int128)mult) / (__int128)frac_scale;
    if (add > (__int128)(INT64_MAX - total)) return P_TOO_LARGE;
    total += (int64_t)add;
  }
  *val = total;
  return P_OK;
}

static int secs2ms(int64_t *ms, const char *arg) {
  const char *p = arg;
  int64_t sec = 0;
  int err = parse_u64_prefix(&p, &sec, (INT64_MAX - 999LL) / 1000LL);
  if (err != P_OK) return P_BAD_NUM;
  int64_t frac_ms = 0;
  if (*p == '.') {
    p++;
    if (*p < '0' || *p > '9') return P_BAD_NUM;
    int64_t place = 100;
    while (*p >= '0' && *p <= '9') {
      if (place >= 1) {
        frac_ms += (*p - '0') * place;
        place /= 10;
      }
      p++;
    }
  }
  if (*p != '\0') return P_BAD_NUM;
  if (sec > (INT64_MAX - frac_ms) / 1000LL) return P_BAD_NUM;
  *ms = sec * 1000LL + frac_ms;
  return P_OK;
}

struct size_vec { const char *in; int64_t out; int err; };
struct sec_vec  { const char *in; int64_t ms;  int err; };

int main(void) {
  static const struct size_vec sv[] = {
    { "0", 0, P_OK },
    { "00000000000000000010", 10, P_OK },
    { "99B", 99, P_OK },
    { "1k", 1024, P_OK },
    { "20M", 20971520LL, P_OK },
    { "30G", 32212254720LL, P_OK },
    { "40T", 43980465111040LL, P_OK },
    { "50P", 56294995342131200LL, P_OK },
    { "1.1k", 1126, P_OK },
    { "22.1m", 23173529LL, P_OK },
    { "8191P", 9222246136947933184LL, P_OK },
    { "8192P", 0, P_TOO_LARGE },
    { "9223372036854775807", 9223372036854775807LL, P_OK },
    { "9223372036854775808", 0, P_TOO_LARGE },
    { "3.4", 0, P_BAD_USE },
    { "3.14b", 0, P_BAD_USE },
    { "2,2k", 0, P_BAD_USE },
    { "-2", 0, P_BAD_NUM },
    { "a", 0, P_BAD_NUM },
    { NULL, 0, P_OK }
  };
  for (int i = 0; sv[i].in; i++) {
    int64_t out = 0;
    int e = get_size_param(sv[i].in, &out);
    if (e != sv[i].err) return 1 + i;
    if (e == P_OK && out != sv[i].out) return 30 + i;
  }

  static const struct sec_vec tv[] = {
    { "0", 0, P_OK },
    { "1", 1000, P_OK },
    { "1.5", 1500, P_OK },
    { "0.25", 250, P_OK },
    { "0.001", 1, P_OK },
    { "9223372036854774", 9223372036854774000LL, P_OK },
    { "9223372036854775", 0, P_BAD_NUM },
    { "2m", 0, P_BAD_NUM },
    { "1.5abc", 0, P_BAD_NUM },
    { "1.", 0, P_BAD_NUM },
    { "-4", 0, P_BAD_NUM },
    { "", 0, P_BAD_NUM },
    { NULL, 0, P_OK }
  };
  for (int i = 0; tv[i].in; i++) {
    int64_t ms = 0;
    int e = secs2ms(&ms, tv[i].in);
    if (e != tv[i].err) return 60 + i;
    if (e == P_OK && ms != tv[i].ms) return 90 + i;
  }
  return 0;
}
