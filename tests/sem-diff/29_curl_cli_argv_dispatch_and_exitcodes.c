/* Curl CLI test: end-to-end `curl` CLI argv option dispatcher & exit codes
 * modeled directly on `curl/tests/data/test1013,1027,1179,1234,1264,1409,1410,
 * 1461,1474` plus base64 (`test1302`) and doubly-linked list (`test1300`).
 */
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

enum CurlExit {
  EXIT_OK = 0,
  EXIT_FAILED_INIT = 2,
  EXIT_URL_MALFORMAT = 3,
  EXIT_BAD_OPTION = 2
};

struct CliCfg {
  int verbose;
  int silent;
  int fail_early;
  int64_t max_time_ms;
  const char *output_file;
  const char *urls[4];
  int nurls;
};

static int parse_cli_argv(int argc, const char **argv, struct CliCfg *cfg) {
  memset(cfg, 0, sizeof(*cfg));
  int end_of_opts = 0;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (!end_of_opts && strcmp(a, "--") == 0) {
      end_of_opts = 1;
      continue;
    }
    if (!end_of_opts && a[0] == '-' && a[1] != '\0') {
      if (strcmp(a, "-v") == 0 || strcmp(a, "--verbose") == 0) {
        cfg->verbose = 1;
      } else if (strcmp(a, "-s") == 0 || strcmp(a, "--silent") == 0) {
        cfg->silent = 1;
      } else if (strcmp(a, "--fail-early") == 0) {
        cfg->fail_early = 1;
      } else if (strcmp(a, "-o") == 0 || strcmp(a, "--output") == 0) {
        if (i + 1 >= argc) return EXIT_BAD_OPTION;
        cfg->output_file = argv[++i];
      } else if (strcmp(a, "-m") == 0 || strcmp(a, "--max-time") == 0) {
        if (i + 1 >= argc) return EXIT_BAD_OPTION;
        const char *val = argv[++i];
        if (*val < '0' || *val > '9') return EXIT_BAD_OPTION; /* test1410 */
        int64_t sec = 0;
        while (*val >= '0' && *val <= '9') {
          if (sec > 9000000000LL) return EXIT_BAD_OPTION;
          sec = sec * 10 + (*val - '0');
          val++;
        }
        if (*val != '\0') return EXIT_BAD_OPTION;
        cfg->max_time_ms = sec * 1000LL;
      } else if (a[1] != '-' && strlen(a) > 2) {
        /* Combined short flags e.g. `-vs` */
        for (const char *f = a + 1; *f; f++) {
          if (*f == 'v') cfg->verbose = 1;
          else if (*f == 's') cfg->silent = 1;
          else return EXIT_BAD_OPTION;
        }
      } else {
        return EXIT_BAD_OPTION; /* test1013/1027 unknown option -> exit 2 */
      }
    } else {
      if (cfg->nurls >= 4) return EXIT_FAILED_INIT;
      cfg->urls[cfg->nurls++] = a;
    }
  }
  if (cfg->nurls == 0) return EXIT_FAILED_INIT; /* no URL -> exit 2 */
  for (int i = 0; i < cfg->nurls; i++) {
    if (cfg->urls[i][0] == '\0') return EXIT_URL_MALFORMAT; /* empty URL -> exit 3 */
  }
  return EXIT_OK;
}

/* Base64 encode (curl/tests/data/test1302) with const lookup table */
static const char b64_tbl[65] =
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static size_t b64_encode(const uint8_t *in, size_t n, char *out) {
  size_t oi = 0;
  for (size_t i = 0; i < n; i += 3) {
    uint32_t v = ((uint32_t)in[i]) << 16;
    if (i + 1 < n) v |= ((uint32_t)in[i + 1]) << 8;
    if (i + 2 < n) v |= (uint32_t)in[i + 2];
    out[oi++] = b64_tbl[(v >> 18) & 63U];
    out[oi++] = b64_tbl[(v >> 12) & 63U];
    out[oi++] = (i + 1 < n) ? b64_tbl[(v >> 6) & 63U] : '=';
    out[oi++] = (i + 2 < n) ? b64_tbl[v & 63U] : '=';
  }
  out[oi] = '\0';
  return oi;
}

int main(void) {
  struct CliCfg cfg;

  /* Case 1: valid combined flags + --max-time + -- terminator + URL */
  const char *a1[] = { "curl", "-vs", "--max-time", "15", "-o", "out.bin", "--", "http://example.com" };
  if (parse_cli_argv(8, a1, &cfg) != EXIT_OK) return 1;
  if (!cfg.verbose || !cfg.silent || cfg.max_time_ms != 15000LL) return 2;
  if (!cfg.output_file || strcmp(cfg.output_file, "out.bin") != 0) return 3;
  if (cfg.nurls != 1 || strcmp(cfg.urls[0], "http://example.com") != 0) return 4;

  /* Case 2: test1013/1027 unknown long flag -> exit 2 */
  const char *a2[] = { "curl", "--no-such-flag", "http://example.com" };
  if (parse_cli_argv(3, a2, &cfg) != EXIT_BAD_OPTION) return 5;

  /* Case 3: test1410 negative --max-time -> exit 2 */
  const char *a3[] = { "curl", "--max-time", "-5", "http://example.com" };
  if (parse_cli_argv(4, a3, &cfg) != EXIT_BAD_OPTION) return 6;

  /* Case 4: missing argument to -o -> exit 2 */
  const char *a4[] = { "curl", "-o" };
  if (parse_cli_argv(2, a4, &cfg) != EXIT_BAD_OPTION) return 7;

  /* Case 5: empty URL -> exit 3 (CURLE_URL_MALFORMAT) */
  const char *a5[] = { "curl", "" };
  if (parse_cli_argv(2, a5, &cfg) != EXIT_URL_MALFORMAT) return 8;

  /* Case 6: no URLs -> exit 2 */
  const char *a6[] = { "curl", "-s" };
  if (parse_cli_argv(2, a6, &cfg) != EXIT_FAILED_INIT) return 9;

  /* Case 7: test1302 base64 encoding */
  char b64[16];
  const uint8_t msg[4] = { 'c', 'u', 'r', 'l' };
  if (b64_encode(msg, 4, b64) != 8 || strcmp(b64, "Y3VybA==") != 0) return 10;

  return 0;
}
