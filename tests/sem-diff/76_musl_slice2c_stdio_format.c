#define _GNU_SOURCE
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_exit_order = 0;

static void on_exit_first(void) {
  g_exit_order = g_exit_order * 10 + 1;
  printf("atexit:%d\n", g_exit_order);
}

static void on_exit_second(void) {
  g_exit_order = g_exit_order * 10 + 2;
}

static int wrap_vsnprintf(char *buf, size_t n, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vsnprintf(buf, n, fmt, ap);
  va_end(ap);
  return r;
}

static int wrap_vsscanf(const char *s, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vsscanf(s, fmt, ap);
  va_end(ap);
  return r;
}

int main(void) {
  /* 1. snprintf / vsnprintf / sprintf / asprintf */
  char buf[128];
  int n = snprintf(buf, sizeof(buf), "%-6s:%04d:%#x:%.2f:%%", "musl", 42, 0x2a, 3.25);
  if (n <= 0 || strcmp(buf, "musl  :0042:0x2a:3.25:%") != 0) return 1;

  char trunc[8];
  int tn = wrap_vsnprintf(trunc, sizeof(trunc), "hello-%lld", (long long)123456);
  if (tn != 12 || strcmp(trunc, "hello-1") != 0) return 2;

  char sp[32];
  int sn = sprintf(sp, "%u-%c-%o", 99u, 'Z', 075u);
  if (sn != 7 || strcmp(sp, "99-Z-75") != 0) return 3;

  char *ap = NULL;
  int an = asprintf(&ap, "dyn=%s/%d", "ok", 77);
  if (an != 9 || !ap || strcmp(ap, "dyn=ok/77") != 0) return 4;
  free(ap);

  /* 2. sscanf / vsscanf */
  int a = 0;
  unsigned int hx = 0;
  char tok[16] = {0};
  int m1 = sscanf("  -17  0x1f  alpha", "%d %x %15s", &a, &hx, tok);
  if (m1 != 3 || a != -17 || hx != 0x1fu || strcmp(tok, "alpha") != 0) return 5;

  double dv = 0.0;
  int pos = 0;
  int m2 = wrap_vsscanf("val=2.50!", "val=%lf%n", &dv, &pos);
  if (m2 != 1 || dv < 2.499 || dv > 2.501 || pos != 8) return 6;

  /* 3. fmemopen / fprintf / fseek / ftell / rewind / fread / fwrite / fgets / ungetc / getline */
  char mem[128];
  memset(mem, 0, sizeof(mem));
  FILE *fp = fmemopen(mem, sizeof(mem), "w+");
  if (!fp) return 7;
  if (fprintf(fp, "line1:%d\nline2:%s\n", 10, "two") <= 0) return 8;
  if (fputs("line3\n", fp) < 0) return 9;
  if (fputc('X', fp) != 'X') return 10;
  if (fflush(fp) != 0) return 11;

  long end_pos = ftell(fp);
  if (end_pos <= 0) return 12;
  rewind(fp);
  if (ftell(fp) != 0) return 13;

  int c0 = fgetc(fp);
  if (c0 != 'l') return 14;
  if (ungetc(c0, fp) != 'l') return 15;

  char line[64];
  if (!fgets(line, sizeof(line), fp) || strcmp(line, "line1:10\n") != 0) return 16;

  char *gline = NULL;
  size_t gcap = 0;
  ssize_t glen = getline(&gline, &gcap, fp);
  if (glen != 10 || !gline || strcmp(gline, "line2:two\n") != 0) return 17;
  free(gline);

  char tail[16];
  memset(tail, 0, sizeof(tail));
  size_t got = fread(tail, 1, 7, fp);
  if (got != 7 || memcmp(tail, "line3\nX", 7) != 0) return 18;

  if (fseek(fp, 0, SEEK_SET) != 0) return 19;
  int scanned = 0;
  if (fscanf(fp, "line1:%d", &scanned) != 1 || scanned != 10) return 20;
  if (ferror(fp)) return 21;
  clearerr(fp);
  if (fclose(fp) != 0) return 22;

  /* 4. stdout + atexit LIFO flushing */
  if (atexit(on_exit_first) != 0) return 23;
  if (atexit(on_exit_second) != 0) return 24;
  printf("stdio-ok:%s\n", buf);
  return 0;
}
