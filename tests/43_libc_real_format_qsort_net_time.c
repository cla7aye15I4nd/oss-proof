#define _GNU_SOURCE
#include <arpa/inet.h>
#include <ctype.h>
#include <fnmatch.h>
#include <regex.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <time.h>

static int cmp_i32(const void *a, const void *b) {
  int x = *(const int *)a;
  int y = *(const int *)b;
  return (x > y) - (x < y);
}

int main(void) {
  /* 1. Real snprintf + sscanf + printf (G7 stdout diff) */
  char buf[128];
  int n = snprintf(buf, sizeof(buf), "k=%04d hex=%#x s=%.3s f=%.2f", 42, 0x2a, "curl!", 3.25);
  if (n <= 0) return 1;
  int v1 = 0;
  unsigned int v2 = 0;
  char tag[16] = {0};
  double fv = 0.0;
  if (sscanf(buf, "k=%d hex=%x s=%15s f=%lf", &v1, &v2, tag, &fv) != 4) return 2;
  if (v1 != 42 || v2 != 0x2a || strcmp(tag, "cur") != 0 || fv < 3.24 || fv > 3.26) return 3;

  /* 2. Real qsort + bsearch with C function-pointer callback */
  int arr[7] = {9, -3, 42, 0, 7, 7, -10};
  qsort(arr, 7, sizeof(int), cmp_i32);
  for (int i = 1; i < 7; i++) {
    if (arr[i - 1] > arr[i]) return 4;
  }
  int key = 42;
  int *found = (int *)bsearch(&key, arr, 7, sizeof(int), cmp_i32);
  if (!found || *found != 42) return 5;

  /* 3. Real inet_pton / inet_ntop (IPv4 + IPv6) + htons */
  unsigned char ip4[4] = {0};
  char ip4s[32] = {0};
  if (inet_pton(AF_INET, "127.0.0.1", ip4) != 1) return 6;
  if (!inet_ntop(AF_INET, ip4, ip4s, sizeof(ip4s)) || strcmp(ip4s, "127.0.0.1") != 0) return 7;
  unsigned char ip6[16] = {0};
  char ip6s[64] = {0};
  if (inet_pton(AF_INET6, "2001:db8::1", ip6) != 1) return 8;
  if (!inet_ntop(AF_INET6, ip6, ip6s, sizeof(ip6s)) || strcmp(ip6s, "2001:db8::1") != 0) return 9;
  if (htons(0x1234) != 0x3412) return 10;

  /* 4. Real Gregorian gmtime_r / timegm / strftime */
  time_t t0 = 1700000000;
  struct tm tmv;
  if (!gmtime_r(&t0, &tmv)) return 11;
  char tbuf[64] = {0};
  if (strftime(tbuf, sizeof(tbuf), "%Y-%m-%dT%H:%M:%SZ", &tmv) == 0) return 12;
  if (strcmp(tbuf, "2023-11-14T22:13:20Z") != 0) return 13;
  if (timegm(&tmv) != t0) return 14;

  /* 5. Real regex + fnmatch */
  regex_t re;
  regmatch_t pm[2];
  if (regcomp(&re, "http://([a-z]+)", REG_EXTENDED) != 0) return 15;
  if (regexec(&re, "url=http://example/ok", 2, pm, 0) != 0) {
    regfree(&re);
    return 16;
  }
  regfree(&re);
  if (pm[1].rm_so != 11 || pm[1].rm_eo != 18) return 17;
  if (fnmatch("*.example.com", "api.example.com", 0) != 0) return 18;
  if (fnmatch("*.example.com", "api.other.org", 0) == 0) return 19;

  /* 6. Real fmemopen + fprintf + fseek + fread + fclose */
  char membuf[64] = {0};
  FILE *fp = fmemopen(membuf, sizeof(membuf), "w+");
  if (!fp) return 20;
  if (fprintf(fp, "hi:%d", arr[6]) != 5) return 21;
  if (fseek(fp, 0, SEEK_SET) != 0) return 22;
  char rbuf[16] = {0};
  size_t got = fread(rbuf, 1, 5, fp);
  fclose(fp);
  if (got != 5 || strcmp(rbuf, "hi:42") != 0) return 23;

  /* 7. strtol + ctype + strcasecmp */
  char *endp = NULL;
  long parsed = strtol("  -0x1f!", &endp, 0);
  if (parsed != -31 || !endp || *endp != '!') return 24;
  if (!isdigit((unsigned char)'7') || tolower((unsigned char)'Q') != 'q') return 25;
  if (strcasecmp("HeLLo", "hello") != 0) return 26;

  printf("%s|%s|%s|%s\n", buf, ip6s, tbuf, rbuf);
  return 0;
}
