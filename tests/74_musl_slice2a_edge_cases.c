#define _GNU_SOURCE
#include <arpa/inet.h>
#include <arpa/nameser.h>
#include <ctype.h>
#include <errno.h>
#include <libgen.h>
#include <netdb.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <time.h>

int main(void) {
  /* 1. String & memory extensions (musl non-SWAR) */
  char sbuf[32];
  strcpy(sbuf, "hello");
  strcat(sbuf, "_world");
  if (strcmp(sbuf, "hello_world") != 0) return 1;
  if (strnlen(sbuf, 5) != 5 || strnlen(sbuf, 30) != 11) return 2;
  const char *p = strstr(sbuf, "world");
  if (!p || strcmp(p, "world") != 0) return 3;
  const char *ci = strcasestr(sbuf, "WORLD");
  if (!ci || strcmp(ci, "world") != 0) return 4;
  if (memrchr(sbuf, 'o', 11) != sbuf + 7) return 5;
  if (memmem(sbuf, 11, "lo_w", 4) != sbuf + 3) return 6;
  if (strverscmp("v1.9", "v1.10") >= 0) return 7;

  char tokbuf[] = "alpha,,beta:gamma";
  char *save = NULL;
  char *t1 = strtok_r(tokbuf, ",:", &save);
  char *t2 = strtok_r(NULL, ",:", &save);
  char *t3 = strtok_r(NULL, ",:", &save);
  if (!t1 || !t2 || !t3 || strcmp(t1, "alpha") != 0 || strcmp(t2, "beta") != 0 ||
      strcmp(t3, "gamma") != 0 || strtok_r(NULL, ",:", &save) != NULL) return 8;

  char *dup = strndup("abcdef", 3);
  if (!dup || strcmp(dup, "abc") != 0) return 9;
  free(dup);

  char path[] = "/usr/local/bin/";
  if (strcmp(basename(path), "bin") != 0) return 10;

  /* 2. Stdlib numeric parsing, div/abs, PRNG */
  if (atoi("-42") != -42 || atol("1234567") != 1234567L) return 11;
  div_t dv = div(17, 5);
  if (dv.quot != 3 || dv.rem != 2 || abs(-99) != 99) return 12;
  char *ep = NULL;
  unsigned long uv = strtoul("0xdeadbeef", &ep, 16);
  if (uv != 0xdeadbeefUL || !ep || *ep != '\0') return 13;
  srand(12345);
  int r1 = rand();
  srand(12345);
  if (rand() != r1) return 14;

  /* 3. ctype tables incl. EOF and high bytes */
  if (tolower(EOF) != EOF || toupper(EOF) != EOF) return 15;
  if (tolower((unsigned char)'Z') != 'z' || toupper((unsigned char)'a') != 'A') return 16;
  if (!isxdigit((unsigned char)'f') || isxdigit((unsigned char)'g')) return 17;

  /* 4. IPv4/IPv6 edge cases (incl. musl inet_pton C11 ptr-arith fix) */
  unsigned char ip6[16];
  char ip6s[64];
  if (inet_pton(AF_INET6, "1:2:3:4:5:6::7", ip6) != 1) return 18;
  if (!inet_ntop(AF_INET6, ip6, ip6s, sizeof(ip6s))) return 19;
  if (strcmp(ip6s, "1:2:3:4:5:6:0:7") != 0) return 20;
  struct in_addr ina;
  if (!inet_aton("10.0.0.1", &ina)) return 21;
  if (strcmp(inet_ntoa(ina), "10.0.0.1") != 0) return 22;
  if (ntohl(htonl(0x12345678U)) != 0x12345678U) return 23;

  /* 5. strerror / GNU strerror_r / gai_strerror */
  char ebuf[64];
  char *es = strerror_r(ENOENT, ebuf, sizeof(ebuf));
  if (!es || strcmp(es, "No such file or directory") != 0) return 24;
  if (!gai_strerror(EAI_NONAME) || gai_strerror(EAI_NONAME)[0] == '\0') return 25;

  /* 6. Calendar time: strptime + mktime + asctime_r + difftime */
  struct tm parsed;
  memset(&parsed, 0, sizeof(parsed));
  if (!strptime("2024-02-29 12:34:56", "%Y-%m-%d %H:%M:%S", &parsed)) return 26;
  time_t ts = timegm(&parsed);
  if (ts <= 0) return 27;
  char abuf[32];
  if (!asctime_r(&parsed, abuf) || strncmp(abuf, "Thu Feb 29 12:34:56 2024\n", 25) != 0) return 28;
  if (difftime(ts + 10, ts) != 10.0) return 29;

  /* 7. DNS wire parsing (ns_initparse / ns_parserr) */
  static const unsigned char dns_pkt[] = {
    0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
    7, 'e','x','a','m','p','l','e', 3, 'c','o','m', 0, 0x00, 0x01, 0x00, 0x01,
    0xc0, 0x0c, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3c, 0x00, 0x04,
    93, 184, 216, 34
  };
  ns_msg msg;
  ns_rr rr;
  if (ns_initparse(dns_pkt, (int)sizeof(dns_pkt), &msg) != 0) return 30;
  if (ns_parserr(&msg, ns_s_an, 0, &rr) != 0) return 31;
  if (strcmp(ns_rr_name(rr), "example.com") != 0 || ns_rr_rdlen(rr) != 4) return 32;
  if (ns_rr_rdata(rr)[0] != 93 || ns_rr_rdata(rr)[3] != 34) return 33;

  return 0;
}
