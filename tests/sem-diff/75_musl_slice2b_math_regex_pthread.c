#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <iconv.h>
#include <libintl.h>
#include <locale.h>
#include <math.h>
#include <pthread.h>
#include <regex.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int g_once_count = 0;
static void init_once_cb(void) { g_once_count += 7; }

int main(void) {
  /* 1. strtod / strtof (musl floatscan) */
  char *endp = NULL;
  double d1 = strtod("  -12.5e1!", &endp);
  if (d1 < -125.001 || d1 > -124.999 || !endp || *endp != '!') return 1;
  float f1 = strtof("0.25", &endp);
  if (f1 < 0.249f || f1 > 0.251f) return 2;
  double dhex = strtod("0x1.8p+3", NULL);
  if (dhex < 11.999 || dhex > 12.001) return 3;
  double dinf = strtod("-inf", NULL);
  if (!isinf(dinf) || dinf > 0.0) return 4;
  double dnan = strtod("NaN", NULL);
  if (!isnan(dnan)) return 5;

  /* 2. IEEE-754 math (musl libm) */
  if (fabs(-3.5) != 3.5) return 6;
  if (floor(2.7) != 2.0 || floor(-2.1) != -3.0) return 7;
  if (ceil(2.1) != 3.0 || ceil(-2.7) != -2.0) return 8;
  double s9 = sqrt(9.0);
  if (s9 < 2.999999 || s9 > 3.000001) return 9;
  double p23 = pow(2.0, 10.0);
  if (p23 < 1023.999 || p23 > 1024.001) return 10;
  double e0 = exp(0.0);
  if (e0 < 0.999999 || e0 > 1.000001) return 11;
  double l1 = log(exp(2.0));
  if (l1 < 1.999 || l1 > 2.001) return 12;
  if (ldexp(1.5, 3) != 12.0) return 13;
  int fe = 0;
  double fm = frexp(12.0, &fe);
  if (fe != 4 || fm != 0.75) return 14;
  double ip = 0.0;
  double fp = modf(-3.25, &ip);
  if (ip != -3.0 || fp != -0.25) return 15;
  double rm = fmod(7.5, 2.0);
  if (rm != 1.5) return 16;
  double sc = sin(0.0) + cos(0.0);
  if (sc < 0.999999 || sc > 1.000001) return 17;

  /* 3. POSIX regex (musl TRE) + re_nsub + regerror */
  regex_t re;
  if (regcomp(&re, "([a-z]+)=([0-9]+)", REG_EXTENDED | REG_ICASE) != 0) return 18;
  if (re.re_nsub != 2) { regfree(&re); return 19; }
  regmatch_t pm[3];
  if (regexec(&re, "KEY=420!", 3, pm, 0) != 0) { regfree(&re); return 20; }
  regfree(&re);
  if (pm[0].rm_so != 0 || pm[0].rm_eo != 7 ||
      pm[1].rm_so != 0 || pm[1].rm_eo != 3 ||
      pm[2].rm_so != 4 || pm[2].rm_eo != 7) return 21;
  regex_t bad;
  int rc_bad = regcomp(&bad, "[unclosed", REG_EXTENDED);
  if (rc_bad == 0) { regfree(&bad); return 22; }
  char errbuf[64] = {0};
  if (regerror(rc_bad, &bad, errbuf, sizeof(errbuf)) == 0 || errbuf[0] == 0) return 23;

  /* 4. Single-threaded POSIX pthread_* */
  pthread_once_t once = PTHREAD_ONCE_INIT;
  if (pthread_once(&once, init_once_cb) != 0) return 24;
  if (pthread_once(&once, init_once_cb) != 0) return 25;
  if (g_once_count != 7) return 26;

  pthread_key_t key;
  int marker = 123;
  if (pthread_key_create(&key, NULL) != 0) return 27;
  if (pthread_getspecific(key) != NULL) return 28;
  if (pthread_setspecific(key, &marker) != 0) return 29;
  if (pthread_getspecific(key) != &marker) return 30;
  if (pthread_key_delete(key) != 0) return 31;

  pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
  if (pthread_mutex_lock(&mtx) != 0) return 32;
  if (pthread_mutex_trylock(&mtx) != EBUSY) return 33;
  if (pthread_mutex_unlock(&mtx) != 0) return 34;

  pthread_mutexattr_t mattr;
  pthread_mutex_t rmtx;
  if (pthread_mutexattr_init(&mattr) != 0) return 35;
  if (pthread_mutexattr_settype(&mattr, PTHREAD_MUTEX_RECURSIVE) != 0) return 36;
  if (pthread_mutex_init(&rmtx, &mattr) != 0) return 37;
  if (pthread_mutex_lock(&rmtx) != 0) return 38;
  if (pthread_mutex_trylock(&rmtx) != 0) return 39;
  if (pthread_mutex_unlock(&rmtx) != 0) return 40;
  if (pthread_mutex_unlock(&rmtx) != 0) return 41;
  pthread_mutex_destroy(&rmtx);
  pthread_mutexattr_destroy(&mattr);

  pthread_rwlock_t rwl;
  if (pthread_rwlock_init(&rwl, NULL) != 0) return 42;
  if (pthread_rwlock_rdlock(&rwl) != 0) return 43;
  if (pthread_rwlock_trywrlock(&rwl) != EBUSY) return 44;
  if (pthread_rwlock_unlock(&rwl) != 0) return 45;
  if (pthread_rwlock_trywrlock(&rwl) != 0) return 46;
  if (pthread_rwlock_tryrdlock(&rwl) != EBUSY) return 47;
  if (pthread_rwlock_unlock(&rwl) != 0) return 48;
  pthread_rwlock_destroy(&rwl);

  if (pthread_self() == 0 || sched_yield() != 0) return 49;

  /* 5. Pure-C iconv (ISO-8859-1 -> UTF-8) */
  iconv_t cd = iconv_open("UTF-8", "ISO-8859-1");
  if (!cd) return 50;
  char inb[4] = {'c', 'a', 'f', (char)0xE9};
  char outb[16] = {0};
  char *inp = inb;
  char *outp = outb;
  size_t inleft = 4;
  size_t outleft = sizeof(outb);
  if (iconv(cd, &inp, &inleft, &outp, &outleft) == (size_t)-1) { iconv_close(cd); return 51; }
  iconv_close(cd);
  if (inleft != 0 || (sizeof(outb) - outleft) != 5) return 52;
  if ((unsigned char)outb[3] != 0xC3 || (unsigned char)outb[4] != 0xA9) return 53;

  /* 6. Signal sets, sleep, locale, gettext */
  sigset_t ss;
  if (sigemptyset(&ss) != 0) return 54;
  if (sigaddset(&ss, SIGINT) != 0) return 55;
  if (sigismember(&ss, SIGINT) != 1) return 56;
  if (sigdelset(&ss, SIGINT) != 0) return 57;
  if (sigismember(&ss, SIGINT) != 0) return 58;
  if (sleep(0) != 0 || usleep(0) != 0) return 59;
  if (!setlocale(LC_ALL, "C")) return 60;
  if (strcmp(gettext("hello"), "hello") != 0) return 61;
  if (strcmp(dgettext("curl", "world"), "world") != 0) return 62;
  if (strcmp(bindtextdomain("curl", "/tmp"), "/tmp") != 0) return 63;

  printf("ok:%d:%.1f:%d\n", g_once_count, dhex, (int)pm[2].rm_eo);
  return 0;
}
