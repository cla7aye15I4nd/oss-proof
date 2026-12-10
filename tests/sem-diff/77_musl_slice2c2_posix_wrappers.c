#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/random.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

int main(void) {
  /* 1. reallocarray (allocation + resize) */
  int *arr = (int *)reallocarray(NULL, 4, sizeof(int));
  if (!arr) return 1;
  arr[0] = 10; arr[3] = 40;
  arr = (int *)reallocarray(arr, 8, sizeof(int));
  if (!arr || arr[0] != 10 || arr[3] != 40) return 2;
  arr[7] = 80;
  arr = (int *)reallocarray(arr, 4, sizeof(int));
  if (!arr || arr[0] != 10 || arr[3] != 40) return 3;
  free(arr);

  /* 2. time / gettimeofday (pure-C wrappers over clock_gettime) */
  time_t t1 = 0;
  time_t t2 = time(&t1);
  if (t2 <= 0 || t1 != t2) return 4;
  struct timeval tv;
  tv.tv_sec = -1;
  tv.tv_usec = -1;
  if (gettimeofday(&tv, NULL) != 0) return 5;
  if (tv.tv_sec <= 0 || tv.tv_usec < 0 || tv.tv_usec >= 1000000) return 6;

  /* 3. getentropy / arc4random / arc4random_buf */
  unsigned char rnd[16];
  memset(rnd, 0, sizeof(rnd));
  if (getentropy(rnd, sizeof(rnd)) != 0) return 7;
  unsigned char big[257];
  errno = 0;
  if (getentropy(big, sizeof(big)) != -1 || errno != EIO) return 8;
  uint32_t r1 = arc4random();
  uint32_t r2 = arc4random();
  if (r1 == 0 && r2 == 0) return 9;
  arc4random_buf(rnd, sizeof(rnd));

  /* 4. putenv / secure_getenv */
  static char kv[] = "OSS_PROOF_SLICE2C2=ok42";
  if (putenv(kv) != 0) return 10;
  const char *got = secure_getenv("OSS_PROOF_SLICE2C2");
  if (!got || strcmp(got, "ok42") != 0) return 11;
  static char key_only[] = "OSS_PROOF_SLICE2C2";
  if (putenv(key_only) != 0) return 12;
  if (secure_getenv("OSS_PROOF_SLICE2C2") != NULL) return 13;

  /* 5. pipe / epoll_create / assert */
  int fds[2] = {-1, -1};
  if (pipe(fds) != 0 || fds[0] < 0 || fds[1] < 0) return 14;
  if (close(fds[0]) != 0 || close(fds[1]) != 0) return 15;

  errno = 0;
  if (epoll_create(0) != -1 || errno != EINVAL) return 16;
  int ep = epoll_create(1);
  if (ep < 0) return 17;
  if (close(ep) != 0) return 18;

  assert(t2 > 0);
  printf("slice2c2-ok\n");
  return 0;
}
