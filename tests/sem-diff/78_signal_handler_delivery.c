/* SIG-1..SIG-5: asynchronous signal delivery. A handler installed with `signal`
 * or `sigaction` runs when the process sends itself the signal
 * (`kill(getpid(), n)`, `raise(n)`), before the sender's next statement, and
 * execution then resumes where it was interrupted; `SIG_IGN` discards the
 * signal. The handlers keep to what the model allows while a handler runs:
 * they write only automatic storage created after delivery and call only the
 * async-signal-safe `write`.
 */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static void emit(char tag, int sig) {
  char buf[4];
  buf[0] = tag;
  buf[1] = (char)('0' + sig / 10);
  buf[2] = (char)('0' + sig % 10);
  buf[3] = '\n';
  write(1, buf, 4);
}

static void on_usr1(int sig) { emit('A', sig); }
static void on_usr2(int sig) { emit('B', sig); }

int main(void) {
  struct sigaction sa;
  int steps = 0;

  if (signal(SIGUSR1, on_usr1) == SIG_ERR) return 1;
  printf("start\n");
  fflush(stdout);
  if (kill(getpid(), SIGUSR1) != 0) return 2;
  steps++;
  printf("after kill %d\n", steps);
  fflush(stdout);
  if (raise(SIGUSR1) != 0) return 3;
  steps++;
  printf("after raise %d\n", steps);
  fflush(stdout);

  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_usr2;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = SA_RESTART;
  if (sigaction(SIGUSR2, &sa, NULL) != 0) return 4;
  if (kill(getpid(), SIGUSR2) != 0) return 5;
  steps++;
  printf("after sigaction %d\n", steps);
  fflush(stdout);

  if (signal(SIGUSR1, SIG_IGN) == SIG_ERR) return 6;
  if (kill(getpid(), SIGUSR1) != 0) return 7;
  printf("ignored\n");
  return 39 + steps;
}
