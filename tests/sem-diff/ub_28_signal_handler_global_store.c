/* SIG-3 (stricter than C): while a signal handler runs it may not access any
 * object that existed before the signal was delivered. ISO C 7.14.1.1p5 lets a
 * handler assign to a `volatile sig_atomic_t` object; the model does not have
 * that exception, so this defined program is rejected as UB at the store in
 * `on_usr1`.
 */
#include <signal.h>
#include <unistd.h>

static volatile sig_atomic_t seen;

static void on_usr1(int sig) { seen = sig; }

int main(void) {
  if (signal(SIGUSR1, on_usr1) == SIG_ERR) return 1;
  if (kill(getpid(), SIGUSR1) != 0) return 2;
  return seen == SIGUSR1 ? 0 : 3;
}
