/* Pure-C C11 `atexit` / `at_quick_exit` / `exit` / `quick_exit` (0 TCB). */

#include <unistd.h>

extern void __stdio_exit(void);

#define MAX_ATEXIT_FNS 128
static void (*g_atexit_fns[MAX_ATEXIT_FNS])(void);
static int g_atexit_cnt = 0;
static void (*g_qexit_fns[MAX_ATEXIT_FNS])(void);
static int g_qexit_cnt = 0;

int atexit(void (*func)(void))
{
	if (!func || g_atexit_cnt >= MAX_ATEXIT_FNS)
		return -1;
	g_atexit_fns[g_atexit_cnt++] = func;
	return 0;
}

int at_quick_exit(void (*func)(void))
{
	if (!func || g_qexit_cnt >= MAX_ATEXIT_FNS)
		return -1;
	g_qexit_fns[g_qexit_cnt++] = func;
	return 0;
}

void exit(int status)
{
	while (g_atexit_cnt > 0) {
		void (*fn)(void) = g_atexit_fns[--g_atexit_cnt];
		fn();
	}
	__stdio_exit();
	_exit(status);
}

void quick_exit(int status)
{
	while (g_qexit_cnt > 0) {
		void (*fn)(void) = g_qexit_fns[--g_qexit_cnt];
		fn();
	}
	_exit(status);
}
