/* Pure-C POSIX system wrappers (0 TCB — run on Semantics.step over thin kernel syscalls). */

#include <errno.h>
#include <pwd.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

void *reallocarray(void *ptr, size_t nmemb, size_t size)
{
	if (size != 0 && nmemb > SIZE_MAX / size) {
		errno = ENOMEM;
		return NULL;
	}
	return realloc(ptr, nmemb * size);
}

time_t time(time_t *tloc)
{
	struct timespec ts;
	if (clock_gettime(CLOCK_REALTIME, &ts) != 0)
		return (time_t)-1;
	if (tloc)
		*tloc = ts.tv_sec;
	return ts.tv_sec;
}

int gettimeofday(struct timeval *restrict tv, void *restrict tz)
{
	struct timespec ts;
	if (clock_gettime(CLOCK_REALTIME, &ts) != 0)
		return -1;
	if (tv) {
		tv->tv_sec = ts.tv_sec;
		tv->tv_usec = ts.tv_nsec / 1000;
	}
	if (tz)
		memset(tz, 0, 8);
	return 0;
}

int getentropy(void *buf, size_t len)
{
	if (len > 256) {
		errno = EIO;
		return -1;
	}
	if (len == 0)
		return getrandom(buf, 0, 0) < 0 ? -1 : 0;
	unsigned char *p = (unsigned char *)buf;
	size_t rem = len;
	while (rem > 0) {
		ssize_t r = getrandom(p, rem, 0);
		if (r < 0) {
			if (errno == EINTR)
				continue;
			errno = EIO;
			return -1;
		}
		if (r == 0) {
			errno = EIO;
			return -1;
		}
		p += (size_t)r;
		rem -= (size_t)r;
	}
	return 0;
}

void arc4random_buf(void *buf, size_t nbytes)
{
	if (nbytes == 0) {
		(void)getrandom(buf, 0, 0);
		return;
	}
	unsigned char *p = (unsigned char *)buf;
	size_t rem = nbytes;
	while (rem > 0) {
		ssize_t r = getrandom(p, rem, 0);
		if (r <= 0)
			break;
		p += (size_t)r;
		rem -= (size_t)r;
	}
}

uint32_t arc4random(void)
{
	uint32_t v = 0;
	arc4random_buf(&v, sizeof(v));
	return v;
}

char *secure_getenv(const char *name)
{
	return getenv(name);
}

int putenv(char *str)
{
	const char *eq = strchr(str, '=');
	if (!eq)
		return unsetenv(str);
	size_t nlen = (size_t)(eq - str);
	if (nlen == 0) {
		errno = EINVAL;
		return -1;
	}
	char stack_buf[256];
	char *nbuf = stack_buf;
	if (nlen >= sizeof(stack_buf)) {
		nbuf = (char *)malloc(nlen + 1);
		if (!nbuf) {
			errno = ENOMEM;
			return -1;
		}
	}
	memcpy(nbuf, str, nlen);
	nbuf[nlen] = '\0';
	int rc = setenv(nbuf, eq + 1, 1);
	if (nbuf != stack_buf)
		free(nbuf);
	return rc;
}

static struct passwd g_static_pw;
static char g_static_pw_buf[1024];

struct passwd *getpwuid(uid_t uid)
{
	struct passwd *res = NULL;
	if (getpwuid_r(uid, &g_static_pw, g_static_pw_buf, sizeof(g_static_pw_buf), &res) != 0)
		return NULL;
	return res;
}

struct passwd *getpwnam(const char *name)
{
	struct passwd *res = NULL;
	if (getpwnam_r(name, &g_static_pw, g_static_pw_buf, sizeof(g_static_pw_buf), &res) != 0)
		return NULL;
	return res;
}

int raise(int sig)
{
	if (sig == SIGABRT)
		abort();
	return kill(getpid(), sig);
}

static void write_str_stderr(const char *s)
{
	if (s)
		(void)write(2, s, strlen(s));
}

void __assert_fail(const char *expr, const char *file, unsigned int line, const char *func)
{
	char lbuf[16];
	size_t idx = sizeof(lbuf);
	lbuf[--idx] = '\0';
	unsigned int v = line;
	do {
		lbuf[--idx] = (char)('0' + (v % 10u));
		v /= 10u;
	} while (v != 0 && idx > 0);
	write_str_stderr(file);
	write_str_stderr(":");
	write_str_stderr(&lbuf[idx]);
	if (func && func[0] != '\0') {
		write_str_stderr(": ");
		write_str_stderr(func);
	}
	write_str_stderr(": Assertion `");
	write_str_stderr(expr);
	write_str_stderr("' failed.\n");
	abort();
}
