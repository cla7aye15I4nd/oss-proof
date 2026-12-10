/* Pure-C POSIX filesystem wrappers (0 TCB — run on Semantics.step over thin kernel syscalls). */

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <unistd.h>

int pipe(int fds[2])
{
	return pipe2(fds, 0);
}

int mkstemp(char *tmpl)
{
	size_t len = strlen(tmpl);
	if (len < 6 || memcmp(tmpl + len - 6, "XXXXXX", 6) != 0) {
		errno = EINVAL;
		return -1;
	}
	static const char alpha[36] = "abcdefghijklmnopqrstuvwxyz0123456789";
	char *suf = tmpl + len - 6;
	for (int attempt = 0; attempt < 64; attempt++) {
		unsigned char rnd[6] = {0, 0, 0, 0, 0, 0};
		(void)getrandom(rnd, sizeof(rnd), 0);
		for (int i = 0; i < 6; i++)
			suf[i] = alpha[(rnd[i] + (unsigned int)attempt + (unsigned int)i) % 36u];
		int fd = open(tmpl, O_RDWR | O_CREAT | O_EXCL, 0600);
		if (fd >= 0)
			return fd;
		if (errno != EEXIST)
			return -1;
	}
	errno = EEXIST;
	return -1;
}

/* musl's `remove` on the `unlink` and `rmdir` of `Libc.call` instead of raw syscalls. */
int remove(const char *path)
{
	int r = unlink(path);
	if (r && errno == EISDIR)
		r = rmdir(path);
	return r;
}
