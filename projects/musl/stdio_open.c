/* Pointer-safe pure-C `fopen`, `fdopen`, `freopen`, `tmpfile` (0 TCB). */

#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "stdio_impl.h"

FILE *__fdopen(int fd, const char *mode)
{
	FILE *f;
	if (!strchr("rwa", *mode)) {
		errno = EINVAL;
		return 0;
	}
	if (!(f = (FILE *)malloc(sizeof *f + UNGET + BUFSIZ)))
		return 0;
	memset(f, 0, sizeof *f);

	if (!strchr(mode, '+'))
		f->flags = (*mode == 'r') ? F_NOWR : F_NORD;
	if (strchr(mode, 'e'))
		fcntl(fd, F_SETFD, FD_CLOEXEC);
	if (*mode == 'a') {
		int flags = fcntl(fd, F_GETFL, 0);
		if (flags >= 0 && !(flags & O_APPEND))
			fcntl(fd, F_SETFL, flags | O_APPEND);
		f->flags |= F_APP;
	}

	f->fd = fd;
	f->buf = (unsigned char *)f + sizeof *f + UNGET;
	f->buf_size = BUFSIZ;
	f->lbf = EOF;
	if (!(f->flags & F_NOWR) && isatty(fd))
		f->lbf = '\n';

	f->read = __stdio_read;
	f->write = __stdio_write;
	f->seek = __stdio_seek;
	f->close = __stdio_close;
	f->lock = -1;

	return __ofl_add(f);
}

FILE *fdopen(int fd, const char *mode)
{
	return __fdopen(fd, mode);
}

FILE *fopen(const char *restrict filename, const char *restrict mode)
{
	FILE *f;
	int fd;
	int flags;

	if (!strchr("rwa", *mode)) {
		errno = EINVAL;
		return 0;
	}
	flags = __fmodeflags(mode);
	if (flags & O_CREAT)
		fd = open(filename, flags, 0666);
	else
		fd = open(filename, flags);
	if (fd < 0) {
		if (errno == 0)
			errno = ENOENT;
		return 0;
	}
	if (flags & O_CLOEXEC)
		fcntl(fd, F_SETFD, FD_CLOEXEC);

	f = __fdopen(fd, mode);
	if (f)
		return f;
	close(fd);
	return 0;
}

FILE *fopen64(const char *restrict filename, const char *restrict mode)
{
	return fopen(filename, mode);
}

FILE *freopen(const char *restrict filename, const char *restrict mode, FILE *restrict f)
{
	int fl = __fmodeflags(mode);
	FILE *f2;

	fflush(f);
	if (!filename) {
		if (fl & O_CLOEXEC)
			fcntl(f->fd, F_SETFD, FD_CLOEXEC);
		fl &= ~(O_CREAT | O_EXCL | O_CLOEXEC);
		if (fcntl(f->fd, F_SETFL, fl) < 0)
			goto fail;
	} else {
		f2 = fopen(filename, mode);
		if (!f2)
			goto fail;
		if (f2->fd == f->fd) {
			f2->fd = -1;
		} else {
			if (dup2(f2->fd, f->fd) < 0)
				goto fail2;
			if (fl & O_CLOEXEC)
				fcntl(f->fd, F_SETFD, FD_CLOEXEC);
		}
		f->flags = (f->flags & F_PERM) | f2->flags;
		f->read = f2->read;
		f->write = f2->write;
		f->seek = f2->seek;
		f->close = f2->close;
		fclose(f2);
	}
	f->mode = 0;
	f->locale = 0;
	return f;

fail2:
	fclose(f2);
fail:
	fclose(f);
	return 0;
}

FILE *freopen64(const char *restrict filename, const char *restrict mode, FILE *restrict f)
{
	return freopen(filename, mode, f);
}

static unsigned int g_tmp_seq = 1;

FILE *tmpfile(void)
{
	char path[128];
	const char *dir = getenv("TMPDIR");
	int tries;
	if (!dir || !*dir || strlen(dir) > 80)
		dir = ".";
	for (tries = 0; tries < 64; tries++) {
		unsigned int seq = g_tmp_seq++;
		snprintf(path, sizeof(path), "%s/.cproof_tmp_%u", dir, seq);
		int fd = open(path, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
		if (fd >= 0) {
			unlink(path);
			FILE *f = __fdopen(fd, "w+");
			if (!f)
				close(fd);
			return f;
		}
	}
	return 0;
}
