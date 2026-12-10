/* Minimal pointer-safe musl stdio I/O callbacks & `__stdio_exit` (0 TCB).
 * Kept in its own TU so `printf`/`stdout` callers do not pull in `fopen`/`vfscanf`/`atexit`. */

#include <unistd.h>
#include <string.h>
#include "stdio_impl.h"
#include "libc.h"

struct __libc __libc = { 0 };

int __lockfile(FILE *f)
{
	(void)f;
	return 0;
}

void __unlockfile(FILE *f)
{
	(void)f;
}

size_t __stdio_read(FILE *f, unsigned char *buf, size_t len)
{
	ssize_t cnt;
	if (f->buf_size && len <= f->buf_size) {
		cnt = read(f->fd, f->buf, f->buf_size);
		if (cnt <= 0) {
			f->flags |= cnt ? F_ERR : F_EOF;
			return 0;
		}
		size_t got = (size_t)cnt;
		size_t take = got < len ? got : len;
		memcpy(buf, f->buf, take);
		f->rpos = f->buf + take;
		f->rend = f->buf + got;
		return take;
	}
	cnt = read(f->fd, buf, len);
	if (cnt <= 0) {
		f->flags |= cnt ? F_ERR : F_EOF;
		return 0;
	}
	return (size_t)cnt;
}

static int write_all_fd(int fd, const unsigned char *p, size_t n)
{
	while (n > 0) {
		ssize_t w = write(fd, p, n);
		if (w <= 0)
			return -1;
		p += (size_t)w;
		n -= (size_t)w;
	}
	return 0;
}

size_t __stdio_write(FILE *f, const unsigned char *buf, size_t len)
{
	size_t pending = (size_t)(f->wpos - f->wbase);
	if (pending > 0) {
		if (write_all_fd(f->fd, f->wbase, pending) < 0) {
			f->wpos = f->wbase = f->wend = 0;
			f->flags |= F_ERR;
			return 0;
		}
	}
	if (len > 0) {
		if (write_all_fd(f->fd, buf, len) < 0) {
			f->wpos = f->wbase = f->wend = 0;
			f->flags |= F_ERR;
			return 0;
		}
	}
	f->wend = f->buf + f->buf_size;
	f->wpos = f->wbase = f->buf;
	return len;
}

size_t __stdout_write(FILE *f, const unsigned char *buf, size_t len)
{
	f->write = __stdio_write;
	if (!(f->flags & F_SVB) && !isatty(f->fd)) {
		f->lbf = -1;
		if (len > 0 && f->wpos && f->wend && len <= (size_t)(f->wend - f->wpos)) {
			memcpy(f->wpos, buf, len);
			f->wpos += len;
			return len;
		}
	}
	return __stdio_write(f, buf, len);
}

off_t __stdio_seek(FILE *f, off_t off, int whence)
{
	return lseek(f->fd, off, whence);
}

int __stdio_close(FILE *f)
{
	return close(f->fd);
}

static void flush_one_on_exit(FILE *f)
{
	if (!f) return;
	if (f->wpos != f->wbase)
		f->write(f, 0, 0);
}

void __stdio_exit(void)
{
	FILE *f;
	for (f = *__ofl_lock(); f; f = f->next)
		flush_one_on_exit(f);
	__ofl_unlock();
	flush_one_on_exit(stdout);
	flush_one_on_exit(stderr);
}
