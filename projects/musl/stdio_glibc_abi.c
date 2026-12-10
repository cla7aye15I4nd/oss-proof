/* glibc 64-bit / C99 / C23 stdio ABI redirect shims (0 TCB). */

#include <stdarg.h>
#include <stdio.h>

int fseeko64(FILE *f, off_t off, int whence)
{
	return fseeko(f, off, whence);
}

off_t ftello64(FILE *f)
{
	return ftello(f);
}

int __isoc99_sscanf(const char *restrict s, const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vsscanf(s, fmt, ap);
	va_end(ap);
	return ret;
}

int __isoc23_sscanf(const char *restrict s, const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vsscanf(s, fmt, ap);
	va_end(ap);
	return ret;
}

int __isoc23_vsscanf(const char *restrict s, const char *restrict fmt, va_list ap)
{
	return vsscanf(s, fmt, ap);
}

int __isoc99_fscanf(FILE *restrict f, const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vfscanf(f, fmt, ap);
	va_end(ap);
	return ret;
}

int __isoc23_fscanf(FILE *restrict f, const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vfscanf(f, fmt, ap);
	va_end(ap);
	return ret;
}

int __isoc99_scanf(const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vfscanf(stdin, fmt, ap);
	va_end(ap);
	return ret;
}

int __isoc23_scanf(const char *restrict fmt, ...)
{
	int ret;
	va_list ap;
	va_start(ap, fmt);
	ret = vfscanf(stdin, fmt, ap);
	va_end(ap);
	return ret;
}

int _IO_getc(FILE *f)
{
	return getc(f);
}

int _IO_putc(int c, FILE *f)
{
	return putc(c, f);
}
