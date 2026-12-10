/* Minimal pure-C glibc ABI bridge for running programs translated against glibc
 * headers (`tests/sem-diff/`, the differential corpus) on the compiled musl of
 * `Musl.All`. It is its own archive, `Musl.Glibc` (projects/musl/musl-glibc.cfg),
 * searched before `Musl.All`: a program translated against musl headers (curl-core)
 * links none of it. Executes on `Semantics.step` (0 TCB). */

#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

extern char *strerror(int);
extern size_t strlen(const char *);
extern void *memcpy(void *, const void *, size_t);

/* glibc >= 2.38 C23 redirects for strtol family */
long __isoc23_strtol(const char *s, char **p, int base)
{
	return strtol(s, p, base);
}

unsigned long __isoc23_strtoul(const char *s, char **p, int base)
{
	return strtoul(s, p, base);
}

long long __isoc23_strtoll(const char *s, char **p, int base)
{
	return strtoll(s, p, base);
}

unsigned long long __isoc23_strtoull(const char *s, char **p, int base)
{
	return strtoull(s, p, base);
}

/* GNU `char *strerror_r(int, char *, size_t)` (used by `_GNU_SOURCE` callers)
 * and POSIX `int __xpg_strerror_r(int, char *, size_t)`. */
char *strerror_r(int err, char *buf, size_t buflen)
{
	char *msg = strerror(err);
	size_t len = strlen(msg);
	if (buflen == 0) return buf;
	if (len >= buflen) {
		memcpy(buf, msg, buflen - 1);
		buf[buflen - 1] = 0;
	} else {
		memcpy(buf, msg, len + 1);
	}
	return buf;
}

int __xpg_strerror_r(int err, char *buf, size_t buflen)
{
	char *msg = strerror(err);
	size_t len = strlen(msg);
	if (len >= buflen) {
		if (buflen > 0) {
			memcpy(buf, msg, buflen - 1);
			buf[buflen - 1] = 0;
		}
		return ERANGE;
	}
	memcpy(buf, msg, len + 1);
	return 0;
}

/* Full 384-slot glibc C-locale `__ctype_tolower_loc` / `__ctype_toupper_loc`
 * tables (preserving `EOF = -1` at slot 127 and identity on bytes 128..255). */
static const int32_t glibc_tolower_table[384] = {
	128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,
	144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,
	160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
	176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
	192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,
	208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,
	224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,
	240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,-1,
	0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
	16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
	32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,
	48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,
	64,'a','b','c','d','e','f','g','h','i','j','k','l','m','n','o',
	'p','q','r','s','t','u','v','w','x','y','z',91,92,93,94,95,
	96,'a','b','c','d','e','f','g','h','i','j','k','l','m','n','o',
	'p','q','r','s','t','u','v','w','x','y','z',123,124,125,126,127,
	128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,
	144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,
	160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
	176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
	192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,
	208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,
	224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,
	240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255
};

static const int32_t glibc_toupper_table[384] = {
	128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,
	144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,
	160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
	176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
	192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,
	208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,
	224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,
	240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,-1,
	0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
	16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
	32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,
	48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,
	64,'A','B','C','D','E','F','G','H','I','J','K','L','M','N','O',
	'P','Q','R','S','T','U','V','W','X','Y','Z',91,92,93,94,95,
	96,'A','B','C','D','E','F','G','H','I','J','K','L','M','N','O',
	'P','Q','R','S','T','U','V','W','X','Y','Z',123,124,125,126,127,
	128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,
	144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,
	160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
	176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
	192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,
	208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,
	224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,
	240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255
};

static const int32_t *const glibc_tolower_ptr = glibc_tolower_table + 128;
static const int32_t *const glibc_toupper_ptr = glibc_toupper_table + 128;

const int32_t **__ctype_tolower_loc(void)
{
	return (const int32_t **)&glibc_tolower_ptr;
}

const int32_t **__ctype_toupper_loc(void)
{
	return (const int32_t **)&glibc_toupper_ptr;
}
