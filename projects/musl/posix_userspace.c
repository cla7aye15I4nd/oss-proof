/* Pure-C user-space implementations (0 TCB, runs on `Semantics.step`) of:
 *   - Bit-pattern IEEE-754 `__math_divzero` / `__math_invalid` / `isnan` / `isinf`
 *     (avoids float division by 0.0 under UB rule FLT-2)
 *   - Single-threaded POSIX `pthread_*` matching glibc x86-64 ABI
 *   - Pure-C `iconv_open` / `iconv` / `iconv_close` (UTF-8, ASCII, ISO-8859-1, UTF-16LE/BE, CP1252)
 *   - C-locale `setlocale` / `gettext` / `dgettext` / `bindtextdomain`
 *   - Static-build `dlopen` / `dlsym` / `dlclose` / `dladdr` / `dlerror`
 *   - `ZSTD_trace_decompress_{begin,end}` no-op hooks. */

#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void _exit(int);

/* -------------------------------------------------------------------------
 * 1. Bit-pattern IEEE-754 helpers (no float div-by-zero)
 * ------------------------------------------------------------------------- */

double __math_divzero(uint32_t sign)
{
	union { uint64_t i; double d; } u;
	u.i = sign ? 0xfff0000000000000ULL : 0x7ff0000000000000ULL;
	return u.d;
}

double __math_invalid(double x)
{
	union { uint64_t i; double d; } u;
	(void)x;
	u.i = 0x7ff8000000000000ULL;
	return u.d;
}

int isnan(double x)
{
	union { double d; uint64_t i; } u;
	u.d = x;
	return (u.i & 0x7fffffffffffffffULL) > 0x7ff0000000000000ULL ? 1 : 0;
}

int __isnan(double x)
{
	return isnan(x);
}

int isinf(double x)
{
	union { double d; uint64_t i; } u;
	u.d = x;
	if ((u.i & 0x7fffffffffffffffULL) == 0x7ff0000000000000ULL)
		return (u.i >> 63) ? -1 : 1;
	return 0;
}

int __isinf(double x)
{
	return isinf(x);
}

/* -------------------------------------------------------------------------
 * 2. Single-threaded POSIX `pthread_*` (exact glibc x86-64 ABI tags & sizes)
 * ------------------------------------------------------------------------- */

typedef unsigned long pthread_t;
typedef int pthread_once_t;
typedef unsigned int pthread_key_t;

typedef union { int __i[1]; } pthread_mutexattr_t;
typedef union { int __i[10]; } pthread_mutex_t;
typedef union { int __i[2]; } pthread_rwlockattr_t;
typedef union { int __i[14]; } pthread_rwlock_t;
typedef union { int __i[1]; } pthread_condattr_t;
typedef union { int __i[12]; } pthread_cond_t;
typedef union { unsigned long __s[7]; } pthread_attr_t;

int pthread_once(pthread_once_t *once_control, void (*init_routine)(void))
{
	if (*once_control == 0) {
		*once_control = 2;
		init_routine();
	}
	return 0;
}

#define MAX_PTHREAD_KEYS 1024
static void *g_pkey_vals[MAX_PTHREAD_KEYS];
static unsigned char g_pkey_used[MAX_PTHREAD_KEYS];

int pthread_key_create(pthread_key_t *key, void (*destructor)(void *))
{
	unsigned int i;
	(void)destructor;
	for (i = 1; i < MAX_PTHREAD_KEYS; i++) {
		if (!g_pkey_used[i]) {
			g_pkey_used[i] = 1;
			g_pkey_vals[i] = NULL;
			*key = i;
			return 0;
		}
	}
	return EAGAIN;
}

int pthread_key_delete(pthread_key_t key)
{
	if (key < MAX_PTHREAD_KEYS) {
		g_pkey_used[key] = 0;
		g_pkey_vals[key] = NULL;
	}
	return 0;
}

int pthread_setspecific(pthread_key_t key, const void *value)
{
	if (key >= MAX_PTHREAD_KEYS)
		return EINVAL;
	g_pkey_vals[key] = (void *)value;
	return 0;
}

void *pthread_getspecific(pthread_key_t key)
{
	if (key >= MAX_PTHREAD_KEYS)
		return NULL;
	return g_pkey_vals[key];
}

int pthread_mutexattr_init(pthread_mutexattr_t *attr)
{
	*(int *)(void *)attr = 0;
	return 0;
}

int pthread_mutexattr_destroy(pthread_mutexattr_t *attr)
{
	*(int *)(void *)attr = 0;
	return 0;
}

int pthread_mutexattr_settype(pthread_mutexattr_t *attr, int type)
{
	*(int *)(void *)attr = type;
	return 0;
}

int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr)
{
	int *m = (int *)(void *)mutex;
	int kind = attr ? *(const int *)(const void *)attr : 0;
	m[0] = 0;
	m[4] = kind;
	return 0;
}

int pthread_mutex_destroy(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	m[0] = 0;
	m[4] = 0;
	return 0;
}

int pthread_mutex_lock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	m[0] = m[0] + 1;
	return 0;
}

int pthread_mutex_trylock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	if (m[0] > 0 && m[4] != 1)
		return EBUSY;
	m[0] = m[0] + 1;
	return 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	if (m[0] > 0)
		m[0] = m[0] - 1;
	return 0;
}

int pthread_rwlock_init(pthread_rwlock_t *rwlock, const pthread_rwlockattr_t *attr)
{
	int *r = (int *)(void *)rwlock;
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	r[0] = 0;
	r[1] = 0;
	return 0;
}

int pthread_rwlock_destroy(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[0] = 0;
	r[1] = 0;
	return 0;
}

int pthread_rwlock_rdlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[0] = r[0] + 1;
	return 0;
}

int pthread_rwlock_tryrdlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[1] > 0)
		return EBUSY;
	r[0] = r[0] + 1;
	return 0;
}

int pthread_rwlock_wrlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[1] = r[1] + 1;
	return 0;
}

int pthread_rwlock_trywrlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[0] > 0 || r[1] > 0)
		return EBUSY;
	r[1] = 1;
	return 0;
}

int pthread_rwlock_unlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[1] > 0)
		r[1] = r[1] - 1;
	else if (r[0] > 0)
		r[0] = r[0] - 1;
	return 0;
}

int pthread_cond_init(pthread_cond_t *cond, const pthread_condattr_t *attr)
{
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_destroy(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_signal(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_broadcast(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_wait(pthread_cond_t *cond, pthread_mutex_t *mutex)
{
	*(unsigned char *)(void *)cond = 0;
	(void)*(volatile unsigned char *)(void *)mutex;
	return 0;
}

int pthread_cond_timedwait(pthread_cond_t *cond, pthread_mutex_t *mutex,
			   const struct timespec *abstime)
{
	*(unsigned char *)(void *)cond = 0;
	(void)*(volatile unsigned char *)(void *)mutex;
	(void)*(const volatile time_t *)&abstime->tv_sec;
	(void)*(const volatile long *)&abstime->tv_nsec;
	return ETIMEDOUT;
}

int pthread_attr_init(pthread_attr_t *attr)
{
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_destroy(pthread_attr_t *attr)
{
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setdetachstate(pthread_attr_t *attr, int detachstate)
{
	(void)detachstate;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setguardsize(pthread_attr_t *attr, size_t guardsize)
{
	(void)guardsize;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setstacksize(pthread_attr_t *attr, size_t stacksize)
{
	(void)stacksize;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

pthread_t pthread_self(void)
{
	return 1UL;
}

int pthread_equal(pthread_t t1, pthread_t t2)
{
	return t1 == t2;
}

int pthread_create(pthread_t *thread, const pthread_attr_t *attr,
		   void *(*start_routine)(void *), void *arg)
{
	(void)start_routine;
	(void)arg;
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	*thread = 0;
	return EAGAIN;
}

int pthread_detach(pthread_t thread)
{
	(void)thread;
	return ESRCH;
}

int pthread_join(pthread_t thread, void **retval)
{
	(void)thread;
	if (retval)
		*retval = NULL;
	return ESRCH;
}

int pthread_kill(pthread_t thread, int sig)
{
	(void)thread;
	(void)sig;
	return ESRCH;
}

void pthread_exit(void *retval)
{
	(void)retval;
	_exit(0);
}

int pthread_getconcurrency(void)
{
	return 0;
}

int pthread_setconcurrency(int new_level)
{
	(void)new_level;
	return 0;
}

int sched_yield(void)
{
	return 0;
}

/* -------------------------------------------------------------------------
 * 3. Pure-C `iconv_open` / `iconv` / `iconv_close`
 * ------------------------------------------------------------------------- */

enum iconv_enc {
	ENC_UTF8 = 0,
	ENC_ASCII = 1,
	ENC_LATIN1 = 2,
	ENC_UTF16LE = 3,
	ENC_UTF16BE = 4,
	ENC_CP1252 = 5
};

struct iconv_cd {
	unsigned char from_enc;
	unsigned char to_enc;
	unsigned char ignore_err;
};

static const uint16_t cp1252_80_9f[32] = {
	0x20AC, 0x0000, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021,
	0x02C6, 0x2030, 0x0160, 0x2039, 0x0152, 0x0000, 0x017D, 0x0000,
	0x0000, 0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014,
	0x02DC, 0x2122, 0x0161, 0x203A, 0x0153, 0x0000, 0x017E, 0x0178
};

static int eq_ci(const char *a, size_t alen, const char *b)
{
	size_t i;
	for (i = 0; i < alen; i++) {
		unsigned char ca = (unsigned char)a[i];
		unsigned char cb = (unsigned char)b[i];
		if (!cb) return 0;
		if (ca >= 'a' && ca <= 'z') ca = (unsigned char)(ca - 32);
		if (cb >= 'a' && cb <= 'z') cb = (unsigned char)(cb - 32);
		if (ca != cb) return 0;
	}
	return b[alen] == 0;
}

static int parse_iconv_spec(const char *s, unsigned char *enc_out, unsigned char *ign_out)
{
	size_t len = 0;
	const char *suf = NULL;
	while (s[len]) {
		if (s[len] == '/' && s[len + 1] == '/') {
			suf = s + len + 2;
			break;
		}
		len++;
	}
	*ign_out = 0;
	if (suf) {
		size_t slen = strlen(suf);
		if (eq_ci(suf, slen, "IGNORE") ||
		    eq_ci(suf, slen, "TRANSLIT//IGNORE") ||
		    eq_ci(suf, slen, "IGNORE//TRANSLIT"))
			*ign_out = 1;
	}
	if (len == 0 || eq_ci(s, len, "UTF-8") || eq_ci(s, len, "UTF8")) {
		*enc_out = ENC_UTF8; return 1;
	}
	if (eq_ci(s, len, "ASCII") || eq_ci(s, len, "US-ASCII") || eq_ci(s, len, "ANSI_X3.4-1968")) {
		*enc_out = ENC_ASCII; return 1;
	}
	if (eq_ci(s, len, "ISO-8859-1") || eq_ci(s, len, "ISO8859-1") ||
	    eq_ci(s, len, "ISO88591") || eq_ci(s, len, "ISO_8859-1") ||
	    eq_ci(s, len, "LATIN1") || eq_ci(s, len, "L1")) {
		*enc_out = ENC_LATIN1; return 1;
	}
	if (eq_ci(s, len, "UTF-16LE") || eq_ci(s, len, "UTF16LE")) {
		*enc_out = ENC_UTF16LE; return 1;
	}
	if (eq_ci(s, len, "UTF-16BE") || eq_ci(s, len, "UTF16BE") ||
	    eq_ci(s, len, "UTF-16") || eq_ci(s, len, "UTF16")) {
		*enc_out = ENC_UTF16BE; return 1;
	}
	if (eq_ci(s, len, "CP1252") || eq_ci(s, len, "WINDOWS-1252") ||
	    eq_ci(s, len, "WINDOWS1252")) {
		*enc_out = ENC_CP1252; return 1;
	}
	return 0;
}

void *iconv_open(const char *tocode, const char *fromcode)
{
	unsigned char to_enc, to_ign, from_enc, from_ign;
	struct iconv_cd *cd;
	if (!parse_iconv_spec(tocode, &to_enc, &to_ign) ||
	    !parse_iconv_spec(fromcode, &from_enc, &from_ign)) {
		errno = EINVAL;
		return NULL;
	}
	cd = (struct iconv_cd *)malloc(sizeof(*cd));
	if (!cd) {
		errno = ENOMEM;
		return NULL;
	}
	cd->from_enc = from_enc;
	cd->to_enc = to_enc;
	cd->ignore_err = (unsigned char)(to_ign || from_ign);
	return (void *)cd;
}

static int iconv_decode_one(unsigned char enc, const unsigned char *in, size_t avail,
			    uint32_t *cp_out, size_t *step_out)
{
	/* returns 1=ok, 0=incomplete (EINVAL), -1=illegal (EILSEQ) */
	unsigned char b0 = in[0];
	if (enc == ENC_ASCII) {
		if (b0 >= 0x80) return -1;
		*cp_out = b0; *step_out = 1; return 1;
	}
	if (enc == ENC_LATIN1) {
		*cp_out = b0; *step_out = 1; return 1;
	}
	if (enc == ENC_CP1252) {
		if (b0 < 0x80 || b0 >= 0xA0) {
			*cp_out = b0; *step_out = 1; return 1;
		}
		uint16_t mapped = cp1252_80_9f[b0 - 0x80];
		if (!mapped) return -1;
		*cp_out = mapped; *step_out = 1; return 1;
	}
	if (enc == ENC_UTF8) {
		if (b0 < 0x80) {
			*cp_out = b0; *step_out = 1; return 1;
		}
		if (b0 >= 0xC2 && b0 <= 0xDF) {
			if (avail < 2) return 0;
			unsigned char b1 = in[1];
			if (b1 < 0x80 || b1 > 0xBF) return -1;
			*cp_out = ((uint32_t)(b0 & 0x1F) << 6) | (b1 & 0x3F);
			*step_out = 2; return 1;
		}
		if (b0 >= 0xE0 && b0 <= 0xEF) {
			if (avail < 2) return 0;
			unsigned char b1 = in[1];
			if (b1 < 0x80 || b1 > 0xBF) return -1;
			if ((b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0)) return -1;
			if (avail < 3) return 0;
			unsigned char b2 = in[2];
			if (b2 < 0x80 || b2 > 0xBF) return -1;
			*cp_out = ((uint32_t)(b0 & 0x0F) << 12) | ((uint32_t)(b1 & 0x3F) << 6) | (b2 & 0x3F);
			*step_out = 3; return 1;
		}
		if (b0 >= 0xF0 && b0 <= 0xF4) {
			if (avail < 2) return 0;
			unsigned char b1 = in[1];
			if (b1 < 0x80 || b1 > 0xBF) return -1;
			if ((b0 == 0xF0 && b1 < 0x90) || (b0 == 0xF4 && b1 >= 0x90)) return -1;
			if (avail < 3) return 0;
			unsigned char b2 = in[2];
			if (b2 < 0x80 || b2 > 0xBF) return -1;
			if (avail < 4) return 0;
			unsigned char b3 = in[3];
			if (b3 < 0x80 || b3 > 0xBF) return -1;
			*cp_out = ((uint32_t)(b0 & 0x07) << 18) | ((uint32_t)(b1 & 0x3F) << 12) |
				  ((uint32_t)(b2 & 0x3F) << 6) | (b3 & 0x3F);
			*step_out = 4; return 1;
		}
		return -1;
	}
	/* UTF-16LE / UTF-16BE */
	if (avail < 2) return 0;
	int le = (enc == ENC_UTF16LE);
	uint32_t u1 = le ? ((uint32_t)in[0] | ((uint32_t)in[1] << 8))
			 : (((uint32_t)in[0] << 8) | (uint32_t)in[1]);
	if (u1 >= 0xD800 && u1 <= 0xDBFF) {
		if (avail < 4) return 0;
		uint32_t u2 = le ? ((uint32_t)in[2] | ((uint32_t)in[3] << 8))
				 : (((uint32_t)in[2] << 8) | (uint32_t)in[3]);
		if (u2 < 0xDC00 || u2 > 0xDFFF) return -1;
		*cp_out = 0x10000 + ((u1 - 0xD800) << 10) + (u2 - 0xDC00);
		*step_out = 4; return 1;
	}
	if (u1 >= 0xDC00 && u1 <= 0xDFFF) return -1;
	*cp_out = u1; *step_out = 2; return 1;
}

static size_t iconv_encode_one(unsigned char enc, uint32_t cp, unsigned char out[4])
{
	if (enc == ENC_ASCII) {
		if (cp >= 0x80) return 0;
		out[0] = (unsigned char)cp; return 1;
	}
	if (enc == ENC_LATIN1) {
		if (cp >= 0x100) return 0;
		out[0] = (unsigned char)cp; return 1;
	}
	if (enc == ENC_CP1252) {
		if (cp < 0x80 || (cp >= 0xA0 && cp < 0x100)) {
			out[0] = (unsigned char)cp; return 1;
		}
		int i;
		for (i = 0; i < 32; i++) {
			if (cp1252_80_9f[i] && cp1252_80_9f[i] == cp) {
				out[0] = (unsigned char)(0x80 + i);
				return 1;
			}
		}
		return 0;
	}
	if (enc == ENC_UTF8) {
		if (cp < 0x80) {
			out[0] = (unsigned char)cp; return 1;
		}
		if (cp < 0x800) {
			out[0] = (unsigned char)(0xC0 | (cp >> 6));
			out[1] = (unsigned char)(0x80 | (cp & 0x3F));
			return 2;
		}
		if (cp < 0x10000) {
			if (cp >= 0xD800 && cp <= 0xDFFF) return 0;
			out[0] = (unsigned char)(0xE0 | (cp >> 12));
			out[1] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
			out[2] = (unsigned char)(0x80 | (cp & 0x3F));
			return 3;
		}
		if (cp <= 0x10FFFF) {
			out[0] = (unsigned char)(0xF0 | (cp >> 18));
			out[1] = (unsigned char)(0x80 | ((cp >> 12) & 0x3F));
			out[2] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
			out[3] = (unsigned char)(0x80 | (cp & 0x3F));
			return 4;
		}
		return 0;
	}
	int le = (enc == ENC_UTF16LE);
	if (cp < 0x10000) {
		if (cp >= 0xD800 && cp <= 0xDFFF) return 0;
		out[0] = (unsigned char)(le ? (cp & 0xFF) : ((cp >> 8) & 0xFF));
		out[1] = (unsigned char)(le ? ((cp >> 8) & 0xFF) : (cp & 0xFF));
		return 2;
	}
	if (cp <= 0x10FFFF) {
		uint32_t v = cp - 0x10000;
		uint32_t hi = 0xD800 + (v >> 10);
		uint32_t lo = 0xDC00 + (v & 0x3FF);
		out[0] = (unsigned char)(le ? (hi & 0xFF) : ((hi >> 8) & 0xFF));
		out[1] = (unsigned char)(le ? ((hi >> 8) & 0xFF) : (hi & 0xFF));
		out[2] = (unsigned char)(le ? (lo & 0xFF) : ((lo >> 8) & 0xFF));
		out[3] = (unsigned char)(le ? ((lo >> 8) & 0xFF) : (lo & 0xFF));
		return 4;
	}
	return 0;
}

size_t iconv(void *cd_raw, char **inbuf, size_t *inbytesleft,
	     char **outbuf, size_t *outbytesleft)
{
	struct iconv_cd *cd = (struct iconv_cd *)cd_raw;
	if (!inbuf || !*inbuf)
		return 0;
	while (*inbytesleft > 0) {
		uint32_t cp = 0;
		size_t step = 0;
		int rc = iconv_decode_one(cd->from_enc, (const unsigned char *)*inbuf,
					  *inbytesleft, &cp, &step);
		if (rc == 0) {
			errno = EINVAL;
			return (size_t)-1;
		}
		if (rc < 0) {
			if (cd->ignore_err) {
				*inbuf += 1;
				*inbytesleft -= 1;
				continue;
			}
			errno = EILSEQ;
			return (size_t)-1;
		}
		unsigned char enc_buf[4];
		size_t elen = iconv_encode_one(cd->to_enc, cp, enc_buf);
		if (elen == 0) {
			if (cd->ignore_err) {
				*inbuf += step;
				*inbytesleft -= step;
				continue;
			}
			errno = EILSEQ;
			return (size_t)-1;
		}
		if (elen > *outbytesleft) {
			errno = E2BIG;
			return (size_t)-1;
		}
		memcpy(*outbuf, enc_buf, elen);
		*inbuf += step;
		*inbytesleft -= step;
		*outbuf += elen;
		*outbytesleft -= elen;
	}
	return 0;
}

int iconv_close(void *cd_raw)
{
	free(cd_raw);
	return 0;
}

/* -------------------------------------------------------------------------
 * 4. C-locale `setlocale` / `gettext` / `dl*` / Zstd trace hooks
 * ------------------------------------------------------------------------- */

static char g_c_locale[] = "C";

char *setlocale(int category, const char *locale)
{
	(void)category;
	if (locale)
		(void)strlen(locale);
	return g_c_locale;
}

char *gettext(const char *msgid)
{
	(void)strlen(msgid);
	return (char *)msgid;
}

char *dgettext(const char *domainname, const char *msgid)
{
	if (domainname)
		(void)strlen(domainname);
	(void)strlen(msgid);
	return (char *)msgid;
}

char *bindtextdomain(const char *domainname, const char *dirname)
{
	(void)strlen(domainname);
	if (!dirname)
		return NULL;
	(void)strlen(dirname);
	return (char *)dirname;
}

typedef struct {
	const char *dli_fname;
	void *dli_fbase;
	const char *dli_sname;
	void *dli_saddr;
} Dl_info;

static char g_dl_err_msg[] = "dlopen unsupported in static build";
static int g_dl_has_err = 0;

void *dlopen(const char *filename, int flags)
{
	(void)flags;
	if (filename)
		(void)strlen(filename);
	g_dl_has_err = 1;
	return NULL;
}

void *dlsym(void *handle, const char *symbol)
{
	(void)handle;
	(void)strlen(symbol);
	g_dl_has_err = 1;
	return NULL;
}

int dlclose(void *handle)
{
	(void)handle;
	return 0;
}

int dladdr(const void *addr, Dl_info *info)
{
	(void)addr;
	(void)info;
	return 0;
}

char *dlerror(void)
{
	if (!g_dl_has_err)
		return NULL;
	g_dl_has_err = 0;
	return g_dl_err_msg;
}

uint64_t ZSTD_trace_decompress_begin(const void *dctx)
{
	(void)dctx;
	return 0;
}

void ZSTD_trace_decompress_end(uint64_t ctx, const void *trace)
{
	(void)ctx;
	(void)trace;
}
