-- upstream-unit: zlib-tools examples/enough.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Enough

open C99

c_tu_begin sourceTU "enough.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_proto extern int printf(const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_proto extern int puts(const char * __s);

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef unsigned long long big_t;

c_typedef big_t code_t;

c_struct tab {
  size_t len;
  char * vec;
};

c_typedef struct {
  char * str;
  size_t size;
  size_t len;
} string_t;

#[unproved]
c_fn static void string_clear(string_t * s) {
  s->str[0] = 0;
  s->len = 0;
}

abbrev «string_clear» := sourceTU_fn_string_clear

#[unproved]
c_fn static void string_init(string_t * s) {
  s->size = 16;
  s->str = malloc(s->size);
  ((void)(sizeof(((s->str != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (s->str != ((void *)0) && "out of memory") { } else __assert_fail("s->str != NULL && \"out of memory\"", "examples/enough.c", 190, __PRETTY_FUNCTION__); }));
  string_clear(s);
}

abbrev «string_init» := sourceTU_fn_string_init

#[unproved]
c_fn static void string_free(string_t * s) {
  free(s->str);
  s->str = ((void *)0);
  s->size = 0;
  s->len = 0;
}

abbrev «string_free» := sourceTU_fn_string_free

#[unproved]
c_fn static void string_printf(string_t * s, char * fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  size_t len = s->len;
  int ret = vsnprintf(s->str + len, s->size - len, fmt, ap);
  ((void)(sizeof(((ret >= 0 && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (ret >= 0 && "out of memory") { } else __assert_fail("ret >= 0 && \"out of memory\"", "examples/enough.c", 209, __PRETTY_FUNCTION__); }));
  s->len += ret;
  if (s->size < s->len + 1) {
    do {
      s->size <<= 1;
      ((void)(sizeof(((s->size != 0 && "overflow") ? 1 : 0))), __c_stmt_expr({ if (s->size != 0 && "overflow") { } else __assert_fail("s->size != 0 && \"overflow\"", "examples/enough.c", 214, __PRETTY_FUNCTION__); }));
    } while (s->size < s->len + 1);
    s->str = realloc(s->str, s->size);
    ((void)(sizeof(((s->str != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (s->str != ((void *)0) && "out of memory") { } else __assert_fail("s->str != NULL && \"out of memory\"", "examples/enough.c", 217, __PRETTY_FUNCTION__); }));
    vsnprintf(s->str + len, s->size - len, fmt, ap);
  }
  __builtin_va_end(ap);
}

abbrev «string_printf» := sourceTU_fn_string_printf

c_struct __c2l_anon_1 {
  int max;
  int root;
  int large;
  size_t size;
  big_t tot;
  string_t out;
  int * code;
  big_t * num;
  struct tab * done;
};

c_global struct __c2l_anon_1 g;

#[unproved]
c_fn static inline size_t map(int syms, int left, int len) {
  return ((size_t)((syms - 1) >> 1) * ((syms - 2) >> 1) + (left >> 1) - 1) * (g.max - 1) + len - 1;
}

abbrev «map» := sourceTU_fn_map

#[unproved]
c_fn static void cleanup(void) {
  if (g.done != ((void *)0)) {
    {
      size_t n = 0;
      for (; n < g.size; n++)
        if (g.done[n].len)
          free(g.done[n].vec);
    }
    g.size = 0;
    free(g.done);
    g.done = ((void *)0);
  }
  free(g.num);
  g.num = ((void *)0);
  free(g.code);
  g.code = ((void *)0);
  string_free(&g.out);
}

abbrev «cleanup» := sourceTU_fn_cleanup

#[unproved]
c_fn static big_t count(int syms, int left, int len) {
  if (syms == left)
    return 1;
  ((void)(sizeof(((syms > left && left > 0 && len < g.max) ? 1 : 0))), __c_stmt_expr({ if (syms > left && left > 0 && len < g.max) { } else __assert_fail("syms > left && left > 0 && len < g.max", "examples/enough.c", 267, __PRETTY_FUNCTION__); }));
  size_t index = map(syms, left, len);
  big_t got = g.num[index];
  if (got)
    return got;
  int least = (left << 1) - syms;
  if (least < 0)
    least = 0;
  int most = (((code_t)left << (g.max - len)) - syms) / (((code_t)1 << (g.max - len)) - 1);
  big_t sum = 0;
  {
    int use = least;
    for (; use <= most; use++) {
      got = count(syms - use, (left - use) << 1, len + 1);
      sum += got;
      if (got == (big_t)-1 || sum < got)
        return (big_t)-1;
    }
  }
  ((void)(sizeof(((sum != 0) ? 1 : 0))), __c_stmt_expr({ if (sum != 0) { } else __assert_fail("sum != 0", "examples/enough.c", 297, __PRETTY_FUNCTION__); }));
  g.num[index] = sum;
  return sum;
}

abbrev «count» := sourceTU_fn_count

#[unproved]
c_fn static int been_here(int syms, int left, int len, int mem, int rem) {
  size_t index = map(syms, left, len);
  mem -= 1 << g.root;
  mem >>= 1;
  rem >>= 1;
  size_t offset = (mem >> 3) + rem;
  offset = ((offset * (offset + 1)) >> 1) + rem;
  int bit = 1 << (mem & 7);
  size_t length = g.done[index].len;
  if (offset < length && (g.done[index].vec[offset] & bit) != 0)
    return 1;
  if (length <= offset) {
    char * vector;
    if (length) {
      do {
        length <<= 1;
      } while (length <= offset);
      vector = realloc(g.done[index].vec, length);
      ((void)(sizeof(((vector != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (vector != ((void *)0) && "out of memory") { } else __assert_fail("vector != NULL && \"out of memory\"", "examples/enough.c", 334, __PRETTY_FUNCTION__); }));
      memset(vector + g.done[index].len, 0, length - g.done[index].len);
    } else {
      length = 16;
      while (length <= offset)
        length <<= 1;
      vector = calloc(length, 1);
      ((void)(sizeof(((vector != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (vector != ((void *)0) && "out of memory") { } else __assert_fail("vector != NULL && \"out of memory\"", "examples/enough.c", 344, __PRETTY_FUNCTION__); }));
    }
    g.done[index].len = length;
    g.done[index].vec = vector;
  }
  g.done[index].vec[offset] |= bit;
  return 0;
}

abbrev «been_here» := sourceTU_fn_been_here

#[unproved]
c_fn static void examine(int syms, int left, int len, int mem, int rem) {
  if (syms == left) {
    g.code[len] = left;
    while (rem < left) {
      left -= rem;
      rem = 1 << (len - g.root);
      mem += rem;
    }
    ((void)(sizeof(((rem == left) ? 1 : 0))), __c_stmt_expr({ if (rem == left) { } else __assert_fail("rem == left", "examples/enough.c", 373, __PRETTY_FUNCTION__); }));
    if (mem >= g.large) {
      if (mem > g.large) {
        g.large = mem;
        string_clear(&g.out);
      }
      syms = 0;
      left = 1 << g.max;
      {
        int bits = g.max;
        for (; bits > g.root; bits.-) {
          syms += g.code[bits];
          left -= g.code[bits];
          ((void)(sizeof((((left & 1) == 0) ? 1 : 0))), __c_stmt_expr({ if ((left & 1) == 0) { } else __assert_fail("(left & 1) == 0", "examples/enough.c", 390, __PRETTY_FUNCTION__); }));
          left >>= 1;
        }
      }
      string_printf(&g.out, "<%u, %u, %u>:", syms, g.root + 1, ((1 << g.root) - left) << 1);
      {
        int bits = g.root + 1;
        for (; bits <= g.max; bits++)
          if (g.code[bits])
            string_printf(&g.out, " %d[%d]", g.code[bits], bits);
      }
      string_printf(&g.out, "\x0a");
    }
    g.code[len] = 0;
    return;
  }
  if (been_here(syms, left, len, mem, rem))
    return;
  int least = (left << 1) - syms;
  if (least < 0)
    least = 0;
  int most = (((code_t)left << (g.max - len)) - syms) / (((code_t)1 << (g.max - len)) - 1);
  int use = least;
  while (rem < use) {
    use -= rem;
    rem = 1 << (len - g.root);
    mem += rem;
  }
  rem -= use;
  for (use = least; use <= most; use++) {
    g.code[len] = use;
    examine(syms - use, (left - use) << 1, len + 1, mem + (rem ? 1 << (len - g.root) : 0), rem << 1);
    if (rem == 0) {
      rem = 1 << (len - g.root);
      mem += rem;
    }
    rem.-;
  }
  g.code[len] = 0;
}

abbrev «examine» := sourceTU_fn_examine

#[unproved]
c_fn static void enough(int syms) {
  {
    int n = 0;
    for (; n <= g.max; n++)
      g.code[n] = 0;
  }
  string_clear(&g.out);
  g.large = 1 << g.root;
  if (g.root < g.max)
    {
      int n = 3;
      for (; n <= syms; n++)
        {
          int left = 2;
          for (; left < n; left += 2) {
            size_t index = map(n, left, g.root + 1);
            if (g.root + 1 < g.max && g.num[index])
              examine(n, left, g.root + 1, 1 << g.root, 0);
            if (g.num[index - 1] && n <= left << 1)
              examine((n - left) << 1, (n - left) << 1, g.root + 1, 1 << g.root, 0);
          }
        }
    }
  printf("maximum of %d table entries for root = %d\x0a", g.large, g.root);
  fputs(g.out.str, stdout);
}

abbrev «enough» := sourceTU_fn_enough

#[unproved]
c_fn int main(int argc, char * * argv) {
  g.code = ((void *)0);
  g.num = ((void *)0);
  g.done = ((void *)0);
  string_init(&g.out);
  int syms = 286;
  g.root = 9;
  g.max = 15;
  if (argc > 1) {
    syms = atoi(argv[1]);
    if (argc > 2) {
      g.root = atoi(argv[2]);
      if (argc > 3)
        g.max = atoi(argv[3]);
    }
  }
  if (argc > 4 || syms < 2 || g.root < 1 || g.max < 1) {
    fputs("invalid arguments, need: [sym >= 2 [root >= 1 [max >= 1]]]\x0a", stderr);
    return 1;
  }
  if (g.max > syms - 1)
    g.max = syms - 1;
  int bits = 0;
  {
    code_t word = 1;
    for (; word; word <<= 1)
      bits++;
  }
  if (g.max > bits || (code_t)(syms - 2) >= ((code_t)-1 >> (g.max - 1))) {
    fputs("abort: code length too long for internal types\x0a", stderr);
    return 1;
  }
  if ((code_t)(syms - 1) > ((code_t)1 << g.max) - 1) {
    fprintf(stderr, "%d symbols cannot be coded in %d bits\x0a", syms, g.max);
    return 1;
  }
  g.code = calloc(g.max + 1, (sizeof(int)));
  ((void)(sizeof(((g.code != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (g.code != ((void *)0) && "out of memory") { } else __assert_fail("g.code != NULL && \"out of memory\"", "examples/enough.c", 547, __PRETTY_FUNCTION__); }));
  if (syms == 2)
    g.num = ((void *)0);
  else {
    g.size = syms >> 1;
    int n = (syms - 1) >> 1;
    ((void)(sizeof(((g.size <= (size_t)-1 / n && "overflow") ? 1 : 0))), __c_stmt_expr({ if (g.size <= (size_t)-1 / n && "overflow") { } else __assert_fail("g.size <= (size_t)-1 / n && \"overflow\"", "examples/enough.c", 556, __PRETTY_FUNCTION__); }));
    g.size *= n;
    n = g.max - 1;
    ((void)(sizeof(((g.size <= (size_t)-1 / n && "overflow") ? 1 : 0))), __c_stmt_expr({ if (g.size <= (size_t)-1 / n && "overflow") { } else __assert_fail("g.size <= (size_t)-1 / n && \"overflow\"", "examples/enough.c", 559, __PRETTY_FUNCTION__); }));
    g.size *= n;
    g.num = calloc(g.size, (sizeof(big_t)));
    ((void)(sizeof(((g.num != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (g.num != ((void *)0) && "out of memory") { } else __assert_fail("g.num != NULL && \"out of memory\"", "examples/enough.c", 562, __PRETTY_FUNCTION__); }));
  }
  big_t sum = 0;
  {
    int n = 2;
    for (; n <= syms; n++) {
      big_t got = count(n, 2, 1);
      sum += got;
      ((void)(sizeof(((got != (big_t)-1 && sum >= got && "overflow") ? 1 : 0))), __c_stmt_expr({ if (got != (big_t)-1 && sum >= got && "overflow") { } else __assert_fail("got != (big_t)-1 && sum >= got && \"overflow\"", "examples/enough.c", 570, __PRETTY_FUNCTION__); }));
    }
  }
  printf("%llu total codes for 2 to %d symbols", sum, syms);
  if (g.max < syms - 1)
    printf(" (%d-bit length limit)\x0a", g.max);
  else
    puts(" (no length limit)");
  if (syms == 2)
    g.done = ((void *)0);
  else {
    g.done = calloc(g.size, (sizeof(struct tab)));
    ((void)(sizeof(((g.done != ((void *)0) && "out of memory") ? 1 : 0))), __c_stmt_expr({ if (g.done != ((void *)0) && "out of memory") { } else __assert_fail("g.done != NULL && \"out of memory\"", "examples/enough.c", 583, __PRETTY_FUNCTION__); }));
  }
  if (g.root > g.max)
    g.root = g.max;
  if ((code_t)syms < ((code_t)1 << (g.root + 1)))
    enough(syms);
  else
    fputs("cannot handle minimum code lengths > root", stderr);
  cleanup();
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.examples.Enough
