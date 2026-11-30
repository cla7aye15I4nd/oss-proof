-- upstream-unit: zlib-tools test/infcover.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.test.Infcover

open C99

c_tu_begin sourceTU "infcover.c"


c_typedef unsigned long size_t;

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strcat(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcat(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef z_stream * z_streamp;

c_struct gz_header_s {
  int text;
  uLong time;
  int xflags;
  int os;
  Bytef * extra;
  uInt extra_len;
  uInt extra_max;
  Bytef * name;
  uInt name_max;
  Bytef * comment;
  uInt comm_max;
  int hcrc;
  int done;
};

c_typedef struct gz_header_s gz_header;

c_typedef gz_header * gz_headerp;

c_proto extern const char * zlibVersion(void);

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int inflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int inflateSync(z_streamp strm);

c_proto extern int inflateCopy(z_streamp dest, z_streamp source);

c_proto extern int inflateReset2(z_streamp strm, int windowBits);

c_proto extern int inflatePrime(z_streamp strm, int bits, int value);

c_proto extern long inflateMark(z_streamp strm);

c_proto extern int inflateGetHeader(z_streamp strm, gz_headerp head);

c_typedef unsigned int (*in_func)(void *, unsigned char * *);

c_typedef int (*out_func)(void *, unsigned char *, unsigned int);

c_proto extern int inflateBack(z_streamp strm, in_func in, void * in_desc, out_func out, void * out_desc);

c_proto extern int inflateBackEnd(z_streamp strm);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_proto extern int inflateBackInit_(z_streamp strm, int windowBits, unsigned char * window, const char * version, int stream_size);

c_proto extern int inflateSyncPoint(z_streamp arg0);

c_proto extern int inflateUndermine(z_streamp arg0, int arg1);

c_typedef struct {
  unsigned char op;
  unsigned char bits;
  unsigned short val;
} code;

c_typedef enum { CODES, LENS, DISTS } codetype;

c_proto int inflate_table(codetype type, unsigned short * lens, unsigned int codes, code * * table, unsigned int * bits, unsigned short * work);

c_typedef enum { HEAD = 16180, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC } inflate_mode;

c_struct inflate_state {
  z_streamp strm;
  inflate_mode mode;
  int last;
  int wrap;
  int reqwrap;
  int havedict;
  int flags;
  unsigned int dmax;
  unsigned long check;
  unsigned long total;
  gz_headerp head;
  unsigned int reqbits;
  unsigned int wbits;
  unsigned int wsize;
  unsigned int whave;
  unsigned int wnext;
  unsigned char * window;
  unsigned long hold;
  unsigned int bits;
  unsigned int length;
  unsigned int offset;
  unsigned int extra;
  const code * lencode;
  const code * distcode;
  unsigned int lenbits;
  unsigned int distbits;
  unsigned int ncode;
  unsigned int nlen;
  unsigned int ndist;
  unsigned int have;
  code * next;
  unsigned short lens[320];
  unsigned short work[288];
  code codes[1732];
  int sane;
  int back;
  unsigned int was;
};

c_struct mem_item {
  void * ptr;
  size_t size;
  struct mem_item * next;
};

c_struct mem_zone {
  struct mem_item * first;
  size_t total;
  size_t highwater;
  size_t limit;
  int notlifo;
  int rogue;
};

#[unproved]
c_fn static void * mem_alloc(void * mem, unsigned int count, unsigned int size) {
  void * ptr;
  struct mem_item * item;
  struct mem_zone * zone = mem;
  size_t len = count * (size_t)size;
  if (zone == ((void *)0) || (zone->limit && zone->total + len > zone->limit))
    return ((void *)0);
  ptr = malloc(len);
  if (ptr == ((void *)0))
    return ((void *)0);
  memset(ptr, 165, len);
  item = malloc((sizeof(struct mem_item)));
  if (item == ((void *)0)) {
    free(ptr);
    return ((void *)0);
  }
  item->ptr = ptr;
  item->size = len;
  item->next = zone->first;
  zone->first = item;
  zone->total += item->size;
  if (zone->total > zone->highwater)
    zone->highwater = zone->total;
  return ptr;
}

abbrev «mem_alloc» := sourceTU_fn_mem_alloc

#[unproved]
c_fn static void mem_free(void * mem, void * ptr) {
  struct mem_item * item;
  struct mem_item * next;
  struct mem_zone * zone = mem;
  if (zone == ((void *)0)) {
    free(ptr);
    return;
  }
  next = zone->first;
  if (next) {
    if (next->ptr == ptr)
      zone->first = next->next;
    else {
      do {
        item = next;
        next = item->next;
      } while (next != ((void *)0) && next->ptr != ptr);
      if (next) {
        item->next = next->next;
        zone->notlifo++;
      }
    }
  }
  if (next) {
    zone->total -= next->size;
    free(next);
  } else
    zone->rogue++;
  free(ptr);
}

abbrev «mem_free» := sourceTU_fn_mem_free

#[unproved]
c_fn static void mem_setup(z_stream * strm) {
  struct mem_zone * zone;
  zone = malloc((sizeof(struct mem_zone)));
  ((void)(sizeof(((zone != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (zone != ((void *)0)) { } else __assert_fail("zone != NULL", "test/infcover.c", 163, __PRETTY_FUNCTION__); }));
  zone->first = ((void *)0);
  zone->total = 0;
  zone->highwater = 0;
  zone->limit = 0;
  zone->notlifo = 0;
  zone->rogue = 0;
  strm->opaque = zone;
  strm->zalloc = mem_alloc;
  strm->zfree = mem_free;
}

abbrev «mem_setup» := sourceTU_fn_mem_setup

#[unproved]
c_fn static void mem_limit(z_stream * strm, size_t limit) {
  struct mem_zone * zone = strm->opaque;
  zone->limit = limit;
}

abbrev «mem_limit» := sourceTU_fn_mem_limit

#[unproved]
c_fn static void mem_used(z_stream * strm, char * prefix) {
  struct mem_zone * zone = strm->opaque;
  fprintf(stderr, "%s: %zu allocated\x0a", prefix, zone->total);
}

abbrev «mem_used» := sourceTU_fn_mem_used

#[unproved]
c_fn static void mem_high(z_stream * strm, char * prefix) {
  struct mem_zone * zone = strm->opaque;
  fprintf(stderr, "%s: %zu high water mark\x0a", prefix, zone->highwater);
}

abbrev «mem_high» := sourceTU_fn_mem_high

#[unproved]
c_fn static void mem_done(z_stream * strm, char * prefix) {
  int count = 0;
  struct mem_item * item;
  struct mem_item * next;
  struct mem_zone * zone = strm->opaque;
  mem_high(strm, prefix);
  item = zone->first;
  while (item != ((void *)0)) {
    free(item->ptr);
    next = item->next;
    free(item);
    item = next;
    count++;
  }
  if (count || zone->total)
    fprintf(stderr, "** %s: %zu bytes in %d blocks not freed\x0a", prefix, zone->total, count);
  if (zone->notlifo)
    fprintf(stderr, "** %s: %d frees not LIFO\x0a", prefix, zone->notlifo);
  if (zone->rogue)
    fprintf(stderr, "** %s: %d frees not recognized\x0a", prefix, zone->rogue);
  free(zone);
  strm->opaque = 0;
  strm->zalloc = 0;
  strm->zfree = 0;
}

abbrev «mem_done» := sourceTU_fn_mem_done

#[unproved]
c_fn static unsigned char * h2b(const char * hex, unsigned int * len) {
  unsigned char * in;
  unsigned char * re;
  unsigned int next;
  unsigned int val;
  in = malloc((strlen(hex) + 1) >> 1);
  if (in == ((void *)0))
    return ((void *)0);
  next = 0;
  val = 1;
  do {
    if (*hex >= '0' && *hex <= '9')
      val = (val << 4) + *hex - '0';
    else
      if (*hex >= 'A' && *hex <= 'F')
        val = (val << 4) + *hex - 'A' + 10;
      else
        if (*hex >= 'a' && *hex <= 'f')
          val = (val << 4) + *hex - 'a' + 10;
        else
          if (val != 1 && val < 32)
            val += 240;
    if (val > 255) {
      in[next++] = val & 255;
      val = 1;
    }
  } while (*hex++);
  if (len != ((void *)0))
    *len = next;
  re = realloc(in, next);
  return re == ((void *)0) ? in : re;
}

abbrev «h2b» := sourceTU_fn_h2b

#[unproved]
c_fn static void inf(char * hex, char * what, unsigned int step, int win, unsigned int len, int err) {
  int ret;
  unsigned int have;
  unsigned char * in;
  unsigned char * out;
  z_stream strm;
  z_stream copy;
  gz_header head;
  mem_setup(&strm);
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit2_((&strm), (win), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0) {
    mem_done(&strm, what);
    return;
  }
  out = malloc(len ? len : 1);
  ((void)(sizeof(((out != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (out != ((void *)0)) { } else __assert_fail("out != NULL", "test/infcover.c", 301, __PRETTY_FUNCTION__); }));
  if (win == 47) {
    head.extra = out;
    head.extra_max = len;
    head.name = out;
    head.name_max = len;
    head.comment = out;
    head.comm_max = len;
    ret = inflateGetHeader(&strm, &head);
    ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 309, __PRETTY_FUNCTION__); }));
  }
  in = h2b(hex, &have);
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "test/infcover.c", 311, __PRETTY_FUNCTION__); }));
  if (step == 0 || step > have)
    step = have;
  strm.avail_in = step;
  have -= step;
  strm.next_in = in;
  do {
    strm.avail_out = len;
    strm.next_out = out;
    ret = inflate(&strm, 0);
    ((void)(sizeof(((err == 9 || ret == err) ? 1 : 0))), __c_stmt_expr({ if (err == 9 || ret == err) { } else __assert_fail("err == 9 || ret == err", "test/infcover.c", 320, __PRETTY_FUNCTION__); }));
    if (ret != 0 && ret != (-5) && ret != 2)
      break;
    if (ret == 2) {
      ret = inflateSetDictionary(&strm, in, 1);
      ((void)(sizeof(((ret == (-3)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-3)) { } else __assert_fail("ret == Z_DATA_ERROR", "test/infcover.c", 325, __PRETTY_FUNCTION__); }));
      mem_limit(&strm, 1);
      ret = inflateSetDictionary(&strm, out, 0);
      ((void)(sizeof(((ret == (-4)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-4)) { } else __assert_fail("ret == Z_MEM_ERROR", "test/infcover.c", 328, __PRETTY_FUNCTION__); }));
      mem_limit(&strm, 0);
      ((struct inflate_state *)strm.state)->mode = DICT;
      ret = inflateSetDictionary(&strm, out, 0);
      ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 332, __PRETTY_FUNCTION__); }));
      ret = inflate(&strm, 0);
      ((void)(sizeof(((ret == (-5)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-5)) { } else __assert_fail("ret == Z_BUF_ERROR", "test/infcover.c", 333, __PRETTY_FUNCTION__); }));
    }
    ret = inflateCopy(&copy, &strm);
    ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 335, __PRETTY_FUNCTION__); }));
    ret = inflateEnd(&copy);
    ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 336, __PRETTY_FUNCTION__); }));
    err = 9;
    have += strm.avail_in;
    strm.avail_in = step > have ? have : step;
    have -= strm.avail_in;
  } while (strm.avail_in);
  free(in);
  free(out);
  ret = inflateReset2(&strm, -8);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 344, __PRETTY_FUNCTION__); }));
  ret = inflateEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 345, __PRETTY_FUNCTION__); }));
  mem_done(&strm, what);
}

abbrev «inf» := sourceTU_fn_inf

#[unproved]
c_fn static void cover_support(void) {
  int ret;
  z_stream strm;
  mem_setup(&strm);
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit_((&strm), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 358, __PRETTY_FUNCTION__); }));
  mem_used(&strm, "inflate init");
  ret = inflatePrime(&strm, 5, 31);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 360, __PRETTY_FUNCTION__); }));
  ret = inflatePrime(&strm, -1, 0);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 361, __PRETTY_FUNCTION__); }));
  ret = inflateSetDictionary(&strm, 0, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 363, __PRETTY_FUNCTION__); }));
  ret = inflateReset2(&strm, -15);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 364, __PRETTY_FUNCTION__); }));
  ret = inflateSetDictionary(&strm, 0, 1);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 366, __PRETTY_FUNCTION__); }));
  ret = inflateEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 367, __PRETTY_FUNCTION__); }));
  mem_done(&strm, "prime");
  inf("63 0", "force window allocation", 0, -15, 1, 0);
  inf("63 18 5", "force window replacement", 0, -8, 259, 0);
  inf("63 18 68 30 d0 0 0", "force split window update", 4, -8, 259, 0);
  inf("3 0", "use fixed blocks", 0, -15, 1, 1);
  inf("", "bad window size", 0, 1, 0, (-2));
  mem_setup(&strm);
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit_(&strm, "!", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == (-6)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-6)) { } else __assert_fail("ret == Z_VERSION_ERROR", "test/infcover.c", 380, __PRETTY_FUNCTION__); }));
  mem_done(&strm, "wrong version");
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit_((&strm), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 385, __PRETTY_FUNCTION__); }));
  ret = inflateEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 386, __PRETTY_FUNCTION__); }));
  fputs("inflate built-in memory routines\x0a", stderr);
}

abbrev «cover_support» := sourceTU_fn_cover_support

#[unproved]
c_fn static void cover_wrap(void) {
  int ret;
  z_stream strm;
  z_stream copy;
  unsigned char dict[257];
  ret = inflate(0, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 397, __PRETTY_FUNCTION__); }));
  ret = inflateEnd(0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 398, __PRETTY_FUNCTION__); }));
  ret = inflateCopy(0, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 399, __PRETTY_FUNCTION__); }));
  fputs("inflate bad parameters\x0a", stderr);
  inf("1f 8b 0 0", "bad gzip method", 0, 31, 0, (-3));
  inf("1f 8b 8 80", "bad gzip flags", 0, 31, 0, (-3));
  inf("77 85", "bad zlib method", 0, 15, 0, (-3));
  inf("8 99", "set window size from header", 0, 0, 0, 0);
  inf("78 9c", "bad zlib window size", 0, 8, 0, (-3));
  inf("78 9c 63 0 0 0 1 0 1", "check adler32", 0, 15, 1, 1);
  inf("1f 8b 8 1e 0 0 0 0 0 0 1 0 0 0 0 0 0", "bad header crc", 0, 47, 1, (-3));
  inf("1f 8b 8 2 0 0 0 0 0 0 1d 26 3 0 0 0 0 0 0 0 0 0", "check gzip length", 0, 47, 0, 1);
  inf("78 90", "bad zlib header check", 0, 47, 0, (-3));
  inf("8 b8 0 0 0 1", "need dictionary", 0, 8, 0, 2);
  inf("78 9c 63 0", "compute adler32", 0, 15, 1, 0);
  mem_setup(&strm);
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit2_((&strm), (-8), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  strm.avail_in = 2;
  strm.next_in = (void *)"c";
  strm.avail_out = 1;
  strm.next_out = (void *)&ret;
  mem_limit(&strm, 1);
  ret = inflate(&strm, 0);
  ((void)(sizeof(((ret == (-4)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-4)) { } else __assert_fail("ret == Z_MEM_ERROR", "test/infcover.c", 425, __PRETTY_FUNCTION__); }));
  ret = inflate(&strm, 0);
  ((void)(sizeof(((ret == (-4)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-4)) { } else __assert_fail("ret == Z_MEM_ERROR", "test/infcover.c", 426, __PRETTY_FUNCTION__); }));
  mem_limit(&strm, 0);
  memset(dict, 0, 257);
  ret = inflateSetDictionary(&strm, dict, 257);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 430, __PRETTY_FUNCTION__); }));
  mem_limit(&strm, ((sizeof(struct inflate_state)) << 1) + 256);
  ret = inflatePrime(&strm, 16, 0);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 432, __PRETTY_FUNCTION__); }));
  strm.avail_in = 2;
  strm.next_in = (void *)__c_bytes "80";
  ret = inflateSync(&strm);
  ((void)(sizeof(((ret == (-3)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-3)) { } else __assert_fail("ret == Z_DATA_ERROR", "test/infcover.c", 435, __PRETTY_FUNCTION__); }));
  ret = inflate(&strm, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 436, __PRETTY_FUNCTION__); }));
  strm.avail_in = 4;
  strm.next_in = (void *)__c_bytes "0000ffff";
  ret = inflateSync(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 439, __PRETTY_FUNCTION__); }));
  (void)inflateSyncPoint(&strm);
  ret = inflateCopy(&copy, &strm);
  ((void)(sizeof(((ret == (-4)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-4)) { } else __assert_fail("ret == Z_MEM_ERROR", "test/infcover.c", 441, __PRETTY_FUNCTION__); }));
  mem_limit(&strm, 0);
  ret = inflateUndermine(&strm, 1);
  ((void)(sizeof(((ret == (-3)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-3)) { } else __assert_fail("ret == Z_DATA_ERROR", "test/infcover.c", 443, __PRETTY_FUNCTION__); }));
  (void)inflateMark(&strm);
  ret = inflateEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 445, __PRETTY_FUNCTION__); }));
  mem_done(&strm, "miscellaneous, force memory errors");
}

abbrev «cover_wrap» := sourceTU_fn_cover_wrap

#[unproved]
c_fn static unsigned int pull(void * desc, unsigned char * * buf) {
  static unsigned int next = 0;
  static unsigned char dat[4] = { 99, 0, 2, 0 };
  struct inflate_state * state;
  if (desc == 0) {
    next = 0;
    return 0;
  }
  state = (void *)((z_stream *)desc)->state;
  if (state != 0)
    state->mode = SYNC;
  return next < (sizeof((dat))) ? (*buf = dat + next++, 1) : 0;
}

abbrev «pull» := sourceTU_fn_pull

#[unproved]
c_fn static int push(void * desc, unsigned char * buf, unsigned int len) {
  (void)buf;
  (void)len;
  return desc != 0;
}

abbrev «push» := sourceTU_fn_push

#[unproved]
c_fn static void cover_back(void) {
  int ret;
  z_stream strm;
  unsigned char win[32768];
  ret = inflateBackInit_(0, 0, win, 0, 0);
  ((void)(sizeof(((ret == (-6)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-6)) { } else __assert_fail("ret == Z_VERSION_ERROR", "test/infcover.c", 481, __PRETTY_FUNCTION__); }));
  ret = inflateBackInit_((0), (0), (win), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 482, __PRETTY_FUNCTION__); }));
  ret = inflateBack(0, 0, 0, 0, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 484, __PRETTY_FUNCTION__); }));
  ret = inflateBackEnd(0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 485, __PRETTY_FUNCTION__); }));
  fputs("inflateBack bad parameters\x0a", stderr);
  mem_setup(&strm);
  ret = inflateBackInit_((&strm), (15), (win), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 489, __PRETTY_FUNCTION__); }));
  strm.avail_in = 2;
  strm.next_in = (void *)"\x03";
  ret = inflateBack(&strm, pull, 0, push, 0);
  ((void)(sizeof(((ret == 1) ? 1 : 0))), __c_stmt_expr({ if (ret == 1) { } else __assert_fail("ret == Z_STREAM_END", "test/infcover.c", 493, __PRETTY_FUNCTION__); }));
  strm.avail_in = 3;
  strm.next_in = (void *)"c\x00";
  ret = inflateBack(&strm, pull, 0, push, &strm);
  ((void)(sizeof(((ret == (-5)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-5)) { } else __assert_fail("ret == Z_BUF_ERROR", "test/infcover.c", 498, __PRETTY_FUNCTION__); }));
  ret = inflateBack(&strm, pull, &strm, push, 0);
  ((void)(sizeof(((ret == (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-2)) { } else __assert_fail("ret == Z_STREAM_ERROR", "test/infcover.c", 501, __PRETTY_FUNCTION__); }));
  ret = inflateBackEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 502, __PRETTY_FUNCTION__); }));
  mem_done(&strm, "inflateBack bad state");
  ret = inflateBackInit_((&strm), (15), (win), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 505, __PRETTY_FUNCTION__); }));
  ret = inflateBackEnd(&strm);
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 506, __PRETTY_FUNCTION__); }));
  fputs("inflateBack built-in memory routines\x0a", stderr);
}

abbrev «cover_back» := sourceTU_fn_cover_back

#[unproved]
c_fn static int try(char * hex, char * id, int err) {
  int ret;
  unsigned int len;
  unsigned int size;
  unsigned char * in;
  unsigned char * out;
  unsigned char * win;
  char * prefix;
  z_stream strm;
  in = h2b(hex, &len);
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "test/infcover.c", 521, __PRETTY_FUNCTION__); }));
  size = len << 3;
  out = malloc(size);
  ((void)(sizeof(((out != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (out != ((void *)0)) { } else __assert_fail("out != NULL", "test/infcover.c", 526, __PRETTY_FUNCTION__); }));
  win = malloc(32768);
  ((void)(sizeof(((win != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (win != ((void *)0)) { } else __assert_fail("win != NULL", "test/infcover.c", 528, __PRETTY_FUNCTION__); }));
  prefix = malloc(strlen(id) + 6);
  ((void)(sizeof(((prefix != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (prefix != ((void *)0)) { } else __assert_fail("prefix != NULL", "test/infcover.c", 530, __PRETTY_FUNCTION__); }));
  strcpy(prefix, id);
  strcat(prefix, "-late");
  mem_setup(&strm);
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit2_((&strm), (err < 0 ? 47 : -15), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 539, __PRETTY_FUNCTION__); }));
  strm.avail_in = len;
  strm.next_in = in;
  do {
    strm.avail_out = size;
    strm.next_out = out;
    ret = inflate(&strm, 6);
    ((void)(sizeof(((ret != (-2) && ret != (-4)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2) && ret != (-4)) { } else __assert_fail("ret != Z_STREAM_ERROR && ret != Z_MEM_ERROR", "test/infcover.c", 546, __PRETTY_FUNCTION__); }));
    if (ret == (-3) || ret == 2)
      break;
  } while (strm.avail_in || strm.avail_out == 0);
  if (err) {
    ((void)(sizeof(((ret == (-3)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-3)) { } else __assert_fail("ret == Z_DATA_ERROR", "test/infcover.c", 551, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((strcmp(id, strm.msg) == 0) ? 1 : 0))), __c_stmt_expr({ if (strcmp(id, strm.msg) == 0) { } else __assert_fail("strcmp(id, strm.msg) == 0", "test/infcover.c", 552, __PRETTY_FUNCTION__); }));
  }
  inflateEnd(&strm);
  mem_done(&strm, prefix);
  if (err >= 0) {
    strcpy(prefix, id);
    strcat(prefix, "-back");
    mem_setup(&strm);
    ret = inflateBackInit_((&strm), (15), (win), "1.4.0.1-motley", (int)(sizeof(z_stream)));
    ((void)(sizeof(((ret == 0) ? 1 : 0))), __c_stmt_expr({ if (ret == 0) { } else __assert_fail("ret == Z_OK", "test/infcover.c", 563, __PRETTY_FUNCTION__); }));
    strm.avail_in = len;
    strm.next_in = in;
    ret = inflateBack(&strm, pull, 0, push, 0);
    ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "test/infcover.c", 567, __PRETTY_FUNCTION__); }));
    if (err) {
      ((void)(sizeof(((ret == (-3)) ? 1 : 0))), __c_stmt_expr({ if (ret == (-3)) { } else __assert_fail("ret == Z_DATA_ERROR", "test/infcover.c", 569, __PRETTY_FUNCTION__); }));
      ((void)(sizeof(((strcmp(id, strm.msg) == 0) ? 1 : 0))), __c_stmt_expr({ if (strcmp(id, strm.msg) == 0) { } else __assert_fail("strcmp(id, strm.msg) == 0", "test/infcover.c", 570, __PRETTY_FUNCTION__); }));
    }
    inflateBackEnd(&strm);
    mem_done(&strm, prefix);
  }
  free(prefix);
  free(win);
  free(out);
  free(in);
  return ret;
}

abbrev «try» := sourceTU_fn_try

#[unproved]
c_fn static void cover_inflate(void) {
  try("0 0 0 0 0", "invalid stored block lengths", 1);
  try("3 0", "fixed", 0);
  try("6", "invalid block type", 1);
  try("1 1 0 fe ff 0", "stored", 0);
  try("fc 0 0", "too many length or distance symbols", 1);
  try("4 0 fe ff", "invalid code lengths set", 1);
  try("4 0 24 49 0", "invalid bit length repeat", 1);
  try("4 0 24 e9 ff ff", "invalid bit length repeat", 1);
  try("4 0 24 e9 ff 6d", "invalid code -- missing end-of-block", 1);
  try("4 80 49 92 24 49 92 24 71 ff ff 93 11 0", "invalid literal/lengths set", 1);
  try("4 80 49 92 24 49 92 24 f b4 ff ff c3 84", "invalid distances set", 1);
  try("4 c0 81 8 0 0 0 0 20 7f eb b 0 0", "invalid literal/length code", 1);
  try("2 7e ff ff", "invalid distance code", 1);
  try("c c0 81 0 0 0 0 0 90 ff 6b 4 0", "invalid distance too far back", 1);
  try("1f 8b 8 0 0 0 0 0 0 0 3 0 0 0 0 1", "incorrect data check", -1);
  try("1f 8b 8 0 0 0 0 0 0 0 3 0 0 0 0 0 0 0 0 1", "incorrect length check", -1);
  try("5 c0 21 d 0 0 0 80 b0 fe 6d 2f 91 6c", "pull 17", 0);
  try("5 e0 81 91 24 cb b2 2c 49 e2 f 2e 8b 9a 47 56 9f fb fe ec d2 ff 1f", "long code", 0);
  try("ed c0 1 1 0 0 0 40 20 ff 57 1b 42 2c 4f", "length extra", 0);
  try("ed cf c1 b1 2c 47 10 c4 30 fa 6f 35 1d 1 82 59 3d fb be 2e 2a fc f c", "long distance and extra", 0);
  try("ed c0 81 0 0 0 0 80 a0 fd a9 17 a9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6", "window end", 0);
  inf("2 8 20 80 0 3 0", "inflate_fast TYPE return", 0, -15, 258, 1);
  inf("63 18 5 40 c 0", "window wrap", 3, -8, 300, 0);
}

abbrev «cover_inflate» := sourceTU_fn_cover_inflate

#[unproved]
c_fn static void cover_trees(void) {
  int ret;
  unsigned int bits;
  unsigned short lens[16];
  unsigned short work[16];
  code * next;
  code table[400];
  for (bits = 0; bits < 15; bits++)
    lens[bits] = (unsigned short)(bits + 1);
  lens[15] = 15;
  next = table;
  bits = 15;
  ret = inflate_table(DISTS, lens, 16, &next, &bits, work);
  ((void)(sizeof(((ret == 1) ? 1 : 0))), __c_stmt_expr({ if (ret == 1) { } else __assert_fail("ret == 1", "test/infcover.c", 636, __PRETTY_FUNCTION__); }));
  next = table;
  bits = 1;
  ret = inflate_table(DISTS, lens, 16, &next, &bits, work);
  ((void)(sizeof(((ret == 1) ? 1 : 0))), __c_stmt_expr({ if (ret == 1) { } else __assert_fail("ret == 1", "test/infcover.c", 640, __PRETTY_FUNCTION__); }));
  fputs("inflate_table not enough errors\x0a", stderr);
}

abbrev «cover_trees» := sourceTU_fn_cover_trees

#[unproved]
c_fn static void cover_fast(void) {
  inf("e5 e0 81 ad 6d cb b2 2c c9 01 1e 59 63 ae 7d ee fb 4d fd b5 35 41 68 ff 7f 0f 0 0 0", "fast length extra bits", 0, -8, 258, (-3));
  inf("25 fd 81 b5 6d 59 b6 6a 49 ea af 35 6 34 eb 8c b9 f6 b9 1e ef 67 49 50 fe ff ff 3f 0 0", "fast distance extra bits", 0, -8, 258, (-3));
  inf("3 7e 0 0 0 0 0", "fast invalid distance code", 0, -8, 258, (-3));
  inf("1b 7 0 0 0 0 0", "fast invalid literal/length code", 0, -8, 258, (-3));
  inf("d c7 1 ae eb 38 c 4 41 a0 87 72 de df fb 1f b8 36 b1 38 5d ff ff 0", "fast 2nd level codes and too far back", 0, -8, 258, (-3));
  inf("63 18 5 8c 10 8 0 0 0 0", "very common case", 0, -8, 259, 0);
  inf("63 60 60 18 c9 0 8 18 18 18 26 c0 28 0 29 0 0 0", "contiguous and wrap around window", 6, -8, 259, 0);
  inf("63 0 3 0 0 0 0 0", "copy direct from output", 0, -8, 259, 1);
}

abbrev «cover_fast» := sourceTU_fn_cover_fast

#[unproved]
c_fn static void cover_fast64(void) {
  char * longcodes = "ed ef d1 92 24 49 92 24 cb 7e 2b 5e 16 35 8f ec ff ff 0 2a 80 79 d9 87 f3 9 f7 22 1d 96 55 1b 8f ce 5b fe 7f bb f7 fd fe fe fd ef bf ff df ff fd 7f ff cf ff f7 ff e1 ff f9 7f fc 7f fc 1f fe ff ff bf ff ff ff c0 ff fc ff e0 bf ff 80 0";
  char * win12 = "4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 28 2c 2a 2e 29 2d 2b af a8 ac 1a 95 19 d 9b d1 b0 1a d ab d1 b0 1a d ab d1 b0 1a 75 c3 68 58 8d 86 d5 68 cc 8f 86 d5 68 58 8d 86 d5 68 58 8d 86 d5 68 58 8d 86 db 68 58 8d c6 d5 68 58 8d 96 d3 a3 61 35 1a 56 a3 ad ae d1 b0 1a f5 e9 68 58 8d 86 ee 68 58 8d 86 d5 68 df 7d 34 ac 46 d3 e1 68 58 8d ba 6d 34 ac 46 c3 6a 34 45 8c 86 d5 68 6b 66 34 ac 46 5b e6 a3 61 35 1a 56 a3 e1 39 1a 56 a3 71 38 1a 56 a3 f1 3b 1a 56 a3 61 35 5a 5a 8f 86 d5 68 8 8c 86 55 6a 5e a 0";
  char * win9 = "4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 28 2c 2a 2e 29 2d 2b af a8 ac 1a 95 19 5 a3 61 35 1a e7 a3 76 8c a2 d1 f8 1f d 83 51 38 1a 1f a3 8a 46 63 70 94 1e d cc d4 bc 14 0";
  inf(longcodes, "fast long codes", 0, -15, 1000, 1);
  inf("4a 4c 4a 6 2c 25 35 2d 3d 23 33 2b 3b 27 37 2f bf a0 b0 a8 b8 a4 b4 ac bc a2 b2 2a 31 29 39 25 35 2d 3d 23 33 2b 3b 27 37 2f bf 0 0", "fast end of block", 0, -15, 300, 1);
  inf(longcodes, "long codes in small pieces", 3, -15, 100, 0);
  try(longcodes, "long codes", 0);
  inf(win12, "fast window copies", 0, -12, 600, 0);
  inf(win9, "fast window write index zero", 0, -9, 600, 0);
  inf("4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 40 d8 91 98 94 9c 92 9a 96 9e 91 99 95 9d 93 9b 97 5f 50 58 54 5c 52 5a 56 5e 51 59 95 98 94 9c 92 9a 6 0", "fast too far back", 0, -15, 300, (-3));
  inf("4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 18 4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 28 2c 2a 2e 29 2d 2b af a8 ac 4a 4c 4a 4e 49 4d 3 0", "fast invalid literal/length code", 0, -15, 300, (-3));
  inf("4b 4c 4a 4e 49 4d 4b cf c8 cc ca ce c9 cd cb 2f 0 be c4 a4 e4 94 d4 b4 f4 8c cc ac ec 9c dc bc fc 82 c2 a2 e2 92 d2 b2 f2 8a ca aa c4 a4 e4 94 d4 34 0", "fast invalid distance code", 0, -15, 300, (-3));
}

abbrev «cover_fast64» := sourceTU_fn_cover_fast64

#[unproved]
c_fn int main(void) {
  fprintf(stderr, "%s\x0a", zlibVersion());
  cover_support();
  cover_wrap();
  cover_back();
  cover_inflate();
  cover_trees();
  cover_fast();
  cover_fast64();
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.test.Infcover
