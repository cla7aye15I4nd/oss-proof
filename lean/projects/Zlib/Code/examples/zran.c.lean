import C99.DSL

/- zran.c -- example of deflate stream indexing and random access
 * Copyright (C) 2005, 2012, 2018, 2023, 2024, 2025 Mark Adler
 * For conditions of distribution and use, see copyright notice in zlib.h
 * Version 1.7  16 May 2025  Mark Adler -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Examples.zran

open C99

c_tu_begin sourceTU "examples/zran.c"


c_typedef unsigned long size_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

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
  int _flags2;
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
  size_t __pad5;
  int _mode;
  char _unused2[20];
};

c_typedef __off_t off_t;

c_pp "extern int getc(FILE *) __attribute__((nonnull(1)));"
c_proto extern int getc(FILE * __stream);

c_pp "extern int ungetc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int ungetc(int __c, FILE * __stream);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseeko(FILE *, __off_t, int) __attribute__((nonnull(1)));"
c_proto extern int fseeko(FILE * __stream, __off_t __off, int __whence);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef long ptrdiff_t;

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

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int inflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int inflateReset2(z_streamp strm, int windowBits);

c_proto extern int inflatePrime(z_streamp strm, int bits, int value);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_struct point {
  off_t out;
  off_t in;
  int bits;
  unsigned int dict;
  unsigned char * window;
};

c_typedef struct point point_t;

c_struct deflate_index {
  int have;
  int mode;
  off_t length;
  point_t * list;
  z_stream strm;
};

c_proto int deflate_index_build(FILE * in, off_t span, struct deflate_index * * built);

c_proto ptrdiff_t deflate_index_extract(FILE * in, struct deflate_index * index, off_t offset, unsigned char * buf, size_t len);

c_proto void deflate_index_free(struct deflate_index * index);

c_fn void deflate_index_free(struct deflate_index * index) {
  if (index != ((void *)0)) {
    while (index->have)
      free(index->list[.-index->have].window);
    free(index->list);
    index->list = ((void *)0);
    inflateEnd(&index->strm);
    free(index);
  }
}

c_fn static struct deflate_index * add_point(struct deflate_index * index, off_t in, off_t out, off_t beg, unsigned char * window) {
  if (index->have == index->mode) {
    index->mode = index->mode ? index->mode << 1 : 8;
    point_t * next = realloc(index->list, (sizeof(point_t)) * index->mode);
    if (next == ((void *)0))
      return ((void *)0);
    index->list = next;
  }
  point_t * next = (point_t *)(index->list) + index->have++;
  if (index->have < 0)
    return ((void *)0);
  next->out = out;
  next->in = in;
  next->bits = index->strm.data_type & 7;
  next->dict = out - beg > 32768U ? 32768U : (unsigned int)(out - beg);
  next->window = malloc(next->dict);
  if (next->window == ((void *)0))
    return ((void *)0);
  unsigned int recent = 32768U - index->strm.avail_out;
  unsigned int copy = recent > next->dict ? next->dict : recent;
  memcpy(next->window + next->dict - copy, window + recent - copy, copy);
  copy = next->dict - copy;
  memcpy(next->window, window + 32768U - copy, copy);
  return index;
}

c_fn int deflate_index_build(FILE * in, off_t span, struct deflate_index * * built) {
  *built = ((void *)0);
  struct deflate_index * index = malloc((sizeof(struct deflate_index)));
  if (index == ((void *)0))
    return (-4);
  index->have = 0;
  index->mode = 0;
  index->list = ((void *)0);
  index->strm.state = 0;
  index->strm.avail_in = 0;
  index->strm.avail_out = 0;
  unsigned char buf[16384];
  unsigned char win[32768] = { 0 };
  off_t totin = 0;
  off_t totout = 0;
  off_t beg = 0;
  int mode = 0;
  int ret;
  off_t last;
  do {
    if (index->strm.avail_in == 0) {
      index->strm.avail_in = fread(buf, 1, (sizeof((buf))), in);
      totin += index->strm.avail_in;
      index->strm.next_in = buf;
      if (index->strm.avail_in < (sizeof((buf))) && ferror(in)) {
        ret = (-1);
        break;
      }
      if (mode == 0) {
        mode = index->strm.avail_in == 0 ? -15 : (index->strm.next_in[0] & 15) == 8 ? 15 : index->strm.next_in[0] == 31 ? 31 : -15;
        index->strm.zalloc = 0;
        index->strm.zfree = 0;
        index->strm.opaque = 0;
        ret = inflateInit2_((&index->strm), (mode), "1.4.0.1-motley", (int)(sizeof(z_stream)));
        if (ret != 0)
          break;
      }
    }
    if (index->strm.avail_out == 0) {
      index->strm.avail_out = (sizeof((win)));
      index->strm.next_out = win;
    }
    if (mode == -15 && index->have == 0)
      index->strm.data_type = 128;
    else {
      unsigned int before = index->strm.avail_out;
      ret = inflate(&index->strm, 5);
      totout += before - index->strm.avail_out;
    }
    if ((index->strm.data_type & 192) == 128 && (index->have == 0 || totout - last >= span)) {
      index = add_point(index, totin - index->strm.avail_in, totout, beg, win);
      if (index == ((void *)0)) {
        ret = (-4);
        break;
      }
      last = totout;
    }
    if (ret == 1 && mode == 31 && (index->strm.avail_in || ungetc(getc(in), in) != (-1))) {
      ret = inflateReset2(&index->strm, 31);
      beg = totout;
    }
  } while (ret == 0);
  if (ret != 1) {
    deflate_index_free(index);
    return ret == 2 ? (-3) : ret;
  }
  index->mode = mode;
  index->length = totout;
  *built = index;
  return index->have;
}

c_fn ptrdiff_t deflate_index_extract(FILE * in, struct deflate_index * index, off_t offset, unsigned char * buf, size_t len) {
  if (index == ((void *)0) || index->have < 1 || index->list[0].out != 0 || index->strm.state == 0)
    return (-2);
  if (len == 0 || offset < 0 || offset >= index->length)
    return 0;
  int lo = -1;
  int hi = index->have;
  point_t * point = index->list;
  while (hi - lo > 1) {
    int mid = (lo + hi) >> 1;
    if (offset < point[mid].out)
      hi = mid;
    else
      lo = mid;
  }
  point += lo;
  int ret = fseeko(in, point->in - (point->bits ? 1 : 0), 0);
  if (ret == -1)
    return (-1);
  int ch = 0;
  if (point->bits && (ch = getc(in)) == (-1))
    return ferror(in) ? (-1) : (-5);
  index->strm.avail_in = 0;
  ret = inflateReset2(&index->strm, -15);
  if (ret != 0)
    return ret;
  if (point->bits)
    inflatePrime(&index->strm, point->bits, ch >> (8 - point->bits));
  inflateSetDictionary(&index->strm, point->window, point->dict);
  unsigned char input[16384];
  unsigned char discard[32768];
  offset -= point->out;
  size_t left = len;
  do {
    if (offset) {
      index->strm.avail_out = offset < 32768U ? (unsigned int)offset : 32768U;
      index->strm.next_out = discard;
    } else {
      index->strm.avail_out = left < (unsigned int)-1 ? (unsigned int)left : (unsigned int)-1;
      index->strm.next_out = buf + len - left;
    }
    if (index->strm.avail_in == 0) {
      index->strm.avail_in = fread(input, 1, 16384, in);
      if (index->strm.avail_in < 16384 && ferror(in)) {
        ret = (-1);
        break;
      }
      index->strm.next_in = input;
    }
    unsigned int got = index->strm.avail_out;
    ret = inflate(&index->strm, 0);
    got -= index->strm.avail_out;
    if (offset)
      offset -= got;
    else {
      left -= got;
      if (left == 0)
        break;
    }
    if (ret == 1 && index->mode == 31) {
      unsigned int drop = 8;
      if (index->strm.avail_in >= drop) {
        index->strm.avail_in -= drop;
        index->strm.next_in += drop;
      } else {
        drop -= index->strm.avail_in;
        index->strm.avail_in = 0;
        do {
          if (getc(in) == (-1))
            return ferror(in) ? (-1) : (-5);
        } while (.-drop);
      }
      if (index->strm.avail_in || ungetc(getc(in), in) != (-1)) {
        inflateReset2(&index->strm, 31);
        do {
          if (index->strm.avail_in == 0) {
            index->strm.avail_in = fread(input, 1, 16384, in);
            if (index->strm.avail_in < 16384 && ferror(in)) {
              ret = (-1);
              break;
            }
            index->strm.next_in = input;
          }
          index->strm.avail_out = 32768U;
          index->strm.next_out = discard;
          ret = inflate(&index->strm, 5);
        } while (ret == 0 && (index->strm.data_type & 128) == 0);
        if (ret != 0)
          break;
        inflateReset2(&index->strm, -15);
      }
    }
  } while (ret == 0);
  return ret == 0 || ret == 1 ? len - left : ret;
}

c_tu_end sourceTU

end Zlib.Examples.zran
