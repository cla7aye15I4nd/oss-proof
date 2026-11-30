-- upstream-unit: zlib gzwrite.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Gzwrite

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "gzwrite.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef long __off64_t;

c_typedef long __ssize_t;

c_typedef __off64_t off64_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef const void * voidpc;

c_typedef void * voidpf;

c_proto extern int close(int __fd);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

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

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern int deflateReset(z_streamp strm);

c_proto extern int deflateParams(z_streamp strm, int level, int strategy);

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern int deflateInit2_(z_streamp strm, int level, int method, int windowBits, int memLevel, int strategy, const char * version, int stream_size);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

c_proto extern int gzvprintf(gzFile file, const char * format, va_list va);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef struct {
  struct gzFile_s x;
  int mode;
  int fd;
  char * path;
  unsigned int size;
  unsigned int want;
  unsigned char * in;
  unsigned char * out;
  int direct;
  int junk;
  int how;
  int again;
  off64_t start;
  int eof;
  int past;
  int level;
  int strategy;
  int reset;
  off64_t skip;
  int err;
  char * msg;
  z_stream strm;
} gz_state;

c_typedef gz_state * gz_statep;

c_proto void C2L_HIDDEN gz_error(gz_statep arg0, int arg1, const char * arg2);

c_proto unsigned int C2L_HIDDEN gz_intmax(void);

#[unproved]
c_fn static int gz_init(gz_statep state) {
  int ret;
  z_streamp strm = &(state->strm);
  state->in = (unsigned char *)malloc(state->want << 1);
  if (state->in == ((void *)0)) {
    gz_error(state, (-4), "out of memory");
    return -1;
  }
  if (!state->direct) {
    state->out = (unsigned char *)malloc(state->want);
    if (state->out == ((void *)0)) {
      free(state->in);
      gz_error(state, (-4), "out of memory");
      return -1;
    }
    strm->zalloc = 0;
    strm->zfree = 0;
    strm->opaque = 0;
    ret = deflateInit2_((strm), (state->level), (8), (15 + 16), (8), (state->strategy), "1.4.0.1-motley", (int)(sizeof(z_stream)));
    if (ret != 0) {
      free(state->out);
      free(state->in);
      gz_error(state, (-4), "out of memory");
      return -1;
    }
  }
  strm->next_in = ((void *)0);
  state->size = state->want;
  if (!state->direct) {
    strm->avail_out = state->size;
    strm->next_out = state->out;
    state->x.next = strm->next_out;
  }
  return 0;
}

abbrev «gz_init» := sourceTU_fn_gz_init

#[unproved]
c_fn static int gz_comp(gz_statep state, int flush) {
  int ret;
  int writ;
  unsigned int have;
  unsigned int put;
  unsigned int max = ((unsigned int)-1 >> 2) + 1;
  z_streamp strm = &(state->strm);
  if (state->size == 0 && gz_init(state) == -1)
    return -1;
  if (state->direct) {
    while (strm->avail_in) {
      (*__errno_location()) = 0;
      state->again = 0;
      put = strm->avail_in > max ? max : strm->avail_in;
      writ = (int)write(state->fd, strm->next_in, put);
      if (writ < 0) {
        if ((((*__errno_location())) == 11 || ((*__errno_location())) == 11))
          state->again = 1;
        gz_error(state, (-1), strerror((*__errno_location())));
        return -1;
      }
      strm->avail_in -= (unsigned int)writ;
      strm->next_in += writ;
    }
    return 0;
  }
  if (state->reset) {
    if (strm->avail_in == 0 && flush == 0)
      return 0;
    deflateReset(strm);
    state->reset = 0;
  }
  ret = 0;
  do {
    if (strm->avail_out == 0 || (flush != 0 && (flush != 4 || ret == 1))) {
      while (strm->next_out > state->x.next) {
        (*__errno_location()) = 0;
        state->again = 0;
        put = strm->next_out - state->x.next > (int)max ? max : (unsigned int)(strm->next_out - state->x.next);
        writ = (int)write(state->fd, state->x.next, put);
        if (writ < 0) {
          if ((((*__errno_location())) == 11 || ((*__errno_location())) == 11))
            state->again = 1;
          gz_error(state, (-1), strerror((*__errno_location())));
          return -1;
        }
        state->x.next += writ;
      }
      if (strm->avail_out == 0) {
        strm->avail_out = state->size;
        strm->next_out = state->out;
        state->x.next = state->out;
      }
    }
    have = strm->avail_out;
    ret = deflate(strm, flush);
    if (ret == (-2)) {
      gz_error(state, (-2), "internal error: deflate stream corrupt");
      return -1;
    }
    have -= strm->avail_out;
  } while (have);
  if (flush == 4)
    state->reset = 1;
  return 0;
}

abbrev «gz_comp» := sourceTU_fn_gz_comp

#[unproved]
c_fn static int gz_zero(gz_statep state) {
  int first;
  int ret;
  unsigned int n;
  z_streamp strm = &(state->strm);
  if (state->size == 0 && gz_init(state) == -1)
    return -1;
  if (strm->avail_in && gz_comp(state, 0) == -1)
    return -1;
  first = 1;
  do {
    n = ((sizeof(int)) == (sizeof(off64_t)) && (state->size) > gz_intmax()) || (off64_t)state->size > state->skip ? (unsigned int)state->skip : state->size;
    if (first) {
      memset(state->in, 0, n);
      first = 0;
    }
    strm->avail_in = n;
    strm->next_in = state->in;
    ret = gz_comp(state, 0);
    n -= strm->avail_in;
    state->x.pos += n;
    state->skip -= n;
    if (ret == -1) {
      strm->avail_in = 0;
      strm->next_in = state->in;
      return -1;
    }
  } while (state->skip);
  return 0;
}

abbrev «gz_zero» := sourceTU_fn_gz_zero

#[unproved]
c_fn static z_size_t gz_write(gz_statep state, voidpc buf, z_size_t len) {
  z_size_t put = len;
  off64_t room;
  int ret;
  if (len == 0)
    return 0;
  if (state->size == 0 && gz_init(state) == -1)
    return 0;
  if (state->skip && gz_zero(state) == -1)
    return 0;
  room = ((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) - state->x.pos;
  if ((off64_t)(z_size_t)room == room && (z_size_t)room < len) {
    gz_error(state, (-3), "position overflow");
    return 0;
  }
  if (len < state->size) {
    for (; ; ) {
      unsigned int have;
      unsigned int copy;
      if (state->strm.avail_in == 0)
        state->strm.next_in = state->in;
      have = (unsigned int)((state->strm.next_in + state->strm.avail_in) - state->in);
      copy = state->size - have;
      if (copy > len)
        copy = (unsigned int)len;
      memcpy(state->in + have, buf, copy);
      state->strm.avail_in += copy;
      state->x.pos += copy;
      buf = (const char *)buf + copy;
      len -= copy;
      if (len == 0)
        break;
      if (gz_comp(state, 0) == -1)
        return state->again ? put - len : 0;
    }
  } else {
    if (state->strm.avail_in && gz_comp(state, 0) == -1)
      return 0;
    state->strm.next_in = (Bytef *)buf;
    do {
      unsigned int n = (unsigned int)-1;
      if (n > len)
        n = (unsigned int)len;
      state->strm.avail_in = n;
      ret = gz_comp(state, 0);
      n -= state->strm.avail_in;
      state->x.pos += n;
      len -= n;
      if (ret == -1) {
        state->strm.avail_in = 0;
        state->strm.next_in = state->in;
        return state->again ? put - len : 0;
      }
    } while (len);
    state->strm.next_in = state->in;
  }
  return put;
}

abbrev «gz_write» := sourceTU_fn_gz_write

#[unproved]
c_fn int gzwrite(gzFile file, voidpc buf, unsigned int len) {
  gz_statep state;
  if (file == ((void *)0))
    return 0;
  state = (gz_statep)file;
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return 0;
  gz_error(state, 0, ((void *)0));
  if ((int)len < 0) {
    gz_error(state, (-3), "requested length does not fit in int");
    return 0;
  }
  return (int)gz_write(state, buf, len);
}

abbrev «gzwrite» := sourceTU_fn_gzwrite

#[unproved]
c_fn z_size_t gzfwrite(voidpc buf, z_size_t size, z_size_t nitems, gzFile file) {
  z_size_t len;
  gz_statep state;
  if (file == ((void *)0))
    return 0;
  state = (gz_statep)file;
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return 0;
  gz_error(state, 0, ((void *)0));
  len = nitems * size;
  if (size && len / size != nitems) {
    gz_error(state, (-2), "request does not fit in a size_t");
    return 0;
  }
  return len ? gz_write(state, buf, len) / size : 0;
}

abbrev «gzfwrite» := sourceTU_fn_gzfwrite

#[unproved]
c_fn int gzputc(gzFile file, int c) {
  unsigned int have;
  unsigned char buf[1];
  gz_statep state;
  z_streamp strm;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  strm = &(state->strm);
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return -1;
  gz_error(state, 0, ((void *)0));
  if (state->skip && gz_zero(state) == -1)
    return -1;
  if (state->size) {
    if (strm->avail_in == 0)
      strm->next_in = state->in;
    have = (unsigned int)((strm->next_in + strm->avail_in) - state->in);
    if (have < state->size && state->x.pos < ((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1)) {
      state->in[have] = (unsigned char)c;
      strm->avail_in++;
      state->x.pos++;
      return c & 255;
    }
  }
  buf[0] = (unsigned char)c;
  if (gz_write(state, buf, 1) != 1)
    return -1;
  return c & 255;
}

abbrev «gzputc» := sourceTU_fn_gzputc

#[unproved]
c_fn int gzputs(gzFile file, const char * s) {
  z_size_t len;
  z_size_t put;
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return -1;
  gz_error(state, 0, ((void *)0));
  len = strlen(s);
  if ((int)len < 0 || (unsigned int)len != len) {
    gz_error(state, (-2), "string length does not fit in int");
    return -1;
  }
  put = gz_write(state, s, len);
  return len && put == 0 ? -1 : (int)put;
}

abbrev «gzputs» := sourceTU_fn_gzputs

#[unproved]
c_fn static int gz_vacate(gz_statep state) {
  z_streamp strm;
  strm = &(state->strm);
  if (strm->next_in == ((void *)0) || strm->next_in + strm->avail_in <= state->in + state->size)
    return 0;
  (void)gz_comp(state, 0);
  if (strm->avail_in == 0) {
    strm->next_in = state->in;
    return 0;
  }
  memmove(state->in, strm->next_in, strm->avail_in);
  strm->next_in = state->in;
  return strm->avail_in > state->size;
}

abbrev «gz_vacate» := sourceTU_fn_gz_vacate

#[unproved]
c_fn int gzvprintf(gzFile file, const char * format, va_list va) {
  int len;
  int ret;
  char * next;
  gz_statep state;
  z_streamp strm;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  strm = &(state->strm);
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return (-2);
  gz_error(state, 0, ((void *)0));
  if (state->size == 0 && gz_init(state) == -1)
    return state->err;
  if (state->skip && gz_zero(state) == -1)
    return state->err;
  ret = gz_vacate(state);
  if (state->err) {
    if (ret && state->again) {
      gz_error(state, (-5), "stalled write on gzprintf");
      return state->err;
    }
    if (!state->again)
      return state->err;
  }
  if (strm->avail_in == 0)
    strm->next_in = state->in;
  next = (char *)(state->in + (strm->next_in - state->in) + strm->avail_in);
  next[state->size - 1] = 0;
  len = vsnprintf(next, state->size, format, va);
  if (len == 0 || (unsigned int)len >= state->size || next[state->size - 1] != 0)
    return 0;
  if (((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) - state->x.pos < len) {
    gz_error(state, (-3), "position overflow");
    return state->err;
  }
  strm->avail_in += (unsigned int)len;
  state->x.pos += len;
  ret = gz_vacate(state);
  if (ret) {
    strm->avail_in -= (unsigned int)len;
    state->x.pos -= len;
    if (state->again)
      gz_error(state, (-5), "stalled write on gzprintf");
    return state->err;
  }
  if (state->err && !state->again)
    return state->err;
  return len;
}

abbrev «gzvprintf» := sourceTU_fn_gzvprintf

#[unproved]
c_fn int gzprintf(gzFile file, const char * format, ...) {
  va_list va;
  int ret;
  __builtin_va_start(va, format);
  ret = gzvprintf(file, format, va);
  __builtin_va_end(va);
  return ret;
}

abbrev «gzprintf» := sourceTU_fn_gzprintf

#[unproved]
c_fn int gzflush(gzFile file, int flush) {
  gz_statep state;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  if (state->mode != 31153 || (state->err != 0 && !state->again))
    return (-2);
  gz_error(state, 0, ((void *)0));
  if (flush < 0 || flush > 4)
    return (-2);
  if (state->skip && gz_zero(state) == -1)
    return state->err;
  (void)gz_comp(state, flush);
  return state->err;
}

abbrev «gzflush» := sourceTU_fn_gzflush

#[unproved]
c_fn int gzsetparams(gzFile file, int level, int strategy) {
  gz_statep state;
  z_streamp strm;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  strm = &(state->strm);
  if (state->mode != 31153 || (state->err != 0 && !state->again) || state->direct)
    return (-2);
  gz_error(state, 0, ((void *)0));
  if (level == state->level && strategy == state->strategy)
    return 0;
  if (state->skip && gz_zero(state) == -1)
    return state->err;
  if (state->size) {
    if (strm->avail_in && gz_comp(state, 5) == -1)
      return state->err;
    deflateParams(strm, level, strategy);
  }
  state->level = level;
  state->strategy = strategy;
  return 0;
}

abbrev «gzsetparams» := sourceTU_fn_gzsetparams

#[unproved]
c_fn int gzclose_w(gzFile file) {
  int ret = 0;
  gz_statep state;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  if (state->mode != 31153)
    return (-2);
  if (state->skip && gz_zero(state) == -1)
    ret = state->err;
  if (gz_comp(state, 4) == -1)
    ret = state->err;
  if (state->size) {
    if (!state->direct) {
      (void)deflateEnd(&(state->strm));
      free(state->out);
    }
    free(state->in);
  }
  gz_error(state, 0, ((void *)0));
  free(state->path);
  if (close(state->fd) == -1)
    ret = (-1);
  free(state);
  return ret;
}

abbrev «gzclose_w» := sourceTU_fn_gzclose_w

c_tu_end sourceTU

end Zlib.Code.Gzwrite
