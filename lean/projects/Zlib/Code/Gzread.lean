-- upstream-unit: zlib gzread.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Gzread

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "gzread.c"


c_typedef unsigned long size_t;

c_typedef long __off64_t;

c_typedef long __ssize_t;

c_typedef __off64_t off64_t;

c_typedef __ssize_t ssize_t;

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef void * voidp;

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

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

c_proto extern int inflateReset(z_streamp strm);

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern int gzgetc(gzFile file);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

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
c_fn static int gz_load(gz_statep state, unsigned char * buf, unsigned int len, unsigned int * have) {
  int ret;
  unsigned int get;
  unsigned int max = ((unsigned int)-1 >> 2) + 1;
  state->again = 0;
  (*__errno_location()) = 0;
  *have = 0;
  do {
    get = len - *have;
    if (get > max)
      get = max;
    ret = (int)read(state->fd, buf + *have, get);
    if (ret <= 0)
      break;
    *have += (unsigned int)ret;
  } while (*have < len);
  if (ret < 0) {
    if ((((*__errno_location())) == 11 || ((*__errno_location())) == 11)) {
      state->again = 1;
      if (*have != 0)
        return 0;
    }
    gz_error(state, (-1), strerror((*__errno_location())));
    return -1;
  }
  if (ret == 0)
    state->eof = 1;
  return 0;
}

abbrev «gz_load» := sourceTU_fn_gz_load

#[unproved]
c_fn static int gz_avail(gz_statep state) {
  unsigned int got;
  z_streamp strm = &(state->strm);
  if (state->err != 0 && state->err != (-5))
    return -1;
  if (state->eof == 0) {
    if (strm->avail_in) {
      unsigned char * p = state->in;
      const unsigned char * q = strm->next_in;
      if (q != p) {
        unsigned int n = strm->avail_in;
        do {
          *p++ = *q++;
        } while (.-n);
      }
    }
    if (gz_load(state, state->in + strm->avail_in, state->size - strm->avail_in, &got) == -1)
      return -1;
    strm->avail_in += got;
    strm->next_in = state->in;
  }
  return 0;
}

abbrev «gz_avail» := sourceTU_fn_gz_avail

#[unproved]
c_fn static unsigned int gz_room(gz_statep state, unsigned int max) {
  if (state->x.pos > 0 && ((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) - state->x.pos < max)
    return (unsigned int)(((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) - state->x.pos);
  return max;
}

abbrev «gz_room» := sourceTU_fn_gz_room

#[unproved]
c_fn static int gz_look(gz_statep state) {
  z_streamp strm = &(state->strm);
  if (state->size == 0) {
    state->in = (unsigned char *)malloc(state->want);
    state->out = (unsigned char *)malloc(state->want << 1);
    if (state->in == ((void *)0) || state->out == ((void *)0)) {
      free(state->out);
      free(state->in);
      gz_error(state, (-4), "out of memory");
      return -1;
    }
    state->size = state->want;
    state->strm.zalloc = 0;
    state->strm.zfree = 0;
    state->strm.opaque = 0;
    state->strm.avail_in = 0;
    state->strm.next_in = 0;
    if (inflateInit2_((&(state->strm)), (15 + 16), "1.4.0.1-motley", (int)(sizeof(z_stream))) != 0) {
      free(state->out);
      free(state->in);
      state->size = 0;
      gz_error(state, (-4), "out of memory");
      return -1;
    }
  }
  if (state->direct == -1 || state->junk == 0) {
    if (state->junk == 0 && strm->avail_in == 0) {
      if (gz_avail(state) == -1)
        return -1;
      if (strm->avail_in == 0)
        return 0;
    }
    inflateReset(strm);
    state->how = 2;
    state->junk = state->junk != -1;
    state->direct = 0;
    return 0;
  }
  if (gz_avail(state) == -1)
    return -1;
  if (strm->avail_in == 0 || (state->again && strm->avail_in < 4))
    return 0;
  if (strm->avail_in > 3 && strm->next_in[0] == 31 && strm->next_in[1] == 139 && strm->next_in[2] == 8 && strm->next_in[3] < 32) {
    inflateReset(strm);
    state->how = 2;
    state->junk = 0;
    state->direct = 0;
    return 0;
  }
  state->x.next = state->out;
  memcpy(state->x.next, strm->next_in, strm->avail_in);
  state->x.have = gz_room(state, strm->avail_in);
  if (state->x.have < strm->avail_in)
    gz_error(state, (-3), "position overflow");
  strm->avail_in = 0;
  state->how = 1;
  return 0;
}

abbrev «gz_look» := sourceTU_fn_gz_look

#[unproved]
c_fn static int gz_decomp(gz_statep state) {
  int ret = 0;
  unsigned int had;
  z_streamp strm = &(state->strm);
  had = strm->avail_out;
  do {
    if (strm->avail_in == 0 && gz_avail(state) == -1) {
      ret = state->err;
      break;
    }
    if (strm->avail_in == 0) {
      if (!state->again)
        gz_error(state, (-5), "unexpected end of file");
      break;
    }
    ret = inflate(strm, 0);
    if (strm->avail_out < had)
      state->junk = 0;
    if (ret == (-2) || ret == 2) {
      gz_error(state, (-2), "internal error: inflate stream corrupt");
      break;
    }
    if (ret == (-4)) {
      gz_error(state, (-4), "out of memory");
      break;
    }
    if (ret == (-3)) {
      if (state->junk == 1) {
        strm->avail_in = 0;
        state->eof = 1;
        state->how = 0;
        ret = 0;
        break;
      }
      gz_error(state, (-3), strm->msg == ((void *)0) ? "compressed data error" : strm->msg);
      break;
    }
  } while (strm->avail_out && ret != 1);
  state->x.have = had - strm->avail_out;
  state->x.next = strm->next_out - state->x.have;
  if (ret == 1) {
    state->junk = 0;
    state->how = 0;
    return 0;
  }
  return ret != 0 ? -1 : 0;
}

abbrev «gz_decomp» := sourceTU_fn_gz_decomp

#[unproved]
c_fn static int gz_fetch(gz_statep state) {
  unsigned int room;
  z_streamp strm = &(state->strm);
  if (state->err != 0 && state->err != (-5) && !state->again)
    return -1;
  do {
    switch (state->how) {
    case 0:
      if (gz_look(state) == -1)
        return -1;
    if (state->how == 0)
      return 0;
    break;
    case 1:
      room = gz_room(state, state->size << 1);
    state->x.next = state->out;
    if (gz_load(state, state->out, room ? room : 1, &(state->x.have)) == -1)
      return -1;
    return 0;
    case 2:
      room = gz_room(state, state->size << 1);
    strm->avail_out = room ? room : 1;
    strm->next_out = state->out;
    if (gz_decomp(state) == -1)
      return -1;
    break;
    default:
      gz_error(state, (-2), "state corrupt");
    return -1;
    }
  } while (state->x.have == 0 && (!state->eof || strm->avail_in));
  return 0;
}

abbrev «gz_fetch» := sourceTU_fn_gz_fetch

#[unproved]
c_fn static void gz_skip_have(gz_statep state) {
  unsigned int n;
  n = ((sizeof(int)) == (sizeof(off64_t)) && (state->x.have) > gz_intmax()) || (off64_t)state->x.have > state->skip ? (unsigned int)state->skip : state->x.have;
  state->x.have -= n;
  state->x.next += n;
  state->x.pos += n;
  state->skip -= n;
}

abbrev «gz_skip_have» := sourceTU_fn_gz_skip_have

#[unproved]
c_fn static int gz_skip(gz_statep state) {
  do {
    if (state->x.have)
      gz_skip_have(state);
    else
      if (state->eof && state->strm.avail_in == 0) {
        if (state->how == 2 && state->err == 0)
          gz_error(state, (-5), "unexpected end of file");
        state->skip = 0;
        state->past = 1;
        break;
      } else {
        if (gz_fetch(state) == -1 && state->x.have == 0)
          return -1;
      }
  } while (state->skip);
  return 0;
}

abbrev «gz_skip» := sourceTU_fn_gz_skip

#[unproved]
c_fn static z_size_t gz_read(gz_statep state, voidp buf, z_size_t len) {
  z_size_t got;
  unsigned int n;
  int err;
  if (len == 0)
    return 0;
  if (state->skip && gz_skip(state) == -1)
    return 0;
  got = 0;
  err = 0;
  do {
    n = (unsigned int)-1;
    if (n > len)
      n = (unsigned int)len;
    n = gz_room(state, n);
    if (n == 0 && state->x.have) {
      state->x.have = 0;
      gz_error(state, (-3), "position overflow");
      break;
    }
    if (state->x.have) {
      if (state->x.have < n)
        n = state->x.have;
      memcpy(buf, state->x.next, n);
      state->x.next += n;
      state->x.have -= n;
      if (state->err != 0)
        err = -1;
    } else
      if (state->eof && state->strm.avail_in == 0) {
        if (state->how == 2 && state->err == 0)
          gz_error(state, (-5), "unexpected end of file");
        break;
      } else
        if (state->how == 0 || n < (state->size << 1)) {
          if (gz_fetch(state) == -1 && state->x.have == 0)
            err = -1;
          continue;
        } else
          if (state->how == 1)
            err = gz_load(state, (unsigned char *)buf, n, &n);
          else {
            state->strm.avail_out = n;
            state->strm.next_out = (unsigned char *)buf;
            err = gz_decomp(state);
            n = state->x.have;
            state->x.have = 0;
          }
    len -= n;
    buf = (char *)buf + n;
    got += n;
    state->x.pos += n;
  } while (len && !err);
  if (len && state->eof)
    state->past = 1;
  return got;
}

abbrev «gz_read» := sourceTU_fn_gz_read

#[unproved]
c_fn int gzread(gzFile file, voidp buf, unsigned int len) {
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247)
    return -1;
  if (state->err != 0 && state->err != (-5) && !state->again && state->x.have == 0)
    return -1;
  if (state->again)
    gz_error(state, 0, ((void *)0));
  if ((int)len < 0) {
    if (state->err == 0 || state->err == (-5))
      gz_error(state, (-2), "request does not fit in an int");
    return -1;
  }
  len = (unsigned int)gz_read(state, buf, len);
  if (len == 0) {
    if (state->err != 0 && state->err != (-5))
      return -1;
    if (state->again) {
      gz_error(state, (-1), strerror((*__errno_location())));
      return -1;
    }
  }
  return (int)len;
}

abbrev «gzread» := sourceTU_fn_gzread

#[unproved]
c_fn z_size_t gzfread(voidp buf, z_size_t size, z_size_t nitems, gzFile file) {
  z_size_t len;
  gz_statep state;
  if (file == ((void *)0))
    return 0;
  state = (gz_statep)file;
  if (state->mode != 7247)
    return 0;
  if (state->err != 0 && state->err != (-5) && !state->again && state->x.have == 0)
    return 0;
  if (state->again)
    gz_error(state, 0, ((void *)0));
  len = nitems * size;
  if (size && len / size != nitems) {
    if (state->err == 0 || state->err == (-5))
      gz_error(state, (-2), "request does not fit in a size_t");
    return 0;
  }
  return len ? gz_read(state, buf, len) / size : 0;
}

abbrev «gzfread» := sourceTU_fn_gzfread

#[unproved]
c_fn int gzgetc(gzFile file) {
  unsigned char buf[1];
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247)
    return -1;
  if (state->err != 0 && state->err != (-5) && !state->again && state->x.have == 0)
    return -1;
  if (state->again)
    gz_error(state, 0, ((void *)0));
  if (state->x.have) {
    state->x.have.-;
    state->x.pos++;
    return *(state->x.next)++;
  }
  return gz_read(state, buf, 1) < 1 ? -1 : buf[0];
}

abbrev «gzgetc» := sourceTU_fn_gzgetc

#[unproved]
c_fn int gzgetc_(gzFile file) {
  return gzgetc(file);
}

abbrev «gzgetc_» := sourceTU_fn_gzgetc_

#[unproved]
c_fn int gzungetc(int c, gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247)
    return -1;
  if (state->how == 0 && state->x.have == 0)
    (void)gz_look(state);
  if (state->err != 0 && state->err != (-5) && !state->again && state->size == 0)
    return -1;
  if (state->again)
    gz_error(state, 0, ((void *)0));
  if (state->skip && gz_skip(state) == -1)
    return -1;
  if (c < 0)
    return -1;
  if (state->x.have == 0) {
    state->x.have = 1;
    state->x.next = state->out + (state->size << 1) - 1;
    state->x.next[0] = (unsigned char)c;
    state->x.pos.-;
    state->past = 0;
    return c;
  }
  if (state->x.have == (state->size << 1)) {
    if (state->err == 0 || state->err == (-5))
      gz_error(state, (-3), "out of room to push characters");
    return -1;
  }
  if (state->x.next == state->out) {
    unsigned char * src = state->out + state->x.have;
    unsigned char * dest = state->out + (state->size << 1);
    while (src > state->out)
      *.-dest = *.-src;
    state->x.next = dest;
  }
  state->x.have++;
  state->x.next.-;
  state->x.next[0] = (unsigned char)c;
  state->x.pos.-;
  state->past = 0;
  return c;
}

abbrev «gzungetc» := sourceTU_fn_gzungetc

#[unproved]
c_fn char * gzgets(gzFile file, char * buf, int len) {
  unsigned int left;
  unsigned int n;
  char * str;
  unsigned char * eol;
  gz_statep state;
  if (file == ((void *)0) || buf == ((void *)0) || len < 1)
    return ((void *)0);
  state = (gz_statep)file;
  if (state->mode != 7247)
    return ((void *)0);
  if (state->err != 0 && state->err != (-5) && !state->again && state->x.have == 0)
    return ((void *)0);
  if (state->again)
    gz_error(state, 0, ((void *)0));
  if (state->skip && gz_skip(state) == -1)
    return ((void *)0);
  str = buf;
  left = (unsigned int)len - 1;
  if (left)
    do {
      if (state->x.have == 0 && gz_fetch(state) == -1 && state->x.have == 0)
        break;
      if (state->x.have == 0) {
        state->past = 1;
        break;
      }
      n = state->x.have > left ? left : state->x.have;
      n = gz_room(state, n);
      if (n == 0) {
        state->x.have = 0;
        gz_error(state, (-3), "position overflow");
        break;
      }
      eol = (unsigned char *)memchr(state->x.next, '\x0a', n);
      if (eol != ((void *)0))
        n = (unsigned int)(eol - state->x.next) + 1;
      memcpy(buf, state->x.next, n);
      state->x.have -= n;
      state->x.next += n;
      state->x.pos += n;
      left -= n;
      buf += n;
    } while (left && eol == ((void *)0));
  if (buf == str && len > 1)
    return ((void *)0);
  buf[0] = 0;
  return str;
}

abbrev «gzgets» := sourceTU_fn_gzgets

#[unproved]
c_fn int gzdirect(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return 0;
  state = (gz_statep)file;
  if (state->mode == 7247 && state->how == 0 && state->x.have == 0) {
    (void)gz_look(state);
    gz_skip_have(state);
  }
  return state->direct == 1;
}

abbrev «gzdirect» := sourceTU_fn_gzdirect

#[unproved]
c_fn int gzclose_r(gzFile file) {
  int ret;
  int err;
  gz_statep state;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  if (state->mode != 7247)
    return (-2);
  if (state->size) {
    inflateEnd(&(state->strm));
    free(state->out);
    free(state->in);
  }
  err = state->err == (-5) ? (-5) : 0;
  gz_error(state, 0, ((void *)0));
  free(state->path);
  ret = close(state->fd);
  free(state);
  return ret ? (-1) : err;
}

abbrev «gzclose_r» := sourceTU_fn_gzclose_r

c_tu_end sourceTU

end Zlib.Code.Gzread
