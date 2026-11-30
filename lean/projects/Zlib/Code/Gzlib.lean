-- upstream-unit: zlib gzlib.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Gzlib

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "gzlib.c"


c_typedef unsigned long size_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __off_t off_t;

c_typedef __off64_t off64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_pp "extern __off64_t lseek64(int, __off64_t, int) __attribute__((nothrow));"
c_proto extern __off64_t lseek64(int __fd, __off64_t __offset, int __whence);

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

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern int gzrewind(gzFile file);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

c_proto extern off64_t gzseek64(gzFile arg0, off64_t arg1, int arg2);

c_proto extern off64_t gztell64(gzFile arg0);

c_proto extern off64_t gzoffset64(gzFile arg0);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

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
c_fn static void gz_reset(gz_statep state) {
  state->x.have = 0;
  state->past = 0;
  if (state->mode == 7247) {
    state->eof = 0;
    state->how = 0;
    state->junk = -1;
  } else
    state->reset = 0;
  state->again = 0;
  state->skip = 0;
  gz_error(state, 0, ((void *)0));
  state->x.pos = 0;
  state->strm.avail_in = 0;
}

abbrev «gz_reset» := sourceTU_fn_gz_reset

#[unproved]
c_fn static gzFile gz_open(const void * path, int fd, const char * mode) {
  gz_statep state;
  z_size_t len;
  int oflag = 0;
  int exclusive = 0;
  if (path == ((void *)0) || mode == ((void *)0))
    return ((void *)0);
  state = (gz_statep)malloc((sizeof(gz_state)));
  if (state == ((void *)0))
    return ((void *)0);
  state->size = 0;
  state->want = 8192;
  state->err = 0;
  state->msg = ((void *)0);
  state->mode = 0;
  state->level = (-1);
  state->strategy = 0;
  state->direct = 0;
  while (*mode) {
    if (*mode >= '0' && *mode <= '9')
      state->level = *mode - '0';
    else
      switch (*mode) {
      case 'r':
        state->mode = 7247;
      break;
      case 'w':
        state->mode = 31153;
      break;
      case 'a':
        state->mode = 1;
      break;
      case '+':
        free(state);
      return ((void *)0);
      case 'b':
        break;
      case 'e':
        oflag |= 524288;
      break;
      case 'x':
        exclusive = 1;
      break;
      case 'f':
        state->strategy = 1;
      break;
      case 'h':
        state->strategy = 2;
      break;
      case 'R':
        state->strategy = 3;
      break;
      case 'F':
        state->strategy = 4;
      break;
      case 'G':
        state->direct = -1;
      break;
      case 'N':
        oflag |= 2048;
      break;
      case 'T':
        state->direct = 1;
      break;
      default:
        ;
      }
    mode++;
  }
  if (state->mode == 0) {
    free(state);
    return ((void *)0);
  }
  if (state->mode == 7247) {
    if (state->direct == 1) {
      free(state);
      return ((void *)0);
    }
    if (state->direct == 0)
      state->direct = 1;
  } else
    if (state->direct == -1) {
      free(state);
      return ((void *)0);
    }
  len = strlen((const char *)path);
  state->path = (char *)malloc(len + 1);
  if (state->path == ((void *)0)) {
    free(state);
    return ((void *)0);
  }
  {
    (void)snprintf(state->path, len + 1, "%s", (const char *)path);
  }
  oflag |= 0 | (state->mode == 7247 ? 0 : (1 | 64 | (exclusive ? 128 : 0) | (state->mode == 31153 ? 512 : 1024)));
  if (fd == -1)
    state->fd = open((const char *)path, oflag, 438);
  else {
    if (oflag & 2048)
      fcntl(fd, 4, fcntl(fd, 3) | 2048);
    if (oflag & 524288)
      fcntl(fd, 2, fcntl(fd, 1) | 1);
    state->fd = fd;
  }
  if (state->fd == -1) {
    free(state->path);
    free(state);
    return ((void *)0);
  }
  if (state->mode == 1) {
    lseek64(state->fd, 0, 2);
    state->mode = 31153;
  }
  if (state->mode == 7247) {
    state->start = lseek64(state->fd, 0, 1);
    if (state->start == -1)
      state->start = 0;
  }
  gz_reset(state);
  return (gzFile)state;
}

abbrev «gz_open» := sourceTU_fn_gz_open

#[unproved]
c_fn gzFile gzopen(const char * path, const char * mode) {
  return gz_open(path, -1, mode);
}

abbrev «gzopen» := sourceTU_fn_gzopen

#[unproved]
c_fn gzFile gzopen64(const char * path, const char * mode) {
  return gz_open(path, -1, mode);
}

abbrev «gzopen64» := sourceTU_fn_gzopen64

#[unproved]
c_fn gzFile gzdopen(int fd, const char * mode) {
  char * path;
  gzFile gz;
  if (fd < 0 || (path = (char *)malloc(7 + 3 * (sizeof(int)))) == ((void *)0))
    return ((void *)0);
  (void)snprintf(path, 7 + 3 * (sizeof(int)), "<fd:%d>", fd);
  gz = gz_open(path, fd, mode);
  free(path);
  return gz;
}

abbrev «gzdopen» := sourceTU_fn_gzdopen

#[unproved]
c_fn int gzbuffer(gzFile file, unsigned int size) {
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return -1;
  if (state->size != 0)
    return -1;
  if ((size << 1) < size)
    return -1;
  if (size < 8)
    size = 8;
  state->want = size;
  return 0;
}

abbrev «gzbuffer» := sourceTU_fn_gzbuffer

#[unproved]
c_fn int gzrewind(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247 || (state->err != 0 && state->err != (-5)))
    return -1;
  if (lseek64(state->fd, state->start, 0) == -1)
    return -1;
  gz_reset(state);
  return 0;
}

abbrev «gzrewind» := sourceTU_fn_gzrewind

#[unproved]
c_fn off64_t gzseek64(gzFile file, off64_t offset, int whence) {
  unsigned int n;
  off64_t ret;
  off64_t pos;
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return -1;
  if (state->err != 0 && state->err != (-5))
    return -1;
  if (whence != 0 && whence != 1)
    return -1;
  pos = whence == 0 ? 0 : state->x.pos + (state->past ? 0 : state->skip);
  if (pos > 0 && offset > ((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) - pos)
    return -1;
  if (offset < -pos)
    return -1;
  pos += offset;
  if (state->x.pos < 0 && pos > ((((off64_t)1 << ((sizeof(off64_t)) * 8 - 2)) - 1) * 2 + 1) + state->x.pos)
    return -1;
  if (state->mode == 7247 && state->how == 1) {
    ret = lseek64(state->fd, pos - state->x.pos - (off64_t)state->x.have, 1);
    if (ret == -1)
      return -1;
    state->x.have = 0;
    state->eof = 0;
    state->past = 0;
    state->skip = 0;
    gz_error(state, 0, ((void *)0));
    state->strm.avail_in = 0;
    state->x.pos = pos;
    return pos;
  }
  if (pos < state->x.pos) {
    if (state->mode != 7247)
      return -1;
    if (gzrewind(file) == -1)
      return -1;
  }
  offset = pos - state->x.pos;
  if (state->mode == 7247) {
    n = ((sizeof(int)) == (sizeof(off64_t)) && (state->x.have) > gz_intmax()) || (off64_t)state->x.have > offset ? (unsigned int)offset : state->x.have;
    state->x.have -= n;
    state->x.next += n;
    state->x.pos += n;
    offset -= n;
  }
  state->skip = offset;
  return pos;
}

abbrev «gzseek64» := sourceTU_fn_gzseek64

#[unproved]
c_fn off_t gzseek(gzFile file, off_t offset, int whence) {
  off64_t ret;
  ret = gzseek64(file, (off64_t)offset, whence);
  return ret == (off_t)ret ? (off_t)ret : -1;
}

abbrev «gzseek» := sourceTU_fn_gzseek

#[unproved]
c_fn off64_t gztell64(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return -1;
  return state->x.pos + (state->past ? 0 : state->skip);
}

abbrev «gztell64» := sourceTU_fn_gztell64

#[unproved]
c_fn off_t gztell(gzFile file) {
  off64_t ret;
  ret = gztell64(file);
  return ret == (off_t)ret ? (off_t)ret : -1;
}

abbrev «gztell» := sourceTU_fn_gztell

#[unproved]
c_fn off64_t gzoffset64(gzFile file) {
  off64_t offset;
  gz_statep state;
  if (file == ((void *)0))
    return -1;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return -1;
  offset = lseek64(state->fd, 0, 1);
  if (offset < 0)
    return -1;
  if (state->mode == 7247)
    offset -= state->strm.avail_in;
  return offset;
}

abbrev «gzoffset64» := sourceTU_fn_gzoffset64

#[unproved]
c_fn off_t gzoffset(gzFile file) {
  off64_t ret;
  ret = gzoffset64(file);
  return ret == (off_t)ret ? (off_t)ret : -1;
}

abbrev «gzoffset» := sourceTU_fn_gzoffset

#[unproved]
c_fn int gzeof(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return 0;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return 0;
  return state->mode == 7247 ? state->past : 0;
}

abbrev «gzeof» := sourceTU_fn_gzeof

#[unproved]
c_fn const char * gzerror(gzFile file, int * errnum) {
  gz_statep state;
  if (file == ((void *)0))
    return ((void *)0);
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return ((void *)0);
  if (errnum != ((void *)0))
    *errnum = state->err;
  return state->err == (-4) ? "out of memory" : (state->msg == ((void *)0) ? "" : state->msg);
}

abbrev «gzerror» := sourceTU_fn_gzerror

#[unproved]
c_fn void gzclearerr(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return;
  state = (gz_statep)file;
  if (state->mode != 7247 && state->mode != 31153)
    return;
  if (state->mode == 7247) {
    state->eof = 0;
    state->past = 0;
  }
  gz_error(state, 0, ((void *)0));
}

abbrev «gzclearerr» := sourceTU_fn_gzclearerr

#[unproved]
c_fn void C2L_HIDDEN gz_error(gz_statep state, int err, const char * msg) {
  if (state->msg != ((void *)0)) {
    if (state->err != (-4))
      free(state->msg);
    state->msg = ((void *)0);
  }
  state->err = err;
  if (msg == ((void *)0))
    return;
  if (err == (-4))
    return;
  if ((state->msg = (char *)malloc(strlen(state->path) + strlen(msg) + 3)) == ((void *)0)) {
    state->err = (-4);
    return;
  }
  (void)snprintf(state->msg, strlen(state->path) + strlen(msg) + 3, "%s%s%s", state->path, ": ", msg);
}

abbrev «gz_error» := sourceTU_fn_gz_error

#[unproved]
c_fn unsigned int C2L_HIDDEN gz_intmax(void) {
  return 2147483647;
}

abbrev «gz_intmax» := sourceTU_fn_gz_intmax

c_tu_end sourceTU

end Zlib.Code.Gzlib
