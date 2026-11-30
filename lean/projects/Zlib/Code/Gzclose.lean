-- upstream-unit: zlib gzclose.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Gzclose

open C99

c_tu_begin sourceTU "gzclose.c"

c_typedef long __off64_t;

c_typedef __off64_t off64_t;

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

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern int gzclose_r(gzFile file);

c_proto extern int gzclose_w(gzFile file);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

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

#[unproved]
c_fn int gzclose(gzFile file) {
  gz_statep state;
  if (file == ((void *)0))
    return (-2);
  state = (gz_statep)file;
  return state->mode == 7247 ? gzclose_r(file) : gzclose_w(file);
}

abbrev «gzclose» := sourceTU_fn_gzclose

c_tu_end sourceTU

end Zlib.Code.Gzclose
