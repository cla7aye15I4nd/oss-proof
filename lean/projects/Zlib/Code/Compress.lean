-- upstream-unit: zlib compress.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Compress

open C99

c_tu_begin sourceTU "compress.c"


c_typedef unsigned long size_t;

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef uLong uLongf;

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

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern int compress2(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen, int level);

c_proto extern int compress2_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t sourceLen, int level);

c_proto extern z_size_t compressBound_z(z_size_t sourceLen);

c_proto extern int deflateInit_(z_streamp strm, int level, const char * version, int stream_size);

#[unproved]
c_fn int compress2_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t sourceLen, int level) {
  z_stream stream;
  int err;
  const uInt max = (uInt)-1;
  z_size_t left;
  if ((sourceLen > 0 && source == 0) || destLen == 0 || (*destLen > 0 && dest == 0))
    return (-2);
  left = *destLen;
  *destLen = 0;
  stream.zalloc = (alloc_func)0;
  stream.zfree = (free_func)0;
  stream.opaque = (voidpf)0;
  err = deflateInit_((&stream), (level), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (err != 0)
    return err;
  stream.next_out = dest;
  stream.avail_out = 0;
  stream.next_in = (Bytef *)source;
  stream.avail_in = 0;
  do {
    if (stream.avail_out == 0) {
      stream.avail_out = left > (z_size_t)max ? max : (uInt)left;
      left -= stream.avail_out;
    }
    if (stream.avail_in == 0) {
      stream.avail_in = sourceLen > (z_size_t)max ? max : (uInt)sourceLen;
      sourceLen -= stream.avail_in;
    }
    err = deflate(&stream, sourceLen ? 0 : 4);
  } while (err == 0);
  *destLen = (z_size_t)(stream.next_out - dest);
  deflateEnd(&stream);
  return err == 1 ? 0 : err;
}

abbrev «compress2_z» := sourceTU_fn_compress2_z

#[unproved]
c_fn int compress2(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen, int level) {
  int ret;
  z_size_t got = *destLen;
  ret = compress2_z(dest, &got, source, sourceLen, level);
  *destLen = (uLong)got;
  return ret;
}

abbrev «compress2» := sourceTU_fn_compress2

#[unproved]
c_fn int compress_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t sourceLen) {
  return compress2_z(dest, destLen, source, sourceLen, (-1));
}

abbrev «compress_z» := sourceTU_fn_compress_z

#[unproved]
c_fn int compress(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen) {
  return compress2(dest, destLen, source, sourceLen, (-1));
}

abbrev «compress» := sourceTU_fn_compress

#[unproved]
c_fn z_size_t compressBound_z(z_size_t sourceLen) {
  z_size_t bound = sourceLen + (sourceLen >> 12) + (sourceLen >> 14) + (sourceLen >> 25) + 13;
  return bound < sourceLen ? (z_size_t)-1 : bound;
}

abbrev «compressBound_z» := sourceTU_fn_compressBound_z

#[unproved]
c_fn uLong compressBound(uLong sourceLen) {
  z_size_t bound = compressBound_z(sourceLen);
  return (uLong)bound != bound ? (uLong)-1 : (uLong)bound;
}

abbrev «compressBound» := sourceTU_fn_compressBound

c_tu_end sourceTU

end Zlib.Code.Compress
