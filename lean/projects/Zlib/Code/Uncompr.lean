-- upstream-unit: zlib uncompr.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Uncompr

open C99

c_tu_begin sourceTU "uncompr.c"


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

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int uncompress2(Bytef * dest, uLongf * destLen, const Bytef * source, uLong * sourceLen);

c_proto extern int uncompress2_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t * sourceLen);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

#[unproved]
c_fn int uncompress2_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t * sourceLen) {
  z_stream stream;
  int err;
  const uInt max = (uInt)-1;
  z_size_t len;
  z_size_t left;
  if (sourceLen == 0 || (*sourceLen > 0 && source == 0) || destLen == 0 || (*destLen > 0 && dest == 0))
    return (-2);
  len = *sourceLen;
  left = *destLen;
  if (left == 0 && dest == 0)
    dest = (Bytef *)&stream.reserved;
  stream.next_in = (Bytef *)source;
  stream.avail_in = 0;
  stream.zalloc = (alloc_func)0;
  stream.zfree = (free_func)0;
  stream.opaque = (voidpf)0;
  err = inflateInit_((&stream), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (err != 0)
    return err;
  stream.next_out = dest;
  stream.avail_out = 0;
  do {
    if (stream.avail_out == 0) {
      stream.avail_out = left > (z_size_t)max ? max : (uInt)left;
      left -= stream.avail_out;
    }
    if (stream.avail_in == 0) {
      stream.avail_in = len > (z_size_t)max ? max : (uInt)len;
      len -= stream.avail_in;
    }
    err = inflate(&stream, 0);
  } while (err == 0);
  len += stream.avail_in;
  left += stream.avail_out;
  *sourceLen -= len;
  *destLen -= left;
  inflateEnd(&stream);
  return err == 1 ? 0 : err == 2 ? (-3) : err == (-5) && len == 0 ? (-3) : err;
}

abbrev «uncompress2_z» := sourceTU_fn_uncompress2_z

#[unproved]
c_fn int uncompress2(Bytef * dest, uLongf * destLen, const Bytef * source, uLong * sourceLen) {
  int ret;
  z_size_t got = *destLen;
  z_size_t used = *sourceLen;
  ret = uncompress2_z(dest, &got, source, &used);
  *sourceLen = (uLong)used;
  *destLen = (uLong)got;
  return ret;
}

abbrev «uncompress2» := sourceTU_fn_uncompress2

#[unproved]
c_fn int uncompress_z(Bytef * dest, z_size_t * destLen, const Bytef * source, z_size_t sourceLen) {
  z_size_t used = sourceLen;
  return uncompress2_z(dest, destLen, source, &used);
}

abbrev «uncompress_z» := sourceTU_fn_uncompress_z

#[unproved]
c_fn int uncompress(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen) {
  uLong used = sourceLen;
  return uncompress2(dest, destLen, source, &used);
}

abbrev «uncompress» := sourceTU_fn_uncompress

c_tu_end sourceTU

end Zlib.Code.Uncompr
