import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Md5

open C99

c_tu_begin sourceTU "libraries/liblutil/md5.c"


c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int ber_uint_t;

c_typedef unsigned long ber_len_t;

c_struct lutil_MD5Context {
  ber_uint_t buf[4];
  ber_uint_t bits[2];
  unsigned char in[64];
};

c_proto extern void lutil_MD5Init(struct lutil_MD5Context * context);

c_proto extern void lutil_MD5Update(struct lutil_MD5Context * context, const unsigned char * buf, ber_len_t len);

c_proto extern void lutil_MD5Final(unsigned char * digest, struct lutil_MD5Context * context);

c_proto extern void lutil_MD5Transform(ber_uint_t * buf, const unsigned char * in);

c_fn static ber_uint_t getu32(const unsigned char * addr) {
  return (((((unsigned long)addr[3] << 8) | addr[2]) << 8) | addr[1]) << 8 | addr[0];
}

c_fn static void putu32(ber_uint_t data, unsigned char * addr) {
  addr[0] = (unsigned char)data;
  addr[1] = (unsigned char)(data >> 8);
  addr[2] = (unsigned char)(data >> 16);
  addr[3] = (unsigned char)(data >> 24);
}

c_fn void lutil_MD5Init(struct lutil_MD5Context * ctx) {
  ctx->buf[0] = 1732584193;
  ctx->buf[1] = 4023233417U;
  ctx->buf[2] = 2562383102U;
  ctx->buf[3] = 271733878;
  ctx->bits[0] = 0;
  ctx->bits[1] = 0;
}

c_fn void lutil_MD5Update(struct lutil_MD5Context * ctx, const unsigned char * buf, ber_len_t len) {
  ber_uint_t t;
  t = ctx->bits[0];
  if ((ctx->bits[0] = (t + ((ber_uint_t)len << 3)) & 4294967295U) < t)
    ctx->bits[1]++;
  ctx->bits[1] += len >> 29;
  t = (t >> 3) & 63;
  if (t) {
    unsigned char * p = ctx->in + t;
    t = 64 - t;
    if (len < t) {
      (memmove(((p)), ((buf)), ((len))));
      return;
    }
    (memmove(((p)), ((buf)), ((t))));
    lutil_MD5Transform(ctx->buf, ctx->in);
    buf += t;
    len -= t;
  }
  while (len >= 64) {
    (memmove(((ctx->in)), ((buf)), ((64))));
    lutil_MD5Transform(ctx->buf, ctx->in);
    buf += 64;
    len -= 64;
  }
  (memmove(((ctx->in)), ((buf)), ((len))));
}

c_fn void lutil_MD5Final(unsigned char * digest, struct lutil_MD5Context * ctx) {
  unsigned int count;
  unsigned char * p;
  count = (ctx->bits[0] >> 3) & 63;
  p = ctx->in + count;
  *p++ = 128;
  count = 64 - 1 - count;
  if (count < 8) {
    memset(p, '\x00', count);
    lutil_MD5Transform(ctx->buf, ctx->in);
    memset(ctx->in, '\x00', 56);
  } else {
    memset(p, '\x00', count - 8);
  }
  putu32(ctx->bits[0], ctx->in + 56);
  putu32(ctx->bits[1], ctx->in + 60);
  lutil_MD5Transform(ctx->buf, ctx->in);
  putu32(ctx->buf[0], digest);
  putu32(ctx->buf[1], digest + 4);
  putu32(ctx->buf[2], digest + 8);
  putu32(ctx->buf[3], digest + 12);
  memset(ctx, '\x00', (sizeof((*ctx))));
}

c_fn void lutil_MD5Transform(ber_uint_t * buf, const unsigned char * inraw) {
  ber_uint_t a;
  ber_uint_t b;
  ber_uint_t c;
  ber_uint_t d;
  ber_uint_t in[16];
  int i;
  for (i = 0; i < 16; ++i)
    in[i] = getu32(inraw + 4 * i);
  a = buf[0];
  b = buf[1];
  c = buf[2];
  d = buf[3];
  (a += (d ^ (b & (c ^ d))) + in[0] + 3614090360U, a &= 4294967295U, a = a << 7 | a >> (32 - 7), a += b);
  (d += (c ^ (a & (b ^ c))) + in[1] + 3905402710U, d &= 4294967295U, d = d << 12 | d >> (32 - 12), d += a);
  (c += (b ^ (d & (a ^ b))) + in[2] + 606105819, c &= 4294967295U, c = c << 17 | c >> (32 - 17), c += d);
  (b += (a ^ (c & (d ^ a))) + in[3] + 3250441966U, b &= 4294967295U, b = b << 22 | b >> (32 - 22), b += c);
  (a += (d ^ (b & (c ^ d))) + in[4] + 4118548399U, a &= 4294967295U, a = a << 7 | a >> (32 - 7), a += b);
  (d += (c ^ (a & (b ^ c))) + in[5] + 1200080426, d &= 4294967295U, d = d << 12 | d >> (32 - 12), d += a);
  (c += (b ^ (d & (a ^ b))) + in[6] + 2821735955U, c &= 4294967295U, c = c << 17 | c >> (32 - 17), c += d);
  (b += (a ^ (c & (d ^ a))) + in[7] + 4249261313U, b &= 4294967295U, b = b << 22 | b >> (32 - 22), b += c);
  (a += (d ^ (b & (c ^ d))) + in[8] + 1770035416, a &= 4294967295U, a = a << 7 | a >> (32 - 7), a += b);
  (d += (c ^ (a & (b ^ c))) + in[9] + 2336552879U, d &= 4294967295U, d = d << 12 | d >> (32 - 12), d += a);
  (c += (b ^ (d & (a ^ b))) + in[10] + 4294925233U, c &= 4294967295U, c = c << 17 | c >> (32 - 17), c += d);
  (b += (a ^ (c & (d ^ a))) + in[11] + 2304563134U, b &= 4294967295U, b = b << 22 | b >> (32 - 22), b += c);
  (a += (d ^ (b & (c ^ d))) + in[12] + 1804603682, a &= 4294967295U, a = a << 7 | a >> (32 - 7), a += b);
  (d += (c ^ (a & (b ^ c))) + in[13] + 4254626195U, d &= 4294967295U, d = d << 12 | d >> (32 - 12), d += a);
  (c += (b ^ (d & (a ^ b))) + in[14] + 2792965006U, c &= 4294967295U, c = c << 17 | c >> (32 - 17), c += d);
  (b += (a ^ (c & (d ^ a))) + in[15] + 1236535329, b &= 4294967295U, b = b << 22 | b >> (32 - 22), b += c);
  (a += (c ^ (d & (b ^ c))) + in[1] + 4129170786U, a &= 4294967295U, a = a << 5 | a >> (32 - 5), a += b);
  (d += (b ^ (c & (a ^ b))) + in[6] + 3225465664U, d &= 4294967295U, d = d << 9 | d >> (32 - 9), d += a);
  (c += (a ^ (b & (d ^ a))) + in[11] + 643717713, c &= 4294967295U, c = c << 14 | c >> (32 - 14), c += d);
  (b += (d ^ (a & (c ^ d))) + in[0] + 3921069994U, b &= 4294967295U, b = b << 20 | b >> (32 - 20), b += c);
  (a += (c ^ (d & (b ^ c))) + in[5] + 3593408605U, a &= 4294967295U, a = a << 5 | a >> (32 - 5), a += b);
  (d += (b ^ (c & (a ^ b))) + in[10] + 38016083, d &= 4294967295U, d = d << 9 | d >> (32 - 9), d += a);
  (c += (a ^ (b & (d ^ a))) + in[15] + 3634488961U, c &= 4294967295U, c = c << 14 | c >> (32 - 14), c += d);
  (b += (d ^ (a & (c ^ d))) + in[4] + 3889429448U, b &= 4294967295U, b = b << 20 | b >> (32 - 20), b += c);
  (a += (c ^ (d & (b ^ c))) + in[9] + 568446438, a &= 4294967295U, a = a << 5 | a >> (32 - 5), a += b);
  (d += (b ^ (c & (a ^ b))) + in[14] + 3275163606U, d &= 4294967295U, d = d << 9 | d >> (32 - 9), d += a);
  (c += (a ^ (b & (d ^ a))) + in[3] + 4107603335U, c &= 4294967295U, c = c << 14 | c >> (32 - 14), c += d);
  (b += (d ^ (a & (c ^ d))) + in[8] + 1163531501, b &= 4294967295U, b = b << 20 | b >> (32 - 20), b += c);
  (a += (c ^ (d & (b ^ c))) + in[13] + 2850285829U, a &= 4294967295U, a = a << 5 | a >> (32 - 5), a += b);
  (d += (b ^ (c & (a ^ b))) + in[2] + 4243563512U, d &= 4294967295U, d = d << 9 | d >> (32 - 9), d += a);
  (c += (a ^ (b & (d ^ a))) + in[7] + 1735328473, c &= 4294967295U, c = c << 14 | c >> (32 - 14), c += d);
  (b += (d ^ (a & (c ^ d))) + in[12] + 2368359562U, b &= 4294967295U, b = b << 20 | b >> (32 - 20), b += c);
  (a += (b ^ c ^ d) + in[5] + 4294588738U, a &= 4294967295U, a = a << 4 | a >> (32 - 4), a += b);
  (d += (a ^ b ^ c) + in[8] + 2272392833U, d &= 4294967295U, d = d << 11 | d >> (32 - 11), d += a);
  (c += (d ^ a ^ b) + in[11] + 1839030562, c &= 4294967295U, c = c << 16 | c >> (32 - 16), c += d);
  (b += (c ^ d ^ a) + in[14] + 4259657740U, b &= 4294967295U, b = b << 23 | b >> (32 - 23), b += c);
  (a += (b ^ c ^ d) + in[1] + 2763975236U, a &= 4294967295U, a = a << 4 | a >> (32 - 4), a += b);
  (d += (a ^ b ^ c) + in[4] + 1272893353, d &= 4294967295U, d = d << 11 | d >> (32 - 11), d += a);
  (c += (d ^ a ^ b) + in[7] + 4139469664U, c &= 4294967295U, c = c << 16 | c >> (32 - 16), c += d);
  (b += (c ^ d ^ a) + in[10] + 3200236656U, b &= 4294967295U, b = b << 23 | b >> (32 - 23), b += c);
  (a += (b ^ c ^ d) + in[13] + 681279174, a &= 4294967295U, a = a << 4 | a >> (32 - 4), a += b);
  (d += (a ^ b ^ c) + in[0] + 3936430074U, d &= 4294967295U, d = d << 11 | d >> (32 - 11), d += a);
  (c += (d ^ a ^ b) + in[3] + 3572445317U, c &= 4294967295U, c = c << 16 | c >> (32 - 16), c += d);
  (b += (c ^ d ^ a) + in[6] + 76029189, b &= 4294967295U, b = b << 23 | b >> (32 - 23), b += c);
  (a += (b ^ c ^ d) + in[9] + 3654602809U, a &= 4294967295U, a = a << 4 | a >> (32 - 4), a += b);
  (d += (a ^ b ^ c) + in[12] + 3873151461U, d &= 4294967295U, d = d << 11 | d >> (32 - 11), d += a);
  (c += (d ^ a ^ b) + in[15] + 530742520, c &= 4294967295U, c = c << 16 | c >> (32 - 16), c += d);
  (b += (c ^ d ^ a) + in[2] + 3299628645U, b &= 4294967295U, b = b << 23 | b >> (32 - 23), b += c);
  (a += (c ^ (b | ~d)) + in[0] + 4096336452U, a &= 4294967295U, a = a << 6 | a >> (32 - 6), a += b);
  (d += (b ^ (a | ~c)) + in[7] + 1126891415, d &= 4294967295U, d = d << 10 | d >> (32 - 10), d += a);
  (c += (a ^ (d | ~b)) + in[14] + 2878612391U, c &= 4294967295U, c = c << 15 | c >> (32 - 15), c += d);
  (b += (d ^ (c | ~a)) + in[5] + 4237533241U, b &= 4294967295U, b = b << 21 | b >> (32 - 21), b += c);
  (a += (c ^ (b | ~d)) + in[12] + 1700485571, a &= 4294967295U, a = a << 6 | a >> (32 - 6), a += b);
  (d += (b ^ (a | ~c)) + in[3] + 2399980690U, d &= 4294967295U, d = d << 10 | d >> (32 - 10), d += a);
  (c += (a ^ (d | ~b)) + in[10] + 4293915773U, c &= 4294967295U, c = c << 15 | c >> (32 - 15), c += d);
  (b += (d ^ (c | ~a)) + in[1] + 2240044497U, b &= 4294967295U, b = b << 21 | b >> (32 - 21), b += c);
  (a += (c ^ (b | ~d)) + in[8] + 1873313359, a &= 4294967295U, a = a << 6 | a >> (32 - 6), a += b);
  (d += (b ^ (a | ~c)) + in[15] + 4264355552U, d &= 4294967295U, d = d << 10 | d >> (32 - 10), d += a);
  (c += (a ^ (d | ~b)) + in[6] + 2734768916U, c &= 4294967295U, c = c << 15 | c >> (32 - 15), c += d);
  (b += (d ^ (c | ~a)) + in[13] + 1309151649, b &= 4294967295U, b = b << 21 | b >> (32 - 21), b += c);
  (a += (c ^ (b | ~d)) + in[4] + 4149444226U, a &= 4294967295U, a = a << 6 | a >> (32 - 6), a += b);
  (d += (b ^ (a | ~c)) + in[11] + 3174756917U, d &= 4294967295U, d = d << 10 | d >> (32 - 10), d += a);
  (c += (a ^ (d | ~b)) + in[2] + 718787259, c &= 4294967295U, c = c << 15 | c >> (32 - 15), c += d);
  (b += (d ^ (c | ~a)) + in[9] + 3951481745U, b &= 4294967295U, b = b << 21 | b >> (32 - 21), b += c);
  buf[0] += a;
  buf[1] += b;
  buf[2] += c;
  buf[3] += d;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Md5
