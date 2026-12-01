import Zlib.Code.«abi.h»

/-! A gzip header spans multiple output buffers. The client registers the header before
filling it, changes compression parameters while draining it, and checks every decoded field. -/
namespace Zlib.Examples.SegmentedHeader
open C99

c_tu_begin sourceTU "segmented-header.c"
c_include_local "abi_common.h"
c_define N := 8192
c_define CHUNK := 31
c_global static Bytef name[N];
c_global static Bytef comment[N];
c_global static Bytef stored_name[N];
c_global static Bytef stored_comment[N];
c_global static Bytef compressed[3 * N];
c_global static Bytef extra[3] = {1, 2, 3};
c_global static Bytef stored_extra[3];
c_global static Bytef plain[] = "header followed by payload";

c_proto int deflateSetHeader(z_streamp strm, gz_headerp head);
c_proto int deflateParams(z_streamp strm, int level, int strategy);
c_proto int inflateGetHeader(z_streamp strm, gz_headerp head);

c_fn static void next_chunk(z_stream *s) {
    s->next_out = compressed + s->total_out;
    s->avail_out = sizeof(compressed) - s->total_out > CHUNK ?
                   CHUNK : (uInt)(sizeof(compressed) - s->total_out);
}

c_fn int main(void) {
    z_stream enc = {0};
    z_stream dec = {0};
    gz_header header = {0};
    gz_header stored = {0};
    Bytef unpacked[64];
    int ret;
    if (deflateInit2(&enc, 1, Z_DEFLATED, 31, 2, Z_DEFAULT_STRATEGY) != Z_OK ||
        deflateSetHeader(&enc, &header) != Z_OK)
        return 1;
    memset(name, 'n', N - 1);
    memset(comment, 'c', N - 1);
    header.name = name;
    header.comment = comment;
    header.extra = extra;
    header.extra_len = sizeof(extra);
    header.hcrc = 1;
    enc.next_in = plain;
    enc.avail_in = sizeof(plain);
    next_chunk(&enc);
    if (deflate(&enc, Z_NO_FLUSH) != Z_OK || enc.avail_out != 0)
        return 2;
    do {
        next_chunk(&enc);
        if (!enc.avail_out)
            return 3;
        ret = deflateParams(&enc, 6, Z_FILTERED);
    } while (ret == Z_BUF_ERROR);
    if (ret != Z_OK)
        return 4;
    do {
        next_chunk(&enc);
        if (!enc.avail_out)
            return 5;
        ret = deflate(&enc, Z_FINISH);
    } while (ret == Z_OK);
    if (ret != Z_STREAM_END || deflateEnd(&enc) != Z_OK)
        return 6;
    stored.name = stored_name;
    stored.name_max = sizeof(stored_name);
    stored.comment = stored_comment;
    stored.comm_max = sizeof(stored_comment);
    stored.extra = stored_extra;
    stored.extra_max = sizeof(stored_extra);
    if (inflateInit2(&dec, 31) != Z_OK || inflateGetHeader(&dec, &stored) != Z_OK)
        return 7;
    dec.next_in = compressed;
    dec.avail_in = (uInt)enc.total_out;
    dec.next_out = unpacked;
    dec.avail_out = sizeof(unpacked);
    if (inflate(&dec, Z_FINISH) != Z_STREAM_END || inflateEnd(&dec) != Z_OK)
        return 8;
    if (!stored.done || !stored.hcrc || stored.extra_len != sizeof(extra) ||
        memcmp(extra, stored_extra, sizeof(extra)) || memcmp(name, stored_name, N) ||
        memcmp(comment, stored_comment, N) || memcmp(plain, unpacked, sizeof(plain)))
        return 9;
    return 0;
}

c_tu_end sourceTU
end Zlib.Examples.SegmentedHeader
