import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.D1Transcript

open C99

c_tu_begin sourceTU "ssl/d1_transcript.c"


c_typedef unsigned long size_t;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int PACKET_peek_net_3(const PACKET * pkt, unsigned long * data) {
  if (PACKET_remaining(pkt) < 3)
    return 0;
  *data = ((unsigned long)(*pkt->curr)) << 16;
  *data |= ((unsigned long)(*(pkt->curr + 1))) << 8;
  *data |= *(pkt->curr + 2);
  return 1;
}

c_fn static inline int PACKET_get_net_3(PACKET * pkt, unsigned long * data) {
  if (!PACKET_peek_net_3(pkt, data))
    return 0;
  packet_forward(pkt, 3);
  return 1;
}

c_fn static inline int PACKET_peek_1(const PACKET * pkt, unsigned int * data) {
  if (!PACKET_remaining(pkt))
    return 0;
  *data = *pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_1(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_1(pkt, data))
    return 0;
  packet_forward(pkt, 1);
  return 1;
}

c_fn int dtls13_transcript_hash_update(EVP_MD_CTX * mdctx, const unsigned char * buf, size_t len) {
  while (len > 0) {
    PACKET hmhdr;
    unsigned long hmbodylen;
    unsigned int msgtype;
    size_t hmhdrlen;
    if (!__builtin_expect(!!((len >= 4) != 0), 1) || !PACKET_buf_init(&hmhdr, buf, 4) || !PACKET_get_1(&hmhdr, &msgtype) || !PACKET_get_net_3(&hmhdr, &hmbodylen))
      return 0;
    hmhdrlen = (msgtype == 254) ? 4 : 12;
    if (!__builtin_expect(!!((hmhdrlen + hmbodylen <= len) != 0), 1) || !EVP_DigestUpdate(mdctx, buf, 4) || !EVP_DigestUpdate(mdctx, buf + hmhdrlen, hmbodylen))
      return 0;
    buf += hmhdrlen + hmbodylen;
    len -= hmhdrlen + hmbodylen;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Ssl.D1Transcript
