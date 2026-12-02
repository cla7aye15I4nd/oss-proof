import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EncB64Scalar

open C99

c_tu_begin sourceTU "crypto/evp/enc_b64_scalar.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_struct evp_Encode_Ctx_st {
  int num;
  unsigned char enc_data[80];
  int line_num;
  unsigned int flags;
};

c_global static const unsigned char base64_srp_bin2ascii_0[256] = {
  '0', '0', '0', '0', '1', '1', '1', '1',
  '2', '2', '2', '2', '3', '3', '3', '3',
  '4', '4', '4', '4', '5', '5', '5', '5',
  '6', '6', '6', '6', '7', '7', '7', '7',
  '8', '8', '8', '8', '9', '9', '9', '9',
  'A', 'A', 'A', 'A', 'B', 'B', 'B', 'B',
  'C', 'C', 'C', 'C', 'D', 'D', 'D', 'D',
  'E', 'E', 'E', 'E', 'F', 'F', 'F', 'F',
  'G', 'G', 'G', 'G', 'H', 'H', 'H', 'H',
  'I', 'I', 'I', 'I', 'J', 'J', 'J', 'J',
  'K', 'K', 'K', 'K', 'L', 'L', 'L', 'L',
  'M', 'M', 'M', 'M', 'N', 'N', 'N', 'N',
  'O', 'O', 'O', 'O', 'P', 'P', 'P', 'P',
  'Q', 'Q', 'Q', 'Q', 'R', 'R', 'R', 'R',
  'S', 'S', 'S', 'S', 'T', 'T', 'T', 'T',
  'U', 'U', 'U', 'U', 'V', 'V', 'V', 'V',
  'W', 'W', 'W', 'W', 'X', 'X', 'X', 'X',
  'Y', 'Y', 'Y', 'Y', 'Z', 'Z', 'Z', 'Z',
  'a', 'a', 'a', 'a', 'b', 'b', 'b', 'b',
  'c', 'c', 'c', 'c', 'd', 'd', 'd', 'd',
  'e', 'e', 'e', 'e', 'f', 'f', 'f', 'f',
  'g', 'g', 'g', 'g', 'h', 'h', 'h', 'h',
  'i', 'i', 'i', 'i', 'j', 'j', 'j', 'j',
  'k', 'k', 'k', 'k', 'l', 'l', 'l', 'l',
  'm', 'm', 'm', 'm', 'n', 'n', 'n', 'n',
  'o', 'o', 'o', 'o', 'p', 'p', 'p', 'p',
  'q', 'q', 'q', 'q', 'r', 'r', 'r', 'r',
  's', 's', 's', 's', 't', 't', 't', 't',
  'u', 'u', 'u', 'u', 'v', 'v', 'v', 'v',
  'w', 'w', 'w', 'w', 'x', 'x', 'x', 'x',
  'y', 'y', 'y', 'y', 'z', 'z', 'z', 'z',
  '.', '.', '.', '.', '/', '/', '/', '/'
};

c_global static const unsigned char base64_srp_bin2ascii_1[256] = {
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/'
};

c_global static const unsigned char base64_srp_bin2ascii_2[256] = {
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/',
  '0', '1', '2', '3', '4', '5', '6', '7',
  '8', '9', 'A', 'B', 'C', 'D', 'E', 'F',
  'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N',
  'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
  'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd',
  'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't',
  'u', 'v', 'w', 'x', 'y', 'z', '.', '/'
};

c_global static const unsigned char base64_std_bin2ascii_0[256] = {
  'A', 'A', 'A', 'A', 'B', 'B', 'B', 'B',
  'C', 'C', 'C', 'C', 'D', 'D', 'D', 'D',
  'E', 'E', 'E', 'E', 'F', 'F', 'F', 'F',
  'G', 'G', 'G', 'G', 'H', 'H', 'H', 'H',
  'I', 'I', 'I', 'I', 'J', 'J', 'J', 'J',
  'K', 'K', 'K', 'K', 'L', 'L', 'L', 'L',
  'M', 'M', 'M', 'M', 'N', 'N', 'N', 'N',
  'O', 'O', 'O', 'O', 'P', 'P', 'P', 'P',
  'Q', 'Q', 'Q', 'Q', 'R', 'R', 'R', 'R',
  'S', 'S', 'S', 'S', 'T', 'T', 'T', 'T',
  'U', 'U', 'U', 'U', 'V', 'V', 'V', 'V',
  'W', 'W', 'W', 'W', 'X', 'X', 'X', 'X',
  'Y', 'Y', 'Y', 'Y', 'Z', 'Z', 'Z', 'Z',
  'a', 'a', 'a', 'a', 'b', 'b', 'b', 'b',
  'c', 'c', 'c', 'c', 'd', 'd', 'd', 'd',
  'e', 'e', 'e', 'e', 'f', 'f', 'f', 'f',
  'g', 'g', 'g', 'g', 'h', 'h', 'h', 'h',
  'i', 'i', 'i', 'i', 'j', 'j', 'j', 'j',
  'k', 'k', 'k', 'k', 'l', 'l', 'l', 'l',
  'm', 'm', 'm', 'm', 'n', 'n', 'n', 'n',
  'o', 'o', 'o', 'o', 'p', 'p', 'p', 'p',
  'q', 'q', 'q', 'q', 'r', 'r', 'r', 'r',
  's', 's', 's', 's', 't', 't', 't', 't',
  'u', 'u', 'u', 'u', 'v', 'v', 'v', 'v',
  'w', 'w', 'w', 'w', 'x', 'x', 'x', 'x',
  'y', 'y', 'y', 'y', 'z', 'z', 'z', 'z',
  '0', '0', '0', '0', '1', '1', '1', '1',
  '2', '2', '2', '2', '3', '3', '3', '3',
  '4', '4', '4', '4', '5', '5', '5', '5',
  '6', '6', '6', '6', '7', '7', '7', '7',
  '8', '8', '8', '8', '9', '9', '9', '9',
  '+', '+', '+', '+', '/', '/', '/', '/'
};

c_global static const unsigned char base64_std_bin2ascii_1[256] = {
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/'
};

c_global static const unsigned char base64_std_bin2ascii_2[256] = {
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/',
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
  'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
  'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
  'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f',
  'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n',
  'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
  'w', 'x', 'y', 'z', '0', '1', '2', '3',
  '4', '5', '6', '7', '8', '9', '+', '/'
};

c_fn size_t evp_encodeblock_int(EVP_ENCODE_CTX * ctx, unsigned char * t, const unsigned char * f, int dlen, int * wrap_cnt) {
  int i = 0;
  size_t ret = 0;
  uint8_t t1;
  uint8_t t2;
  uint8_t t3;
  const unsigned char * e0;
  const unsigned char * e1;
  const unsigned char * e2;
  int srp = (ctx != ((void *)0) && (ctx->flags & 2) != 0);
  int wrap_cnt_by_input = *wrap_cnt / 4 * 3;
  const int ctx_length = (ctx != ((void *)0)) ? 48 : 0;
  if (srp) {
    e0 = base64_srp_bin2ascii_0;
    e1 = base64_srp_bin2ascii_1;
    e2 = base64_srp_bin2ascii_2;
  } else {
    e0 = base64_std_bin2ascii_0;
    e1 = base64_std_bin2ascii_1;
    e2 = base64_std_bin2ascii_2;
  }
  if (ctx_length == 1) {
    while (i < dlen && ctx != ((void *)0)) {
      t1 = f[i];
      *(t++) = e0[t1];
      *(t++) = e1[(t1 & 3) << 4];
      *(t++) = '=';
      *(t++) = '=';
      *(t++) = '\x0a';
      ret += 5;
      i++;
    }
    *t = '\x00';
    ret.-;
    return ret;
  } else
    if (ctx_length % 3 != 0) {
      i = 0;
      int wrap_cnt_nm3 = 0;
      while (i + 2 < dlen) {
        if (ctx != ((void *)0)) {
          if ((wrap_cnt_nm3 < 48 && (wrap_cnt_nm3 + 3 + wrap_cnt_by_input) > 48) && ((ctx->flags & 1) == 0)) {
            switch (48 % 3) {
            case 0:
              break;
            case 1:
              t1 = f[i];
            *(t++) = e0[t1];
            *(t++) = e1[(t1 & 3) << 4];
            *(t++) = '=';
            *(t++) = '=';
            ret += 4;
            i++;
            break;
            case 2:
              t1 = f[i];
            t2 = f[i + 1];
            *(t++) = e0[t1];
            *(t++) = e1[((t1 & 3) << 4) | ((t2 >> 4) & 15)];
            *(t++) = e2[(t2 & 15) << 2];
            *(t++) = '=';
            i += 2;
            ret += 4;
            break;
            }
            *(t++) = '\x0a';
            ret++;
            wrap_cnt_nm3 = 0;
          }
        }
        if (ctx_length >= 4 && i + 2 < dlen) {
          t1 = f[i];
          t2 = f[i + 1];
          t3 = f[i + 2];
          *(t++) = e0[t1];
          *(t++) = e1[((t1 & 3) << 4) | ((t2 >> 4) & 15)];
          *(t++) = e1[((t2 & 15) << 2) | ((t3 >> 6) & 3)];
          *(t++) = e2[t3];
          ret += 4;
          wrap_cnt_nm3 += 3;
          i += 3;
        }
      }
    } else {
      for (i = 0; i + 2 < dlen; i += 3) {
        t1 = f[i];
        t2 = f[i + 1];
        t3 = f[i + 2];
        *(t++) = e0[t1];
        *(t++) = e1[((t1 & 3) << 4) | ((t2 >> 4) & 15)];
        *(t++) = e1[((t2 & 15) << 2) | ((t3 >> 6) & 3)];
        *(t++) = e2[t3];
        ret += 4;
        if (ctx != ((void *)0)) {
          if ((i + 3 + wrap_cnt_by_input) % 48 == 0 && ((ctx->flags & 1) == 0) && 48 % 3 == 0) {
            *(t++) = '\x0a';
            ret++;
          }
        }
      }
    }
  switch (dlen - i) {
  case 0:
    break;
  case 1:
    t1 = f[i];
  *(t++) = e0[t1];
  *(t++) = e1[(t1 & 3) << 4];
  *(t++) = '=';
  *(t++) = '=';
  ret += 4;
  if (ctx != ((void *)0)) {
    if ((i + 1 + wrap_cnt_by_input) % 48 == 0 && ((ctx->flags & 1) == 0) && 48 % 3 == 0) {
      *(t++) = '\x0a';
      ret++;
    }
  }
  break;
  case 2:
    t1 = f[i];
  t2 = f[i + 1];
  *(t++) = e0[t1];
  *(t++) = e1[((t1 & 3) << 4) | ((t2 >> 4) & 15)];
  *(t++) = e2[(t2 & 15) << 2];
  *(t++) = '=';
  ret += 4;
  if (ctx != ((void *)0)) {
    if ((i + 2 + wrap_cnt_by_input) % 48 == 0 && ((ctx->flags & 1) == 0) && 48 % 3 == 0) {
      *(t++) = '\x0a';
      ret++;
    }
  }
  break;
  }
  *t = '\x00';
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EncB64Scalar
