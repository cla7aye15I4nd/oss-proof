import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMd4.Md4Dgst

open C99

c_tu_begin sourceTU "crypto/md4/md4_dgst.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int MD4_LONG;

c_struct MD4state_st {
  MD4_LONG A;
  MD4_LONG B;
  MD4_LONG C;
  MD4_LONG D;
  MD4_LONG Nl;
  MD4_LONG Nh;
  MD4_LONG data[16];
  unsigned int num;
};

c_typedef struct MD4state_st MD4_CTX;

c_proto void md4_block_data_order(MD4_CTX * c, const void * p, size_t num);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn int MD4_Update(MD4_CTX * c, const void * data_, size_t len) {
  const unsigned char * data = data_;
  unsigned char * p;
  MD4_LONG l;
  size_t n;
  if (__builtin_expect(!!(len == 0), 0))
    return 1;
  l = (c->Nl + (((MD4_LONG)len) << 3)) & 4294967295UL;
  if (__builtin_expect(!!(l < c->Nl), 0))
    c->Nh++;
  c->Nh += (MD4_LONG)(len >> 29);
  c->Nl = l;
  n = c->num;
  if (__builtin_expect(!!(n != 0), 1)) {
    p = (unsigned char *)c->data;
    if (len >= 64 || len + n >= 64) {
      memcpy(p + n, data, 64 - n);
      md4_block_data_order(c, p, 1);
      n = 64 - n;
      data += n;
      len -= n;
      c->num = 0;
      memset(p, 0, 64);
    } else {
      memcpy(p + n, data, len);
      c->num += (unsigned int)len;
      return 1;
    }
  }
  n = len / 64;
  if (n > 0) {
    md4_block_data_order(c, data, n);
    n *= 64;
    data += n;
    len -= n;
  }
  if (len != 0) {
    p = (unsigned char *)c->data;
    c->num = (unsigned int)len;
    memcpy(p, data, len);
  }
  return 1;
}

c_fn void MD4_Transform(MD4_CTX * c, const unsigned char * data) {
  md4_block_data_order(c, data, 1);
}

c_fn int MD4_Final(unsigned char * md, MD4_CTX * c) {
  unsigned char * p = (unsigned char *)c->data;
  size_t n = c->num;
  p[n] = 128;
  n++;
  if (n > (64 - 8)) {
    memset(p + n, 0, 64 - n);
    n = 0;
    md4_block_data_order(c, p, 1);
  }
  memset(p + n, 0, 64 - 8 - n);
  p += 64 - 8;
  (void)(*((p)++) = (unsigned char)(((c->Nl)) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 24) & 255), c->Nl);
  (void)(*((p)++) = (unsigned char)(((c->Nh)) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 24) & 255), c->Nh);
  p -= 64;
  md4_block_data_order(c, p, 1);
  c->num = 0;
  OPENSSL_cleanse(p, 64);
  do {
    unsigned long ll;
    ll = (c)->A;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->B;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->C;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->D;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
  } while (0);
  return 1;
}

c_fn int MD4_Init(MD4_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  c->A = (unsigned long)1732584193L;
  c->B = (unsigned long)4023233417L;
  c->C = (unsigned long)2562383102L;
  c->D = (unsigned long)271733878L;
  return 1;
}

c_fn void md4_block_data_order(MD4_CTX * c, const void * data_, size_t num) {
  const unsigned char * data = data_;
  unsigned int A;
  unsigned int B;
  unsigned int C;
  unsigned int D;
  unsigned int l;
  unsigned int XX0;
  unsigned int XX1;
  unsigned int XX2;
  unsigned int XX3;
  unsigned int XX4;
  unsigned int XX5;
  unsigned int XX6;
  unsigned int XX7;
  unsigned int XX8;
  unsigned int XX9;
  unsigned int XX10;
  unsigned int XX11;
  unsigned int XX12;
  unsigned int XX13;
  unsigned int XX14;
  unsigned int XX15;
  A = c->A;
  B = c->B;
  C = c->C;
  D = c->D;
  for (; num.-; ) {
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX0 = l;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX1 = l;
    {
      A += ((XX0) + (0) + (((((C)) ^ ((D))) & ((B))) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX2 = l;
    {
      D += ((XX1) + (0) + (((((B)) ^ ((C))) & ((A))) ^ ((C))));
      D = (((D) << (7)) | (((D) & 4294967295U) >> (32 - (7))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX3 = l;
    {
      C += ((XX2) + (0) + (((((A)) ^ ((B))) & ((D))) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX4 = l;
    {
      B += ((XX3) + (0) + (((((D)) ^ ((A))) & ((C))) ^ ((A))));
      B = (((B) << (19)) | (((B) & 4294967295U) >> (32 - (19))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX5 = l;
    {
      A += ((XX4) + (0) + (((((C)) ^ ((D))) & ((B))) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX6 = l;
    {
      D += ((XX5) + (0) + (((((B)) ^ ((C))) & ((A))) ^ ((C))));
      D = (((D) << (7)) | (((D) & 4294967295U) >> (32 - (7))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX7 = l;
    {
      C += ((XX6) + (0) + (((((A)) ^ ((B))) & ((D))) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX8 = l;
    {
      B += ((XX7) + (0) + (((((D)) ^ ((A))) & ((C))) ^ ((A))));
      B = (((B) << (19)) | (((B) & 4294967295U) >> (32 - (19))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX9 = l;
    {
      A += ((XX8) + (0) + (((((C)) ^ ((D))) & ((B))) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX10 = l;
    {
      D += ((XX9) + (0) + (((((B)) ^ ((C))) & ((A))) ^ ((C))));
      D = (((D) << (7)) | (((D) & 4294967295U) >> (32 - (7))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX11 = l;
    {
      C += ((XX10) + (0) + (((((A)) ^ ((B))) & ((D))) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX12 = l;
    {
      B += ((XX11) + (0) + (((((D)) ^ ((A))) & ((C))) ^ ((A))));
      B = (((B) << (19)) | (((B) & 4294967295U) >> (32 - (19))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX13 = l;
    {
      A += ((XX12) + (0) + (((((C)) ^ ((D))) & ((B))) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX14 = l;
    {
      D += ((XX13) + (0) + (((((B)) ^ ((C))) & ((A))) ^ ((C))));
      D = (((D) << (7)) | (((D) & 4294967295U) >> (32 - (7))));
    }
    ;
    ;
    (void)(l = (((unsigned long)(*((data)++)))), l |= (((unsigned long)(*((data)++))) << 8), l |= (((unsigned long)(*((data)++))) << 16), l |= (((unsigned long)(*((data)++))) << 24));
    XX15 = l;
    {
      C += ((XX14) + (0) + (((((A)) ^ ((B))) & ((D))) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    {
      B += ((XX15) + (0) + (((((D)) ^ ((A))) & ((C))) ^ ((A))));
      B = (((B) << (19)) | (((B) & 4294967295U) >> (32 - (19))));
    }
    ;
    ;
    {
      A += ((XX0) + (1518500249L) + ((((B)) & ((C))) | (((B)) & ((D))) | (((C)) & ((D)))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX4) + (1518500249L) + ((((A)) & ((B))) | (((A)) & ((C))) | (((B)) & ((C)))));
      D = (((D) << (5)) | (((D) & 4294967295U) >> (32 - (5))));
    }
    ;
    ;
    {
      C += ((XX8) + (1518500249L) + ((((D)) & ((A))) | (((D)) & ((B))) | (((A)) & ((B)))));
      C = (((C) << (9)) | (((C) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      B += ((XX12) + (1518500249L) + ((((C)) & ((D))) | (((C)) & ((A))) | (((D)) & ((A)))));
      B = (((B) << (13)) | (((B) & 4294967295U) >> (32 - (13))));
    }
    ;
    ;
    {
      A += ((XX1) + (1518500249L) + ((((B)) & ((C))) | (((B)) & ((D))) | (((C)) & ((D)))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX5) + (1518500249L) + ((((A)) & ((B))) | (((A)) & ((C))) | (((B)) & ((C)))));
      D = (((D) << (5)) | (((D) & 4294967295U) >> (32 - (5))));
    }
    ;
    ;
    {
      C += ((XX9) + (1518500249L) + ((((D)) & ((A))) | (((D)) & ((B))) | (((A)) & ((B)))));
      C = (((C) << (9)) | (((C) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      B += ((XX13) + (1518500249L) + ((((C)) & ((D))) | (((C)) & ((A))) | (((D)) & ((A)))));
      B = (((B) << (13)) | (((B) & 4294967295U) >> (32 - (13))));
    }
    ;
    ;
    {
      A += ((XX2) + (1518500249L) + ((((B)) & ((C))) | (((B)) & ((D))) | (((C)) & ((D)))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX6) + (1518500249L) + ((((A)) & ((B))) | (((A)) & ((C))) | (((B)) & ((C)))));
      D = (((D) << (5)) | (((D) & 4294967295U) >> (32 - (5))));
    }
    ;
    ;
    {
      C += ((XX10) + (1518500249L) + ((((D)) & ((A))) | (((D)) & ((B))) | (((A)) & ((B)))));
      C = (((C) << (9)) | (((C) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      B += ((XX14) + (1518500249L) + ((((C)) & ((D))) | (((C)) & ((A))) | (((D)) & ((A)))));
      B = (((B) << (13)) | (((B) & 4294967295U) >> (32 - (13))));
    }
    ;
    ;
    {
      A += ((XX3) + (1518500249L) + ((((B)) & ((C))) | (((B)) & ((D))) | (((C)) & ((D)))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX7) + (1518500249L) + ((((A)) & ((B))) | (((A)) & ((C))) | (((B)) & ((C)))));
      D = (((D) << (5)) | (((D) & 4294967295U) >> (32 - (5))));
    }
    ;
    ;
    {
      C += ((XX11) + (1518500249L) + ((((D)) & ((A))) | (((D)) & ((B))) | (((A)) & ((B)))));
      C = (((C) << (9)) | (((C) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      B += ((XX15) + (1518500249L) + ((((C)) & ((D))) | (((C)) & ((A))) | (((D)) & ((A)))));
      B = (((B) << (13)) | (((B) & 4294967295U) >> (32 - (13))));
    }
    ;
    ;
    {
      A += ((XX0) + (1859775393L) + (((B)) ^ ((C)) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX8) + (1859775393L) + (((A)) ^ ((B)) ^ ((C))));
      D = (((D) << (9)) | (((D) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      C += ((XX4) + (1859775393L) + (((D)) ^ ((A)) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    {
      B += ((XX12) + (1859775393L) + (((C)) ^ ((D)) ^ ((A))));
      B = (((B) << (15)) | (((B) & 4294967295U) >> (32 - (15))));
    }
    ;
    ;
    {
      A += ((XX2) + (1859775393L) + (((B)) ^ ((C)) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX10) + (1859775393L) + (((A)) ^ ((B)) ^ ((C))));
      D = (((D) << (9)) | (((D) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      C += ((XX6) + (1859775393L) + (((D)) ^ ((A)) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    {
      B += ((XX14) + (1859775393L) + (((C)) ^ ((D)) ^ ((A))));
      B = (((B) << (15)) | (((B) & 4294967295U) >> (32 - (15))));
    }
    ;
    ;
    {
      A += ((XX1) + (1859775393L) + (((B)) ^ ((C)) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX9) + (1859775393L) + (((A)) ^ ((B)) ^ ((C))));
      D = (((D) << (9)) | (((D) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      C += ((XX5) + (1859775393L) + (((D)) ^ ((A)) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    {
      B += ((XX13) + (1859775393L) + (((C)) ^ ((D)) ^ ((A))));
      B = (((B) << (15)) | (((B) & 4294967295U) >> (32 - (15))));
    }
    ;
    ;
    {
      A += ((XX3) + (1859775393L) + (((B)) ^ ((C)) ^ ((D))));
      A = (((A) << (3)) | (((A) & 4294967295U) >> (32 - (3))));
    }
    ;
    ;
    {
      D += ((XX11) + (1859775393L) + (((A)) ^ ((B)) ^ ((C))));
      D = (((D) << (9)) | (((D) & 4294967295U) >> (32 - (9))));
    }
    ;
    ;
    {
      C += ((XX7) + (1859775393L) + (((D)) ^ ((A)) ^ ((B))));
      C = (((C) << (11)) | (((C) & 4294967295U) >> (32 - (11))));
    }
    ;
    ;
    {
      B += ((XX15) + (1859775393L) + (((C)) ^ ((D)) ^ ((A))));
      B = (((B) << (15)) | (((B) & 4294967295U) >> (32 - (15))));
    }
    ;
    ;
    A = c->A += A;
    B = c->B += B;
    C = c->C += C;
    D = c->D += D;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoMd4.Md4Dgst
