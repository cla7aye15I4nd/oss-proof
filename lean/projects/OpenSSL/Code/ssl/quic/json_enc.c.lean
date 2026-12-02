import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.JsonEnc

open C99

c_tu_begin sourceTU "ssl/quic/json_enc.c"


c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_struct json_write_buf {
  BIO * bio;
  char * buf;
  size_t alloc;
  size_t cur;
};

c_struct ossl_json_enc_st {
  uint32_t flags;
  unsigned char error;
  unsigned char stack_end_bit;
  unsigned char state;
  unsigned char * stack;
  unsigned char defer_indent;
  unsigned char stack_small[16];
  struct json_write_buf wbuf;
  size_t stack_end_byte;
  size_t stack_bytes;
};

c_typedef struct ossl_json_enc_st OSSL_JSON_ENC;

c_proto void ossl_json_cleanup(OSSL_JSON_ENC * json);

c_proto int ossl_json_flush(OSSL_JSON_ENC * json);

c_proto int ossl_json_in_error(OSSL_JSON_ENC * json);

c_proto void ossl_json_u64(OSSL_JSON_ENC * json, uint64_t value);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto static int wbuf_flush(struct json_write_buf * wbuf, int full);

c_fn static int wbuf_init(struct json_write_buf * wbuf, BIO * bio, size_t alloc) {
  wbuf->buf = CRYPTO_malloc(alloc, "ssl/quic/json_enc.c", 24);
  if (wbuf->buf == ((void *)0))
    return 0;
  wbuf->cur = 0;
  wbuf->alloc = alloc;
  wbuf->bio = bio;
  return 1;
}

c_fn static void wbuf_cleanup(struct json_write_buf * wbuf) {
  CRYPTO_free(wbuf->buf, "ssl/quic/json_enc.c", 36);
  wbuf->buf = ((void *)0);
  wbuf->alloc = 0;
}

c_fn static void wbuf_set0_bio(struct json_write_buf * wbuf, BIO * bio) {
  wbuf->bio = bio;
}

c_fn static inline void wbuf_clean(struct json_write_buf * wbuf) {
  wbuf->cur = 0;
}

c_fn static inline size_t wbuf_avail(struct json_write_buf * wbuf) {
  return wbuf->alloc - wbuf->cur;
}

c_fn static inline int wbuf_write_char(struct json_write_buf * wbuf, char c) {
  if (wbuf_avail(wbuf) == 0) {
    if (!wbuf_flush(wbuf, 0))
      return 0;
  }
  wbuf->buf[wbuf->cur++] = c;
  return 1;
}

c_fn static int wbuf_write_str(struct json_write_buf * wbuf, const char * s) {
  char c;
  while ((c = *s++) != 0)
    if (!wbuf_write_char(wbuf, c))
      return 0;
  return 1;
}

c_fn static int wbuf_flush(struct json_write_buf * wbuf, int full) {
  size_t written = 0;
  size_t total_written = 0;
  while (total_written < wbuf->cur) {
    if (!BIO_write_ex(wbuf->bio, wbuf->buf + total_written, wbuf->cur - total_written, &written)) {
      memmove(wbuf->buf, wbuf->buf + total_written, wbuf->cur - total_written);
      wbuf->cur = 0;
      return 0;
    }
    total_written += written;
  }
  wbuf->cur = 0;
  if (full)
    (void)(int)BIO_ctrl(wbuf->bio, 11, 0, ((void *)0));
  return 1;
}

c_fn static int json_ensure_stack_size(OSSL_JSON_ENC * json, size_t num_bytes) {
  unsigned char * stack;
  if (json->stack_bytes >= num_bytes)
    return 1;
  if (num_bytes <= ((sizeof((json->stack_small))) / (sizeof(((json->stack_small)[0]))))) {
    stack = json->stack_small;
  } else {
    if (json->stack == json->stack_small)
      json->stack = ((void *)0);
    stack = CRYPTO_realloc(json->stack, num_bytes, "ssl/quic/json_enc.c", 130);
    if (stack == ((void *)0))
      return 0;
  }
  json->stack = stack;
  json->stack_bytes = num_bytes;
  return 1;
}

c_fn static int json_push(OSSL_JSON_ENC * json, unsigned int v) {
  if (v > 1)
    return 0;
  if (json->stack_end_byte >= json->stack_bytes) {
    size_t new_size = (json->stack_bytes == 0) ? ((sizeof((json->stack_small))) / (sizeof(((json->stack_small)[0])))) : (json->stack_bytes * 2);
    if (!json_ensure_stack_size(json, new_size))
      return 0;
    json->stack_bytes = new_size;
  }
  if (v > 0)
    json->stack[json->stack_end_byte] |= (v << json->stack_end_bit);
  else
    json->stack[json->stack_end_byte] &= ~(1U << json->stack_end_bit);
  json->stack_end_bit = (json->stack_end_bit + 1) % 8;
  if (json->stack_end_bit == 0)
    ++json->stack_end_byte;
  return 1;
}

c_fn static int json_pop(OSSL_JSON_ENC * json) {
  if (json->stack_end_byte == 0 && json->stack_end_bit == 0)
    return 0;
  if (json->stack_end_bit == 0) {
    .-json->stack_end_byte;
    json->stack_end_bit = 8 - 1;
  } else {
    .-json->stack_end_bit;
  }
  return 1;
}

c_fn static int json_peek(OSSL_JSON_ENC * json) {
  size_t obyte;
  size_t obit;
  obyte = json->stack_end_byte;
  obit = json->stack_end_bit;
  if (obit == 0) {
    if (obyte == 0)
      return -1;
    .-obyte;
    obit = 8 - 1;
  } else {
    .-obit;
  }
  return (json->stack[obyte] & (1U << obit)) != 0;
}

c_enum { STATE_PRE_KEY, STATE_PRE_ITEM, STATE_PRE_COMMA };

c_fn static inline int in_ijson(const OSSL_JSON_ENC * json) {
  return (json->flags & (1U << 2)) != 0;
}

c_fn static inline int in_seq(const OSSL_JSON_ENC * json) {
  return (json->flags & (1U << 0)) != 0;
}

c_fn static inline int in_pretty(const OSSL_JSON_ENC * json) {
  return (json->flags & (1U << 1)) != 0;
}

c_fn int ossl_json_init(OSSL_JSON_ENC * json, BIO * bio, uint32_t flags) {
  memset(json, 0, (sizeof((*json))));
  json->flags = flags;
  json->error = 0;
  if (!wbuf_init(&json->wbuf, bio, 4096))
    return 0;
  json->state = STATE_PRE_COMMA;
  return 1;
}

c_fn void ossl_json_cleanup(OSSL_JSON_ENC * json) {
  wbuf_cleanup(&json->wbuf);
  if (json->stack != json->stack_small)
    CRYPTO_free(json->stack, "ssl/quic/json_enc.c", 254);
  json->stack = ((void *)0);
}

c_fn int ossl_json_flush_cleanup(OSSL_JSON_ENC * json) {
  int ok = ossl_json_flush(json);
  ossl_json_cleanup(json);
  return ok;
}

c_fn int ossl_json_reset(OSSL_JSON_ENC * json) {
  wbuf_clean(&json->wbuf);
  json->stack_end_byte = 0;
  json->stack_end_bit = 0;
  json->error = 0;
  return 1;
}

c_fn int ossl_json_flush(OSSL_JSON_ENC * json) {
  return wbuf_flush(&json->wbuf, 1);
}

c_fn int ossl_json_set0_sink(OSSL_JSON_ENC * json, BIO * bio) {
  wbuf_set0_bio(&json->wbuf, bio);
  return 1;
}

c_fn int ossl_json_in_error(OSSL_JSON_ENC * json) {
  return json->error;
}

c_proto static void json_write_qstring(OSSL_JSON_ENC * json, const char * str);

c_proto static void json_indent(OSSL_JSON_ENC * json);

c_fn static void json_raise_error(OSSL_JSON_ENC * json) {
  json->error = 1;
}

c_fn static void json_undefer(OSSL_JSON_ENC * json) {
  if (!json->defer_indent)
    return;
  json_indent(json);
}

c_fn static void json_write_char(OSSL_JSON_ENC * json, char ch) {
  if (ossl_json_in_error(json))
    return;
  json_undefer(json);
  if (!wbuf_write_char(&json->wbuf, ch))
    json_raise_error(json);
}

c_fn static void json_write_str(OSSL_JSON_ENC * json, const char * s) {
  if (ossl_json_in_error(json))
    return;
  json_undefer(json);
  if (!wbuf_write_str(&json->wbuf, s))
    json_raise_error(json);
}

c_fn static void json_indent(OSSL_JSON_ENC * json) {
  size_t i;
  size_t depth;
  json->defer_indent = 0;
  if (!in_pretty(json))
    return;
  json_write_char(json, '\x0a');
  depth = json->stack_end_byte * 8 + json->stack_end_bit;
  for (i = 0; i < depth * 4; ++i)
    json_write_str(json, "    ");
}

c_fn static int json_pre_item(OSSL_JSON_ENC * json) {
  int s;
  if (ossl_json_in_error(json))
    return 0;
  switch (json->state) {
  case STATE_PRE_COMMA:
    s = json_peek(json);
  if (s == 0) {
    json_raise_error(json);
    return 0;
  }
  if (s == 1) {
    json_write_char(json, ',');
    if (ossl_json_in_error(json))
      return 0;
    json_indent(json);
  }
  if (s < 0 && in_seq(json))
    json_write_char(json, '\x1e');
  json->state = STATE_PRE_ITEM;
  break;
  case STATE_PRE_ITEM:
    break;
  case STATE_PRE_KEY:
  default:
    json_raise_error(json);
  return 0;
  }
  return 1;
}

c_fn static void json_post_item(OSSL_JSON_ENC * json) {
  int s = json_peek(json);
  json->state = STATE_PRE_COMMA;
  if (s < 0 && in_seq(json))
    json_write_char(json, '\x0a');
}

c_fn static void composite_begin(OSSL_JSON_ENC * json, int type, char ch) {
  if (!json_pre_item(json) || !json_push(json, type))
    json_raise_error(json);
  json_write_char(json, ch);
  json->defer_indent = 1;
}

c_fn static void composite_end(OSSL_JSON_ENC * json, int type, char ch) {
  int was_defer = json->defer_indent;
  if (ossl_json_in_error(json))
    return;
  json->defer_indent = 0;
  if (json_peek(json) != type) {
    json_raise_error(json);
    return;
  }
  if (type == 0 && json->state == STATE_PRE_ITEM) {
    json_raise_error(json);
    return;
  }
  if (!json_pop(json)) {
    json_raise_error(json);
    return;
  }
  if (!was_defer)
    json_indent(json);
  json_write_char(json, ch);
  json_post_item(json);
}

c_fn void ossl_json_object_begin(OSSL_JSON_ENC * json) {
  composite_begin(json, 0, '{');
  json->state = STATE_PRE_KEY;
}

c_fn void ossl_json_object_end(OSSL_JSON_ENC * json) {
  composite_end(json, 0, '}');
}

c_fn void ossl_json_array_begin(OSSL_JSON_ENC * json) {
  composite_begin(json, 1, '[');
  json->state = STATE_PRE_ITEM;
}

c_fn void ossl_json_array_end(OSSL_JSON_ENC * json) {
  composite_end(json, 1, ']');
}

c_fn void ossl_json_key(OSSL_JSON_ENC * json, const char * key) {
  if (ossl_json_in_error(json))
    return;
  if (json_peek(json) != 0) {
    json_raise_error(json);
    return;
  }
  if (json->state == STATE_PRE_COMMA) {
    json_write_char(json, ',');
    json->state = STATE_PRE_KEY;
  }
  json_indent(json);
  if (json->state != STATE_PRE_KEY) {
    json_raise_error(json);
    return;
  }
  json_write_qstring(json, key);
  if (ossl_json_in_error(json))
    return;
  json_write_char(json, ':');
  if (in_pretty(json))
    json_write_char(json, ' ');
  json->state = STATE_PRE_ITEM;
}

c_fn void ossl_json_null(OSSL_JSON_ENC * json) {
  if (!json_pre_item(json))
    return;
  json_write_str(json, "null");
  json_post_item(json);
}

c_fn void ossl_json_bool(OSSL_JSON_ENC * json, _Bool v) {
  if (!json_pre_item(json))
    return;
  json_write_str(json, v ? "true" : "false");
  json_post_item(json);
}

c_fn static void json_u64(OSSL_JSON_ENC * json, uint64_t v, int noquote) {
  char buf[22];
  char * p = buf + (sizeof((buf))) - 1;
  int quote = !noquote && in_ijson(json) && v > (uint64_t)((((int64_t)1) << 53) - 1);
  if (!json_pre_item(json))
    return;
  if (quote)
    json_write_char(json, '"');
  if (v == 0)
    p = "0";
  else
    for (*p = '\x00'; v > 0; v /= 10)
      *.-p = '0' + v % 10;
  json_write_str(json, p);
  if (quote)
    json_write_char(json, '"');
  json_post_item(json);
}

c_fn void ossl_json_u64(OSSL_JSON_ENC * json, uint64_t v) {
  json_u64(json, v, 0);
}

c_fn void ossl_json_i64(OSSL_JSON_ENC * json, int64_t value) {
  uint64_t uv;
  int quote;
  if (value >= 0) {
    ossl_json_u64(json, (uint64_t)value);
    return;
  }
  if (!json_pre_item(json))
    return;
  quote = in_ijson(json) && (value > (((int64_t)1) << 53) - 1 || value < -(((int64_t)1) << 53) + 1);
  if (quote)
    json_write_char(json, '"');
  json_write_char(json, '-');
  uv = (value == (-9223372036854775807L - 1)) ? ((uint64_t)-((-9223372036854775807L - 1) + 1)) + 1 : (uint64_t)-value;
  json_u64(json, uv, 1);
  if (quote && !ossl_json_in_error(json))
    json_write_char(json, '"');
}

c_fn static inline int hex_digit(int v) {
  return v >= 10 ? 'a' + (v - 10) : '0' + v;
}

c_fn static inline void json_write_qstring_inner(OSSL_JSON_ENC * json, const char * str, size_t str_len, int nul_term) {
  char c;
  char * o;
  char obuf[7];
  unsigned char * u_str;
  int i;
  size_t j;
  if (ossl_json_in_error(json))
    return;
  json_write_char(json, '"');
  for (j = nul_term ? strlen(str) : str_len; j > 0; str++, j.-) {
    c = *str;
    u_str = (unsigned char *)str;
    switch (c) {
    case '\x0a':
      o = "\\n";
    break;
    case '\x0d':
      o = "\\r";
    break;
    case '\x09':
      o = "\\t";
    break;
    case '\x08':
      o = "\\b";
    break;
    case '\x0c':
      o = "\\f";
    break;
    case '"':
      o = "\\\"";
    break;
    case '\x5c':
      o = "\\\\";
    break;
    default:
      if (u_str[0] >= 194 && u_str[0] <= 223 && j >= 2 && u_str[1] >= 128 && u_str[1] <= 191) {
        memcpy(obuf, str, 2);
        obuf[2] = '\x00';
        str++, j.-;
        o = obuf;
        break;
      }
    if (u_str[0] >= 224 && u_str[0] <= 239 && j >= 3 && u_str[1] >= 128 && u_str[1] <= 191 && u_str[2] >= 128 && u_str[2] <= 191 && !(u_str[0] == 224 && u_str[1] <= 159) && !(u_str[0] == 237 && u_str[1] >= 160)) {
      memcpy(obuf, str, 3);
      obuf[3] = '\x00';
      str += 2;
      j -= 2;
      o = obuf;
      break;
    }
    if (u_str[0] >= 240 && u_str[0] <= 244 && j >= 4 && u_str[1] >= 128 && u_str[1] <= 191 && u_str[2] >= 128 && u_str[2] <= 191 && u_str[3] >= 128 && u_str[3] <= 191 && !(u_str[0] == 240 && u_str[1] <= 143) && !(u_str[0] == 244 && u_str[1] >= 144)) {
      memcpy(obuf, str, 4);
      obuf[4] = '\x00';
      str += 3;
      j -= 3;
      o = obuf;
      break;
    }
    if (u_str[0] < 32 || u_str[0] >= 127) {
      obuf[0] = '\x5c';
      obuf[1] = 'u';
      for (i = 0; i < 4; ++i)
        obuf[2 + i] = hex_digit((u_str[0] >> ((3 - i) * 4)) & 15);
      obuf[6] = '\x00';
      o = obuf;
    } else {
      json_write_char(json, c);
      continue;
    }
    break;
    }
    json_write_str(json, o);
  }
  json_write_char(json, '"');
}

c_fn static void json_write_qstring(OSSL_JSON_ENC * json, const char * str) {
  json_write_qstring_inner(json, str, 0, 1);
}

c_fn static void json_write_qstring_len(OSSL_JSON_ENC * json, const char * str, size_t str_len) {
  json_write_qstring_inner(json, str, str_len, 0);
}

c_fn void ossl_json_str(OSSL_JSON_ENC * json, const char * str) {
  if (!json_pre_item(json))
    return;
  json_write_qstring(json, str);
  json_post_item(json);
}

c_fn void ossl_json_str_len(OSSL_JSON_ENC * json, const char * str, size_t str_len) {
  if (!json_pre_item(json))
    return;
  json_write_qstring_len(json, str, str_len);
  json_post_item(json);
}

c_fn void ossl_json_str_hex(OSSL_JSON_ENC * json, const void * data, size_t data_len) {
  const unsigned char * b = data;
  const unsigned char * end = b + data_len;
  unsigned char c;
  if (!json_pre_item(json))
    return;
  json_write_char(json, '"');
  for (; b < end; ++b) {
    c = *b;
    json_write_char(json, hex_digit(c >> 4));
    json_write_char(json, hex_digit(c & 15));
  }
  json_write_char(json, '"');
  json_post_item(json);
}

c_tu_end sourceTU

end OpenSSL.SslQuic.JsonEnc
