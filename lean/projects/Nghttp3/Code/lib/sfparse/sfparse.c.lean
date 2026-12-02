import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Sfparse

open C99

c_tu_begin sfparseTU "lib/sfparse/sfparse.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_enum sfparse_type {
  SFPARSE_TYPE_BOOLEAN,
  SFPARSE_TYPE_INTEGER,
  SFPARSE_TYPE_DECIMAL,
  SFPARSE_TYPE_STRING,
  SFPARSE_TYPE_TOKEN,
  SFPARSE_TYPE_BYTESEQ,
  SFPARSE_TYPE_INNER_LIST,
  SFPARSE_TYPE_DATE,
  SFPARSE_TYPE_DISPSTRING
};

c_typedef enum sfparse_type sfparse_type;

c_struct sfparse_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct sfparse_vec sfparse_vec;

c_struct sfparse_decimal {
  int64_t numer;
  int64_t denom;
};

c_typedef struct sfparse_decimal sfparse_decimal;

c_struct sfparse_value {
  sfparse_type type;
  uint32_t flags;
  union {
    int boolean;
    int64_t integer;
    sfparse_decimal decimal;
    sfparse_vec vec;
  } ;
};

c_typedef struct sfparse_value sfparse_value;

c_struct sfparse_parser {
  const uint8_t * pos;
  const uint8_t * end;
  uint32_t state;
};

c_typedef struct sfparse_parser sfparse_parser;

c_proto void sfparse_parser_init(sfparse_parser * sfp, const uint8_t * data, size_t datalen);

c_proto int sfparse_parser_param(sfparse_parser * sfp, sfparse_vec * dest_key, sfparse_value * dest_value);

c_proto int sfparse_parser_dict(sfparse_parser * sfp, sfparse_vec * dest_key, sfparse_value * dest_value);

c_proto int sfparse_parser_list(sfparse_parser * sfp, sfparse_value * dest);

c_proto int sfparse_parser_item(sfparse_parser * sfp, sfparse_value * dest);

c_proto int sfparse_parser_inner_list(sfparse_parser * sfp, sfparse_value * dest);

c_proto void sfparse_unescape(sfparse_vec * dest, const sfparse_vec * src);

c_proto void sfparse_base64decode(sfparse_vec * dest, const sfparse_vec * src);

c_proto void sfparse_pctdecode(sfparse_vec * dest, const sfparse_vec * src);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void abort(void) __attribute__((nothrow, noreturn));"
c_proto extern void abort(void);

c_fn static int is_ws(uint8_t c) {
  switch (c) {
  case ' ':
  case '\x09':
    return 1;
  default:
    return 0;
  }
}

c_fn static int parser_eof(sfparse_parser * sfp) {
  return sfp->pos == sfp->end;
}

c_fn static void parser_discard_ows(sfparse_parser * sfp) {
  for (; !parser_eof(sfp) && is_ws(*sfp->pos); ++sfp->pos)
    ;
}

c_fn static void parser_discard_sp(sfparse_parser * sfp) {
  for (; !parser_eof(sfp) && *sfp->pos == ' '; ++sfp->pos)
    ;
}

c_fn static void parser_set_op_state(sfparse_parser * sfp, uint32_t op) {
  sfp->state &= ~3U;
  sfp->state |= op;
}

c_fn static void parser_unset_inner_list_state(sfparse_parser * sfp) {
  sfp->state &= ~4U;
}

c_global static const uint8_t key_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 2, 2, 0,
  (2), (2), (2), (2), (2), (2), (2), (2),
  (2), (2), 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1
};

c_fn static int parser_key(sfparse_parser * sfp, sfparse_vec * dest) {
  const uint8_t * base;
  if (key_tbl[*sfp->pos] != 1) {
    return -1;
  }
  base = sfp->pos++;
  for (; !parser_eof(sfp) && key_tbl[*sfp->pos]; ++sfp->pos)
    ;
  if (dest) {
    dest->base = (uint8_t *)base;
    dest->len = (size_t)(sfp->pos - dest->base);
  }
  return 0;
}

c_global static const uint8_t number_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1)
};

c_fn static int parser_number(sfparse_parser * sfp, sfparse_value * dest) {
  int sign = 1;
  int64_t value = 0;
  size_t len = 0;
  size_t fpos = 0;
  if (*sfp->pos == '-') {
    ++sfp->pos;
    if (parser_eof(sfp)) {
      return -1;
    }
    sign = -1;
  }
  ((void)(sizeof(((!parser_eof(sfp)) ? 1 : 0))), __c_stmt_expr({ if (!parser_eof(sfp)) { } else __assert_fail("!parser_eof(sfp)", __FILE__, 245, __PRETTY_FUNCTION__); }));
  for (; !parser_eof(sfp) && number_tbl[*sfp->pos]; ++sfp->pos) {
    if (++len > 15) {
      return -1;
    }
    value *= 10;
    value += *sfp->pos - '0';
  }
  if (len == 0) {
    return -1;
  }
  if (parser_eof(sfp) || *sfp->pos != '.') {
    if (dest) {
      dest->type = SFPARSE_TYPE_INTEGER;
      dest->flags = 0U;
      dest->integer = value * sign;
    }
    return 0;
  }
  if (len > 12) {
    return -1;
  }
  fpos = len;
  ++sfp->pos;
  for (; !parser_eof(sfp) && number_tbl[*sfp->pos]; ++sfp->pos) {
    if (++len > 15) {
      return -1;
    }
    value *= 10;
    value += *sfp->pos - '0';
  }
  if (fpos == len || len - fpos > 3) {
    return -1;
  }
  if (dest) {
    dest->type = SFPARSE_TYPE_DECIMAL;
    dest->flags = 0U;
    dest->decimal.numer = value * sign;
    switch (len - fpos) {
    case 1:
      dest->decimal.denom = 10;
    break;
    case 2:
      dest->decimal.denom = 100;
    break;
    case 3:
      dest->decimal.denom = 1000;
    break;
    }
  }
  return 0;
}

c_fn static int parser_date(sfparse_parser * sfp, sfparse_value * dest) {
  int rv;
  sfparse_value val;
  ((void)(sizeof((('@' == *sfp->pos) ? 1 : 0))), __c_stmt_expr({ if ('@' == *sfp->pos) { } else __assert_fail("'@' == *sfp->pos", __FILE__, 322, __PRETTY_FUNCTION__); }));
  ++sfp->pos;
  if (parser_eof(sfp)) {
    return -1;
  }
  rv = parser_number(sfp, &val);
  if (rv != 0) {
    return rv;
  }
  if (val.type != SFPARSE_TYPE_INTEGER) {
    return -1;
  }
  if (dest) {
    *dest = val;
    dest->type = SFPARSE_TYPE_DATE;
  }
  return 0;
}

c_global static const uint8_t string_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 3, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), 1, 1, 1, 1, 1, 1,
  1, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 1, 2, 1, 1, 1,
  1, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 1, 1, 1, 1
};

c_fn static int parser_string(sfparse_parser * sfp, sfparse_value * dest) {
  const uint8_t * base;
  uint32_t flags = 0U;
  ((void)(sizeof((('"' == *sfp->pos) ? 1 : 0))), __c_stmt_expr({ if ('"' == *sfp->pos) { } else __assert_fail("'\"' == *sfp->pos", __FILE__, 391, __PRETTY_FUNCTION__); }));
  base = ++sfp->pos;
  for (; !parser_eof(sfp); ++sfp->pos) {
    switch (string_tbl[*sfp->pos]) {
    case 0:
      return -1;
    case 1:
      break;
    case 2:
      ++sfp->pos;
    if (parser_eof(sfp)) {
      return -1;
    }
    switch (*sfp->pos) {
    case '"':
    case '\x5c':
      flags = 1U;
    break;
    default:
      return -1;
    }
    break;
    case 3:
      goto fin;
    }
  }
  return -1;
  fin:
  if (dest) {
    dest->type = SFPARSE_TYPE_STRING;
    dest->flags = flags;
    dest->vec.len = (size_t)(sfp->pos - base);
    dest->vec.base = dest->vec.len == 0 ? ((void *)0) : (uint8_t *)base;
  }
  ++sfp->pos;
  return 0;
}

c_global static const uint8_t token_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 1, 1, 1, 1,
  0, 0, 1, 1, 0, 1, 1, 1,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), 1, 0, 0, 0, 0, 0,
  0, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 0, 0, 0, 1, 1,
  1, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 0, 1, 0, 1
};

c_fn static int parser_token(sfparse_parser * sfp, sfparse_value * dest) {
  const uint8_t * base;
  base = sfp->pos++;
  for (; !parser_eof(sfp) && token_tbl[*sfp->pos]; ++sfp->pos)
    ;
  if (dest) {
    dest->type = SFPARSE_TYPE_TOKEN;
    dest->flags = 0U;
    dest->vec.base = (uint8_t *)base;
    dest->vec.len = (size_t)(sfp->pos - base);
  }
  return 0;
}

c_global static const uint8_t byteseq_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), 3, 0, 0, 2, 0, 0,
  0, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 0, 0, 0, 0, 0,
  0, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1)
};

c_fn static int parser_byteseq(sfparse_parser * sfp, sfparse_value * dest) {
  const uint8_t * base;
  ((void)(sizeof(((':' == *sfp->pos) ? 1 : 0))), __c_stmt_expr({ if (':' == *sfp->pos) { } else __assert_fail("':' == *sfp->pos", __FILE__, 619, __PRETTY_FUNCTION__); }));
  base = ++sfp->pos;
  for (; !parser_eof(sfp); ++sfp->pos) {
    switch (byteseq_tbl[*sfp->pos]) {
    case 0:
      return -1;
    case 1:
      continue;
    case 2:
      switch ((sfp->pos - base) & 3) {
      case 0:
      case 1:
        return -1;
      case 2:
        ++sfp->pos;
      if (parser_eof(sfp)) {
        return -1;
      }
      if (*sfp->pos == '=') {
        ++sfp->pos;
      }
      break;
      case 3:
        ++sfp->pos;
      break;
      }
    if (parser_eof(sfp) || *sfp->pos != ':') {
      return -1;
    }
    goto fin;
    case 3:
      if (((sfp->pos - base) & 3) == 1) {
        return -1;
      }
    goto fin;
    }
  }
  return -1;
  fin:
  if (dest) {
    dest->type = SFPARSE_TYPE_BYTESEQ;
    dest->flags = 0U;
    dest->vec.len = (size_t)(sfp->pos - base);
    dest->vec.base = dest->vec.len == 0 ? ((void *)0) : (uint8_t *)base;
  }
  ++sfp->pos;
  return 0;
}

c_fn static int parser_boolean(sfparse_parser * sfp, sfparse_value * dest) {
  int b;
  ((void)(sizeof((('?' == *sfp->pos) ? 1 : 0))), __c_stmt_expr({ if ('?' == *sfp->pos) { } else __assert_fail("'?' == *sfp->pos", __FILE__, 692, __PRETTY_FUNCTION__); }));
  ++sfp->pos;
  if (parser_eof(sfp)) {
    return -1;
  }
  switch (*sfp->pos) {
  case '0':
    b = 0;
  break;
  case '1':
    b = 1;
  break;
  default:
    return -1;
  }
  ++sfp->pos;
  if (dest) {
    dest->type = SFPARSE_TYPE_BOOLEAN;
    dest->flags = 0U;
    dest->boolean = b;
  }
  return 0;
}

c_global static const uint8_t pct_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, (2), (2), (2), (2), (2), (2)
};

c_fn static int pctdecode(uint8_t * pc, const uint8_t * * ppos) {
  uint8_t c;
  uint8_t b = **ppos;
  switch (pct_tbl[b]) {
  case 0:
    return -1;
  case 1:
    c = (uint8_t)((b - '0') << 4);
  break;
  case 2:
    c = (uint8_t)((b - 'a' + 10) << 4);
  break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 744, __PRETTY_FUNCTION__); }));
  abort();
  }
  b = *++*ppos;
  switch (pct_tbl[b]) {
  case 0:
    return -1;
  case 1:
    c |= (uint8_t)(b - '0');
  break;
  case 2:
    c |= (uint8_t)(b - 'a' + 10);
  break;
  }
  *pc = c;
  ++*ppos;
  return 0;
}

c_global static const uint8_t utf8d[364] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  8, 8, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  10, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 4, 3, 3,
  11, 6, 6, 6, 5, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8,
  0, 12, 24, 36, 60, 96, 84, 12,
  12, 12, 48, 72, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12,
  12, 0, 12, 12, 12, 12, 12, 0,
  12, 0, 12, 12, 12, 24, 12, 12,
  12, 12, 12, 24, 12, 24, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 24,
  12, 12, 12, 12, 12, 24, 12, 12,
  12, 12, 12, 12, 12, 24, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 36,
  12, 36, 12, 12, 12, 36, 12, 12,
  12, 12, 12, 36, 12, 36, 12, 12,
  12, 36, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12
};

c_fn static void utf8_decode(uint32_t * state, uint8_t byte) {
  *state = utf8d[256 + *state + utf8d[byte]];
}

c_global static const uint8_t dispstring_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 3, 1, 1, 2, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), 1, 1, 1, 1, 1, 1,
  1, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 1, 1, 1, 1, 1,
  1, (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), (1), (1), (1), (1), (1),
  (1), (1), (1), 1, 1, 1, 1
};

c_fn static int parser_dispstring(sfparse_parser * sfp, sfparse_value * dest) {
  const uint8_t * base;
  uint8_t c;
  uint32_t utf8state = 0;
  ((void)(sizeof((('%' == *sfp->pos) ? 1 : 0))), __c_stmt_expr({ if ('%' == *sfp->pos) { } else __assert_fail("'%' == *sfp->pos", __FILE__, 844, __PRETTY_FUNCTION__); }));
  ++sfp->pos;
  if (parser_eof(sfp) || *sfp->pos != '"') {
    return -1;
  }
  base = ++sfp->pos;
  for (; !parser_eof(sfp); ) {
    switch (dispstring_tbl[*sfp->pos]) {
    case 0:
      return -1;
    case 1:
      ++sfp->pos;
    break;
    case 2:
      for (; ; ) {
        ++sfp->pos;
        if (sfp->pos + 2 > sfp->end || pctdecode(&c, &sfp->pos) != 0) {
          return -1;
        }
        utf8_decode(&utf8state, c);
        if (utf8state == 0) {
          if (sfp->pos != sfp->end && *sfp->pos == '%') {
            continue;
          }
          break;
        }
        if (utf8state == 12 || sfp->pos + 1 > sfp->end || *sfp->pos != '%') {
          return -1;
        }
      }
    break;
    case 3:
      ((void)(sizeof(((utf8state == 0) ? 1 : 0))), __c_stmt_expr({ if (utf8state == 0) { } else __assert_fail("utf8state == UTF8_ACCEPT", __FILE__, 887, __PRETTY_FUNCTION__); }));
    if (dest) {
      dest->type = SFPARSE_TYPE_DISPSTRING;
      dest->flags = 0U;
      dest->vec.len = (size_t)(sfp->pos - base);
      dest->vec.base = dest->vec.len == 0 ? ((void *)0) : (uint8_t *)base;
    }
    ++sfp->pos;
    return 0;
    }
  }
  return -1;
}

c_global static const uint8_t bare_item_tbl[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 7, 0, 0,
  0, 0, 6, 0, 0, 2, 0, 0,
  (2), (2), (2), (2), (2), (2), (2), (2),
  (2), (2), 4, 0, 0, 0, 0, 5,
  3, (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6), 0, 0, 0, 0, 0,
  0, (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6), (6), (6), (6), (6), (6),
  (6), (6), (6)
};

c_fn static int parser_bare_item(sfparse_parser * sfp, sfparse_value * dest) {
  switch (bare_item_tbl[*sfp->pos]) {
  case 0:
    return -1;
  case 1:
    return parser_string(sfp, dest);
  case 2:
    return parser_number(sfp, dest);
  case 3:
    return parser_date(sfp, dest);
  case 4:
    return parser_byteseq(sfp, dest);
  case 5:
    return parser_boolean(sfp, dest);
  case 6:
    return parser_token(sfp, dest);
  case 7:
    return parser_dispstring(sfp, dest);
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 929, __PRETTY_FUNCTION__); }));
  abort();
  }
}

c_proto static int parser_skip_inner_list(sfparse_parser * sfp);

c_fn int sfparse_parser_param(sfparse_parser * sfp, sfparse_vec * dest_key, sfparse_value * dest_value) {
  int rv;
  switch (sfp->state & 3U) {
  case 0U:
    rv = parser_skip_inner_list(sfp);
  if (rv != 0) {
    return rv;
  }
  case 1U:
    parser_set_op_state(sfp, 2U);
  break;
  case 2U:
    break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 955, __PRETTY_FUNCTION__); }));
  abort();
  }
  if (parser_eof(sfp) || *sfp->pos != ';') {
    parser_set_op_state(sfp, 3U);
    return -2;
  }
  ++sfp->pos;
  parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -1;
  }
  rv = parser_key(sfp, dest_key);
  if (rv != 0) {
    return rv;
  }
  if (parser_eof(sfp) || *sfp->pos != '=') {
    if (dest_value) {
      dest_value->type = SFPARSE_TYPE_BOOLEAN;
      dest_value->flags = 0U;
      dest_value->boolean = 1;
    }
    return 0;
  }
  ++sfp->pos;
  if (parser_eof(sfp)) {
    return -1;
  }
  return parser_bare_item(sfp, dest_value);
}

c_fn static int parser_skip_params(sfparse_parser * sfp) {
  int rv;
  for (; ; ) {
    rv = sfparse_parser_param(sfp, ((void *)0), ((void *)0));
    switch (rv) {
    case 0:
      break;
    case -2:
      return 0;
    case -1:
      return rv;
    default:
      ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1009, __PRETTY_FUNCTION__); }));
    abort();
    }
  }
}

c_fn int sfparse_parser_inner_list(sfparse_parser * sfp, sfparse_value * dest) {
  int rv;
  switch (sfp->state & 3U) {
  case 0U:
    parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -1;
  }
  break;
  case 1U:
    rv = parser_skip_params(sfp);
  if (rv != 0) {
    return rv;
  }
  case 3U:
    if (parser_eof(sfp)) {
      return -1;
    }
  switch (*sfp->pos) {
  case ' ':
    parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -1;
  }
  break;
  case ')':
    break;
  default:
    return -1;
  }
  break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1058, __PRETTY_FUNCTION__); }));
  abort();
  }
  if (*sfp->pos == ')') {
    ++sfp->pos;
    parser_unset_inner_list_state(sfp);
    parser_set_op_state(sfp, 1U);
    return -2;
  }
  rv = parser_bare_item(sfp, dest);
  if (rv != 0) {
    return rv;
  }
  parser_set_op_state(sfp, 1U);
  return 0;
}

c_fn static int parser_skip_inner_list(sfparse_parser * sfp) {
  int rv;
  for (; ; ) {
    rv = sfparse_parser_inner_list(sfp, ((void *)0));
    switch (rv) {
    case 0:
      break;
    case -2:
      return 0;
    case -1:
      return rv;
    default:
      ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1094, __PRETTY_FUNCTION__); }));
    abort();
    }
  }
}

c_fn static int parser_next_key_or_item(sfparse_parser * sfp) {
  parser_discard_ows(sfp);
  if (parser_eof(sfp)) {
    return -2;
  }
  if (*sfp->pos != ',') {
    return -1;
  }
  ++sfp->pos;
  parser_discard_ows(sfp);
  if (parser_eof(sfp)) {
    return -1;
  }
  return 0;
}

c_fn static int parser_dict_value(sfparse_parser * sfp, sfparse_value * dest) {
  int rv;
  if (parser_eof(sfp) || *(sfp->pos) != '=') {
    if (dest) {
      dest->type = SFPARSE_TYPE_BOOLEAN;
      dest->flags = 0U;
      dest->boolean = 1;
    }
    sfp->state = (8U | 1U);
    return 0;
  }
  ++sfp->pos;
  if (parser_eof(sfp)) {
    return -1;
  }
  if (*sfp->pos == '(') {
    if (dest) {
      dest->type = SFPARSE_TYPE_INNER_LIST;
      dest->flags = 0U;
    }
    ++sfp->pos;
    sfp->state = (8U | 4U | 0U);
    return 0;
  }
  rv = parser_bare_item(sfp, dest);
  if (rv != 0) {
    return rv;
  }
  sfp->state = (8U | 1U);
  return 0;
}

c_fn int sfparse_parser_dict(sfparse_parser * sfp, sfparse_vec * dest_key, sfparse_value * dest_value) {
  int rv;
  switch (sfp->state) {
  case (8U | 4U | 0U):
    rv = parser_skip_inner_list(sfp);
  if (rv != 0) {
    return rv;
  }
  case (8U | 1U):
    rv = parser_skip_params(sfp);
  if (rv != 0) {
    return rv;
  }
  case (8U | 3U):
    rv = parser_next_key_or_item(sfp);
  if (rv != 0) {
    return rv;
  }
  break;
  case 0U:
    parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -2;
  }
  break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1201, __PRETTY_FUNCTION__); }));
  abort();
  }
  rv = parser_key(sfp, dest_key);
  if (rv != 0) {
    return rv;
  }
  return parser_dict_value(sfp, dest_value);
}

c_fn int sfparse_parser_list(sfparse_parser * sfp, sfparse_value * dest) {
  int rv;
  switch (sfp->state) {
  case (16U | 4U | 0U):
    rv = parser_skip_inner_list(sfp);
  if (rv != 0) {
    return rv;
  }
  case (16U | 1U):
    rv = parser_skip_params(sfp);
  if (rv != 0) {
    return rv;
  }
  case (16U | 3U):
    rv = parser_next_key_or_item(sfp);
  if (rv != 0) {
    return rv;
  }
  break;
  case 0U:
    parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -2;
  }
  break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1247, __PRETTY_FUNCTION__); }));
  abort();
  }
  if (*sfp->pos == '(') {
    if (dest) {
      dest->type = SFPARSE_TYPE_INNER_LIST;
      dest->flags = 0U;
    }
    ++sfp->pos;
    sfp->state = (16U | 4U | 0U);
    return 0;
  }
  rv = parser_bare_item(sfp, dest);
  if (rv != 0) {
    return rv;
  }
  sfp->state = (16U | 1U);
  return 0;
}

c_fn int sfparse_parser_item(sfparse_parser * sfp, sfparse_value * dest) {
  int rv;
  switch (sfp->state) {
  case 0U:
    parser_discard_sp(sfp);
  if (parser_eof(sfp)) {
    return -1;
  }
  break;
  case (24U | 4U | 0U):
    rv = parser_skip_inner_list(sfp);
  if (rv != 0) {
    return rv;
  }
  case (24U | 1U):
    rv = parser_skip_params(sfp);
  if (rv != 0) {
    return rv;
  }
  case (24U | 3U):
    parser_discard_sp(sfp);
  if (!parser_eof(sfp)) {
    return -1;
  }
  return -2;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1309, __PRETTY_FUNCTION__); }));
  abort();
  }
  if (*sfp->pos == '(') {
    if (dest) {
      dest->type = SFPARSE_TYPE_INNER_LIST;
      dest->flags = 0U;
    }
    ++sfp->pos;
    sfp->state = (24U | 4U | 0U);
    return 0;
  }
  rv = parser_bare_item(sfp, dest);
  if (rv != 0) {
    return rv;
  }
  sfp->state = (24U | 1U);
  return 0;
}

c_fn void sfparse_parser_init(sfparse_parser * sfp, const uint8_t * data, size_t datalen) {
  if (datalen == 0) {
    sfp->pos = sfp->end = ((void *)0);
  } else {
    sfp->pos = data;
    sfp->end = data + datalen;
  }
  sfp->state = 0U;
}

c_fn void sfparse_unescape(sfparse_vec * dest, const sfparse_vec * src) {
  const uint8_t * p;
  const uint8_t * q;
  uint8_t * o;
  size_t len;
  size_t slen;
  if (src->len == 0) {
    dest->len = 0;
    return;
  }
  o = dest->base;
  p = src->base;
  len = src->len;
  for (; ; ) {
    q = memchr(p, '\x5c', len);
    if (q == ((void *)0)) {
      memcpy(o, p, len);
      o += len;
      dest->len = (size_t)(o - dest->base);
      return;
    }
    slen = (size_t)(q - p);
    memcpy(o, p, slen);
    o += slen;
    p = q + 1;
    *o++ = *p++;
    len -= slen + 2;
  }
}

c_fn void sfparse_base64decode(sfparse_vec * dest, const sfparse_vec * src) {
  static const int index_tbl[256] = {
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 62, -1, -1, -1, 63,
    52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, -1, -1, -1, -1, -1, -1,
    -1, 0, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, -1, -1, -1, -1, -1,
    -1, 26, 27, 28, 29, 30, 31, 32,
    33, 34, 35, 36, 37, 38, 39, 40,
    41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  };
  uint8_t * o;
  const uint8_t * p;
  const uint8_t * end;
  uint32_t n;
  size_t i;
  size_t left;
  int idx;
  if (src->len == 0) {
    dest->len = 0;
    return;
  }
  o = dest->base;
  p = src->base;
  left = src->len & 3;
  if (left == 0 && src->base[src->len - 1] == '=') {
    left = 4;
  }
  end = src->base + src->len - left;
  for (; p != end; ) {
    n = 0;
    for (i = 1; i <= 4; ++i, ++p) {
      idx = index_tbl[*p];
      ((void)(sizeof(((idx != -1) ? 1 : 0))), __c_stmt_expr({ if (idx != -1) { } else __assert_fail("idx != -1", __FILE__, 1426, __PRETTY_FUNCTION__); }));
      n += (uint32_t)(idx << (24 - i * 6));
    }
    *o++ = (uint8_t)(n >> 16);
    *o++ = (n >> 8) & 255U;
    *o++ = n & 255U;
  }
  switch (left) {
  case 0:
    goto fin;
  case 1:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1440, __PRETTY_FUNCTION__); }));
  abort();
  case 3:
    if (src->base[src->len - 1] == '=') {
      left = 2;
    }
  break;
  case 4:
    ((void)(sizeof((('=' == src->base[src->len - 1]) ? 1 : 0))), __c_stmt_expr({ if ('=' == src->base[src->len - 1]) { } else __assert_fail("'=' == src->base[src->len - 1]", __FILE__, 1449, __PRETTY_FUNCTION__); }));
  if (src->base[src->len - 2] == '=') {
    left = 2;
  } else {
    left = 3;
  }
  break;
  }
  switch (left) {
  case 2:
    *o = (uint8_t)(index_tbl[*p++] << 2);
  *o++ |= (uint8_t)(index_tbl[*p++] >> 4);
  break;
  case 3:
    n = (uint32_t)(index_tbl[*p++] << 10);
  n += (uint32_t)(index_tbl[*p++] << 4);
  n += (uint32_t)(index_tbl[*p++] >> 2);
  *o++ = (n >> 8) & 255U;
  *o++ = n & 255U;
  break;
  }
  fin:
  dest->len = (size_t)(o - dest->base);
}

c_fn void sfparse_pctdecode(sfparse_vec * dest, const sfparse_vec * src) {
  const uint8_t * p;
  const uint8_t * q;
  uint8_t * o;
  size_t len;
  size_t slen;
  if (src->len == 0) {
    dest->len = 0;
    return;
  }
  o = dest->base;
  p = src->base;
  len = src->len;
  for (; ; ) {
    q = memchr(p, '%', len);
    if (q == ((void *)0)) {
      memcpy(o, p, len);
      o += len;
      dest->len = (size_t)(o - dest->base);
      return;
    }
    slen = (size_t)(q - p);
    memcpy(o, p, slen);
    o += slen;
    p = q + 1;
    pctdecode(o++, &p);
    len -= slen + 3;
  }
}

c_tu_end sfparseTU

end Nghttp3.Lib.Sfparse
