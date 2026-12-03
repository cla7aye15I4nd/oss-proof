import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblunicode.Ure

open C99

c_tu_begin sourceTU "libraries/liblunicode/ure/ure.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_typedef unsigned long ucs4_t;

c_typedef unsigned short ucs2_t;

c_fwd struct _ure_buffer_t;

c_typedef struct _ure_buffer_t * ure_buffer_t;

c_fwd struct _ure_dfa_t;

c_typedef struct _ure_dfa_t * ure_dfa_t;

c_proto extern ure_buffer_t ure_buffer_create(void);

c_proto extern void ure_buffer_free(ure_buffer_t buf);

c_proto extern ure_dfa_t ure_compile(ucs2_t * re, unsigned long relen, int casefold, ure_buffer_t buf);

c_proto extern void ure_dfa_free(ure_dfa_t dfa);

c_proto extern void ure_write_dfa(ure_dfa_t dfa, FILE * out);

c_proto extern int ure_exec(ure_dfa_t dfa, int flags, ucs2_t * text, unsigned long textlen, unsigned long * match_start, unsigned long * match_end);

c_proto extern ucs4_t _ure_tolower(ucs4_t c);

c_proto extern int _ure_matches_properties(unsigned long props, ucs4_t c);

c_global static unsigned long cclass_flags[33] = {
  0, 1, 2, 4, 8, 16, 32, 64,
  128, 256, 512, 1024, 2048, 4096, 8192, 16384,
  32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304,
  8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824,
  2147483648U
};

c_typedef struct {
  ucs4_t min_code;
  ucs4_t max_code;
} _ure_range_t;

c_typedef struct {
  _ure_range_t * ranges;
  ucs2_t ranges_used;
  ucs2_t ranges_size;
} _ure_ccl_t;

c_typedef union {
  ucs4_t chr;
  _ure_ccl_t ccl;
} _ure_sym_t;

c_typedef struct {
  ucs2_t reg;
  ucs2_t onstack;
  ucs2_t type;
  ucs2_t lhs;
  ucs2_t rhs;
} _ure_elt_t;

c_typedef struct {
  ucs2_t * slist;
  ucs2_t slist_size;
  ucs2_t slist_used;
} _ure_stlist_t;

c_typedef struct {
  ucs2_t id;
  ucs2_t type;
  unsigned long mods;
  unsigned long props;
  _ure_sym_t sym;
  _ure_stlist_t states;
} _ure_symtab_t;

c_typedef struct {
  ucs2_t id;
  ucs2_t accepting;
  ucs2_t pad;
  _ure_stlist_t st;
  _ure_elt_t * trans;
  ucs2_t trans_size;
  ucs2_t trans_used;
} _ure_state_t;

c_typedef struct {
  _ure_state_t * states;
  ucs2_t states_size;
  ucs2_t states_used;
} _ure_statetable_t;

c_typedef struct {
  ucs2_t l;
  ucs2_t r;
} _ure_equiv_t;

c_struct _ure_buffer_t {
  int reducing;
  int error;
  unsigned long flags;
  _ure_stlist_t stack;
  _ure_symtab_t * symtab;
  ucs2_t symtab_size;
  ucs2_t symtab_used;
  _ure_elt_t * expr;
  ucs2_t expr_used;
  ucs2_t expr_size;
  _ure_statetable_t states;
  _ure_equiv_t * equiv;
  ucs2_t equiv_used;
  ucs2_t equiv_size;
};

c_typedef struct _ure_buffer_t _ure_buffer_t;

c_typedef struct {
  ucs2_t symbol;
  ucs2_t next_state;
} _ure_trans_t;

c_typedef struct {
  ucs2_t accepting;
  ucs2_t ntrans;
  _ure_trans_t * trans;
} _ure_dstate_t;

c_struct _ure_dfa_t {
  unsigned long flags;
  _ure_symtab_t * syms;
  ucs2_t nsyms;
  _ure_dstate_t * states;
  ucs2_t nstates;
  _ure_trans_t * trans;
  ucs2_t ntrans;
};

c_typedef struct _ure_dfa_t _ure_dfa_t;

c_fn static void _ure_memmove(char * dest, char * src, unsigned long bytes) {
  long i;
  long j;
  i = (long)bytes;
  j = i & 7;
  i = (i + 7) >> 3;
  if (src < dest) {
    src += bytes;
    dest += bytes;
    switch (j) {
    case 0:
      do {
        *.-dest = *.-src;
        case 7:
          *.-dest = *.-src;
        case 6:
          *.-dest = *.-src;
        case 5:
          *.-dest = *.-src;
        case 4:
          *.-dest = *.-src;
        case 3:
          *.-dest = *.-src;
        case 2:
          *.-dest = *.-src;
        case 1:
          *.-dest = *.-src;
      } while (.-i > 0);
    }
  } else
    if (src > dest) {
      switch (j) {
      case 0:
        do {
          *dest++ = *src++;
          case 7:
            *dest++ = *src++;
          case 6:
            *dest++ = *src++;
          case 5:
            *dest++ = *src++;
          case 4:
            *dest++ = *src++;
          case 3:
            *dest++ = *src++;
          case 2:
            *dest++ = *src++;
          case 1:
            *dest++ = *src++;
        } while (.-i > 0);
      }
    }
}

c_fn static void _ure_push(ucs2_t v, _ure_buffer_t * b) {
  _ure_stlist_t * s;
  if (b == 0)
    return;
  if (b->reducing != 0 && (v >= b->expr_used || b->expr[v].onstack != 0))
    return;
  s = &b->stack;
  if (s->slist_used == s->slist_size) {
    if (s->slist_size == 0)
      s->slist = (ucs2_t *)malloc((sizeof(ucs2_t)) << 3);
    else
      s->slist = (ucs2_t *)realloc((char *)s->slist, (sizeof(ucs2_t)) * (s->slist_size + 8));
    s->slist_size += 8;
  }
  s->slist[s->slist_used++] = v;
  if (b->reducing != 0)
    b->expr[v].onstack = 1;
}

c_fn static ucs2_t _ure_peek(_ure_buffer_t * b) {
  if (b == 0 || b->stack.slist_used == 0)
    return 65535;
  return b->stack.slist[b->stack.slist_used - 1];
}

c_fn static ucs2_t _ure_pop(_ure_buffer_t * b) {
  ucs2_t v;
  if (b == 0 || b->stack.slist_used == 0)
    return 65535;
  v = b->stack.slist[.-b->stack.slist_used];
  if (b->reducing)
    b->expr[v].onstack = 0;
  return v;
}

c_fn static unsigned long _ure_prop_list(ucs2_t * pp, unsigned long limit, unsigned long * mask, _ure_buffer_t * b) {
  unsigned long n;
  unsigned long m;
  ucs2_t * sp;
  ucs2_t * ep;
  sp = pp;
  ep = sp + limit;
  for (m = n = 0; b->error == 0 && sp < ep; sp++) {
    if (*sp == ',') {
      m |= cclass_flags[n];
      n = 0;
    } else
      if (*sp >= '0' && *sp <= '9')
        n = (n * 10) + (*sp - '0');
      else
        break;
    if (n > 32)
      b->error = -4;
  }
  if (b->error == 0 && n != 0)
    m |= cclass_flags[n];
  *mask = m;
  return sp - pp;
}

c_fn static unsigned long _ure_hex(ucs2_t * np, unsigned long limit, ucs4_t * n) {
  ucs2_t i;
  ucs2_t * sp;
  ucs2_t * ep;
  ucs4_t nn;
  sp = np;
  ep = sp + limit;
  for (nn = 0, i = 0; i < 4 && sp < ep; i++, sp++) {
    if (*sp >= '0' && *sp <= '9')
      nn = (nn << 4) + (*sp - '0');
    else
      if (*sp >= 'A' && *sp <= 'F')
        nn = (nn << 4) + ((*sp - 'A') + 10);
      else
        if (*sp >= 'a' && *sp <= 'f')
          nn = (nn << 4) + ((*sp - 'a') + 10);
        else
          break;
  }
  *n = nn;
  return sp - np;
}

c_fn static void _ure_add_range(_ure_ccl_t * ccl, _ure_range_t * r, _ure_buffer_t * b) {
  ucs2_t i;
  ucs4_t tmp;
  _ure_range_t * rp;
  if (b->flags & 1) {
    r->min_code = _ure_tolower(r->min_code);
    r->max_code = _ure_tolower(r->max_code);
  }
  if (r->min_code > r->max_code) {
    tmp = r->min_code;
    r->min_code = r->max_code;
    r->max_code = tmp;
  }
  for (i = 0, rp = ccl->ranges; i < ccl->ranges_used && r->min_code < rp->min_code; i++, rp++)
    ;
  if (i < ccl->ranges_used && r->min_code == rp->min_code && r->max_code == rp->max_code)
    return;
  if (ccl->ranges_used == ccl->ranges_size) {
    if (ccl->ranges_size == 0)
      ccl->ranges = (_ure_range_t *)malloc((sizeof(_ure_range_t)) << 3);
    else
      ccl->ranges = (_ure_range_t *)realloc((char *)ccl->ranges, (sizeof(_ure_range_t)) * (ccl->ranges_size + 8));
    ccl->ranges_size += 8;
  }
  rp = ccl->ranges + i;
  if (i < ccl->ranges_used)
    _ure_memmove((char *)(rp + 1), (char *)rp, (sizeof(_ure_range_t)) * (ccl->ranges_used - i));
  ccl->ranges_used++;
  rp->min_code = r->min_code;
  rp->max_code = r->max_code;
}

c_typedef void (*_ure_cclsetup_t)(_ure_symtab_t *, unsigned long, _ure_buffer_t *);

c_typedef struct {
  ucs2_t key;
  unsigned long len;
  unsigned long next;
  _ure_cclsetup_t func;
  unsigned long mask;
} _ure_trie_t;

c_fn static void _ure_ccl_setup(_ure_symtab_t * sym, unsigned long mask, _ure_buffer_t * b) {
  sym->props |= mask;
}

c_fn static void _ure_space_setup(_ure_symtab_t * sym, unsigned long mask, _ure_buffer_t * b) {
  _ure_range_t range;
  sym->props |= mask;
  range.min_code = range.max_code = '\x09';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = range.max_code = '\x0d';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = range.max_code = '\x0a';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = range.max_code = '\x0c';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = range.max_code = 65279;
  _ure_add_range(&sym->sym.ccl, &range, b);
}

c_fn static void _ure_xdigit_setup(_ure_symtab_t * sym, unsigned long mask, _ure_buffer_t * b) {
  _ure_range_t range;
  range.min_code = '0';
  range.max_code = '9';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = 'A';
  range.max_code = 'F';
  _ure_add_range(&sym->sym.ccl, &range, b);
  range.min_code = 'a';
  range.max_code = 'f';
  _ure_add_range(&sym->sym.ccl, &range, b);
}

c_global static _ure_trie_t cclass_trie[65] = {
  { 58, 1, 1, 0, 0 }, { 97, 9, 10, 0, 0 }, { 99, 8, 19, 0, 0 }, { 100, 7, 24, 0, 0 }, { 103, 6, 29, 0, 0 }, { 108, 5, 34, 0, 0 }, { 112, 4, 39, 0, 0 }, { 115, 3, 49, 0, 0 },
  { 117, 2, 54, 0, 0 }, { 120, 1, 59, 0, 0 }, { 108, 1, 11, 0, 0 }, { 110, 2, 13, 0, 0 }, { 112, 1, 16, 0, 0 }, { 117, 1, 14, 0, 0 }, { 109, 1, 15, 0, 0 }, { 58, 1, 16, _ure_ccl_setup, ((512 | 1024 | 8192 | 4096 | 2048 | 1 | 2) | 4) },
  { 104, 1, 17, 0, 0 }, { 97, 1, 18, 0, 0 }, { 58, 1, 19, _ure_ccl_setup, (512 | 1024 | 8192 | 4096 | 2048 | 1 | 2) }, { 110, 1, 20, 0, 0 }, { 116, 1, 21, 0, 0 }, { 114, 1, 22, 0, 0 }, { 108, 1, 23, 0, 0 }, { 58, 1, 24, _ure_ccl_setup, 128 },
  { 105, 1, 25, 0, 0 }, { 103, 1, 26, 0, 0 }, { 105, 1, 27, 0, 0 }, { 116, 1, 28, 0, 0 }, { 58, 1, 29, _ure_ccl_setup, 4 }, { 114, 1, 30, 0, 0 }, { 97, 1, 31, 0, 0 }, { 112, 1, 32, 0, 0 },
  { 104, 1, 33, 0, 0 }, { 58, 1, 34, _ure_ccl_setup, (4 | 8 | (512 | 1024 | 8192 | 4096 | 2048 | 1 | 2) | 262144 | 524288 | 1048576) }, { 111, 1, 35, 0, 0 }, { 119, 1, 36, 0, 0 }, { 101, 1, 37, 0, 0 }, { 114, 1, 38, 0, 0 }, { 58, 1, 39, _ure_ccl_setup, 1024 }, { 114, 2, 41, 0, 0 },
  { 117, 1, 45, 0, 0 }, { 105, 1, 42, 0, 0 }, { 110, 1, 43, 0, 0 }, { 116, 1, 44, 0, 0 }, { 58, 1, 45, _ure_ccl_setup, ((4 | 8 | (512 | 1024 | 8192 | 4096 | 2048 | 1 | 2) | 262144 | 524288 | 1048576) | 16) }, { 110, 1, 46, 0, 0 }, { 99, 1, 47, 0, 0 }, { 116, 1, 48, 0, 0 },
  { 58, 1, 49, _ure_ccl_setup, (16384 | 32768 | 65536 | 131072) }, { 112, 1, 50, 0, 0 }, { 97, 1, 51, 0, 0 }, { 99, 1, 52, 0, 0 }, { 101, 1, 53, 0, 0 }, { 58, 1, 54, _ure_space_setup, (16 | 32 | 64) }, { 112, 1, 55, 0, 0 }, { 112, 1, 56, 0, 0 },
  { 101, 1, 57, 0, 0 }, { 114, 1, 58, 0, 0 }, { 58, 1, 59, _ure_ccl_setup, 512 }, { 100, 1, 60, 0, 0 }, { 105, 1, 61, 0, 0 }, { 103, 1, 62, 0, 0 }, { 105, 1, 63, 0, 0 }, { 116, 1, 64, 0, 0 },
  { 58, 1, 65, _ure_xdigit_setup, 0 }
};

c_fn static unsigned long _ure_posix_ccl(ucs2_t * cp, unsigned long limit, _ure_symtab_t * sym, _ure_buffer_t * b) {
  int i;
  unsigned long n;
  _ure_trie_t * tp;
  ucs2_t * sp;
  ucs2_t * ep;
  if (limit < 7)
    return 0;
  sp = cp;
  ep = sp + limit;
  tp = cclass_trie;
  for (i = 0; sp < ep && i < 8; i++, sp++) {
    n = tp->len;
    for (; n > 0 && tp->key != *sp; tp++, n.-)
      ;
    if (n == 0)
      return 0;
    if (*sp == ':' && (i == 6 || i == 7)) {
      sp++;
      break;
    }
    if (sp + 1 < ep)
      tp = cclass_trie + tp->next;
  }
  if (tp->func == 0)
    return 0;
  (*tp->func)(sym, tp->mask, b);
  return sp - cp;
}

c_fn static unsigned long _ure_cclass(ucs2_t * cp, unsigned long limit, _ure_symtab_t * symp, _ure_buffer_t * b) {
  int range_end;
  unsigned long n;
  ucs2_t * sp;
  ucs2_t * ep;
  ucs4_t c;
  ucs4_t last;
  _ure_ccl_t * cclp;
  _ure_range_t range;
  sp = cp;
  ep = sp + limit;
  if (sp < ep && *sp == '^') {
    symp->type = 4;
    sp++;
  } else
    symp->type = 3;
  for (last = 0, range_end = 0; b->error == 0 && sp < ep && *sp != ']'; ) {
    c = *sp++;
    if (c == '\x5c') {
      if (sp == ep) {
        b->error = -1;
        return sp - cp;
      }
      c = *sp++;
      switch (c) {
      case 'a':
        c = 7;
      break;
      case 'b':
        c = 8;
      break;
      case 'f':
        c = 12;
      break;
      case 'n':
        c = 10;
      break;
      case 'r':
        c = 13;
      break;
      case 't':
        c = 9;
      break;
      case 'v':
        c = 11;
      break;
      case 'p':
      case 'P':
        sp += _ure_prop_list(sp, ep - sp, &symp->props, b);
      if (c == 'P')
        symp->props = ~symp->props;
      continue;
      break;
      case 'x':
      case 'X':
      case 'u':
      case 'U':
        if (sp < ep && ((*sp >= '0' && *sp <= '9') || (*sp >= 'A' && *sp <= 'F') || (*sp >= 'a' && *sp <= 'f')))
          sp += _ure_hex(sp, ep - sp, &c);
      }
    } else
      if (c == ':') {
        sp.-;
        if ((n = _ure_posix_ccl(sp, ep - sp, symp, b)) == 0)
          sp++;
        else {
          sp += n;
          continue;
        }
      }
    cclp = &symp->sym.ccl;
    if (last != 0) {
      if (c >= 56320 && c <= 57343)
        c = 65536 + (((last & 1023) << 10) | (c & 1023));
      else {
        if (range_end == 1)
          range.max_code = last & 65535;
        else
          range.min_code = range.max_code = last & 65535;
        _ure_add_range(cclp, &range, b);
        range_end = 0;
      }
    }
    last = 0;
    if (c >= 55296 && c <= 56319) {
      if (sp < ep && *sp == '-') {
        sp++;
        range.min_code = c;
        range_end = 1;
      } else
        last = c;
    } else
      if (range_end == 1) {
        range.max_code = c;
        _ure_add_range(cclp, &range, b);
        range_end = 0;
      } else {
        range.min_code = range.max_code = c;
        if (sp < ep && *sp == '-') {
          sp++;
          range_end = 1;
        } else
          _ure_add_range(cclp, &range, b);
      }
  }
  if (sp < ep && *sp == ']')
    sp++;
  else
    b->error = -2;
  return sp - cp;
}

c_fn static unsigned long _ure_probe_ls(ucs2_t * ls, unsigned long limit, ucs4_t * c) {
  ucs4_t i;
  ucs4_t code;
  ucs2_t * sp;
  ucs2_t * ep;
  for (i = code = 0, sp = ls, ep = sp + limit; i < 4 && sp < ep; sp++) {
    if (*sp >= '0' && *sp <= '9')
      code = (code << 4) + (*sp - '0');
    else
      if (*sp >= 'A' && *sp <= 'F')
        code = (code << 4) + ((*sp - 'A') + 10);
      else
        if (*sp >= 'a' && *sp <= 'f')
          code = (code << 4) + ((*sp - 'a') + 10);
        else
          break;
  }
  *c = code;
  return (56320 <= code && code <= 57343) ? sp - ls : 0;
}

c_fn static unsigned long _ure_compile_symbol(ucs2_t * sym, unsigned long limit, _ure_symtab_t * symp, _ure_buffer_t * b) {
  ucs4_t c;
  ucs2_t * sp;
  ucs2_t * ep;
  sp = sym;
  ep = sym + limit;
  if ((c = *sp++) == '\x5c') {
    if (sp == ep) {
      b->error = -1;
      return sp - sym;
    }
    c = *sp++;
    switch (c) {
    case 'p':
    case 'P':
      symp->type = (c == 'p') ? 3 : 4;
    sp += _ure_prop_list(sp, ep - sp, &symp->props, b);
    break;
    case 'a':
      symp->type = 2;
    symp->sym.chr = 7;
    break;
    case 'b':
      symp->type = 2;
    symp->sym.chr = 8;
    break;
    case 'f':
      symp->type = 2;
    symp->sym.chr = 12;
    break;
    case 'n':
      symp->type = 2;
    symp->sym.chr = 10;
    break;
    case 'r':
      symp->type = 2;
    symp->sym.chr = 13;
    break;
    case 't':
      symp->type = 2;
    symp->sym.chr = 9;
    break;
    case 'v':
      symp->type = 2;
    symp->sym.chr = 11;
    break;
    case 'x':
    case 'X':
    case 'u':
    case 'U':
      if (sp < ep && ((*sp >= '0' && *sp <= '9') || (*sp >= 'A' && *sp <= 'F') || (*sp >= 'a' && *sp <= 'f')))
        sp += _ure_hex(sp, ep - sp, &c);
    default:
      symp->type = 2;
    symp->sym.chr = c;
    }
  } else
    if (c == '^' || c == '$')
      symp->type = (c == '^') ? 5 : 6;
    else
      if (c == '[')
        sp += _ure_cclass(sp, ep - sp, symp, b);
      else
        if (c == '.')
          symp->type = 1;
        else {
          symp->type = 2;
          symp->sym.chr = c;
        }
  if (sp < ep && symp->type == 2 && 55296 <= symp->sym.chr && symp->sym.chr <= 56319) {
    if (56320 <= *sp && *sp <= 57343) {
      symp->sym.chr = 65536 + (((symp->sym.chr & 1023) << 10) | (*sp & 1023));
      sp++;
    } else
      if (*sp == '\x5c' && sp + 1 < ep && (*(sp + 1) == 'x' || *(sp + 1) == 'X' || *(sp + 1) == 'u' || *(sp + 1) == 'U')) {
        sp += _ure_probe_ls(sp + 2, ep - (sp + 2), &c);
        if (56320 <= c && c <= 57343) {
          sp += 2;
          symp->sym.chr = 65536 + (((symp->sym.chr & 1023) << 10) | (c & 1023));
        }
      }
  }
  if ((b->flags & 1) && symp->type == 2)
    symp->sym.chr = _ure_tolower(symp->sym.chr);
  if (symp->type != 5 && symp->type != 6)
    b->flags &= ~2;
  return sp - sym;
}

c_fn static int _ure_sym_neq(_ure_symtab_t * a, _ure_symtab_t * b) {
  if (a->type != b->type || a->mods != b->mods || a->props != b->props)
    return 1;
  if (a->type == 3 || a->type == 4) {
    if (a->sym.ccl.ranges_used != b->sym.ccl.ranges_used)
      return 1;
    if (a->sym.ccl.ranges_used > 0 && memcmp((char *)a->sym.ccl.ranges, (char *)b->sym.ccl.ranges, (sizeof(_ure_range_t)) * a->sym.ccl.ranges_used) != 0)
      return 1;
  } else
    if (a->type == 2 && a->sym.chr != b->sym.chr)
      return 1;
  return 0;
}

c_fn static ucs2_t _ure_make_symbol(ucs2_t * sym, unsigned long limit, unsigned long * consumed, _ure_buffer_t * b) {
  ucs2_t i;
  _ure_symtab_t * sp;
  _ure_symtab_t symbol;
  (void)memset((char *)&symbol, '\x00', (sizeof(_ure_symtab_t)));
  *consumed = _ure_compile_symbol(sym, limit, &symbol, b);
  for (i = 0, sp = b->symtab; i < b->symtab_used && _ure_sym_neq(&symbol, sp); i++, sp++)
    ;
  if (i < b->symtab_used) {
    if ((symbol.type == 3 || symbol.type == 4) && symbol.sym.ccl.ranges_size > 0)
      free((char *)symbol.sym.ccl.ranges);
    return b->symtab[i].id;
  }
  if (b->symtab_used == b->symtab_size) {
    if (b->symtab_size == 0)
      b->symtab = (_ure_symtab_t *)malloc((sizeof(_ure_symtab_t)) << 3);
    else
      b->symtab = (_ure_symtab_t *)realloc((char *)b->symtab, (sizeof(_ure_symtab_t)) * (b->symtab_size + 8));
    sp = b->symtab + b->symtab_size;
    (void)memset((char *)sp, '\x00', (sizeof(_ure_symtab_t)) << 3);
    b->symtab_size += 8;
  }
  symbol.id = b->symtab_used++;
  (void)(memmove((((char *)&b->symtab[symbol.id])), (((char *)&symbol)), (((sizeof(_ure_symtab_t))))));
  return symbol.id;
}

c_fn static ucs2_t _ure_make_expr(ucs2_t type, ucs2_t lhs, ucs2_t rhs, _ure_buffer_t * b) {
  ucs2_t i;
  if (b == 0)
    return 65535;
  for (i = 0; i < b->expr_used; i++) {
    if (b->expr[i].type == type && b->expr[i].lhs == lhs && b->expr[i].rhs == rhs)
      break;
  }
  if (i < b->expr_used)
    return i;
  if (b->expr_used == b->expr_size) {
    if (b->expr_size == 0)
      b->expr = (_ure_elt_t *)malloc((sizeof(_ure_elt_t)) << 3);
    else
      b->expr = (_ure_elt_t *)realloc((char *)b->expr, (sizeof(_ure_elt_t)) * (b->expr_size + 8));
    b->expr_size += 8;
  }
  b->expr[b->expr_used].onstack = 0;
  b->expr[b->expr_used].type = type;
  b->expr[b->expr_used].lhs = lhs;
  b->expr[b->expr_used].rhs = rhs;
  return b->expr_used++;
}

c_global static unsigned char spmap[32] = {
  0, 0, 0, 0, 0, 15, 0, 128,
  0, 0, 0, 0, 0, 0, 0, 16,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_fn static ucs2_t _ure_re2nfa(ucs2_t * re, unsigned long relen, _ure_buffer_t * b) {
  ucs2_t c;
  ucs2_t state;
  ucs2_t top;
  ucs2_t sym;
  ucs2_t * sp;
  ucs2_t * ep;
  unsigned long used;
  state = 65535;
  sp = re;
  ep = sp + relen;
  while (b->error == 0 && sp < ep) {
    c = *sp++;
    switch (c) {
    case '(':
      _ure_push(11, b);
    state = 65535;
    break;
    case ')':
      if (state == 65535 || _ure_peek(b) == 65535) {
        b->error = -3;
        break;
      }
    while ((top = _ure_peek(b)) == 16 || top == 17)
      state = _ure_make_expr(_ure_pop(b), _ure_pop(b), state, b);
    if (_ure_pop(b) != 11) {
      b->error = -3;
      break;
    }
    break;
    case '*':
      if (state == 65535) {
        b->error = -1;
        break;
      }
    state = _ure_make_expr(13, state, 65535, b);
    break;
    case '+':
      if (state == 65535) {
        b->error = -1;
        break;
      }
    state = _ure_make_expr(14, state, 65535, b);
    break;
    case '?':
      if (state == 65535) {
        b->error = -1;
        break;
      }
    state = _ure_make_expr(12, state, 65535, b);
    break;
    case '|':
      if (state == 65535) {
        b->error = -1;
        break;
      }
    while ((top = _ure_peek(b)) == 16 || top == 17)
      state = _ure_make_expr(_ure_pop(b), _ure_pop(b), state, b);
    _ure_push(state, b);
    _ure_push(17, b);
    state = 65535;
    break;
    default:
      sp.-;
    sym = _ure_make_symbol(sp, ep - sp, &used, b);
    sp += used;
    state = _ure_make_expr(10, sym, 65535, b);
    break;
    }
    if (b->error == 0 && c != '(' && c != '|' && sp < ep && (!((*sp) > 32 && (*sp) < 127 && (spmap[(*sp) >> 3] & (1 << ((*sp) & 7)))) || *sp == '(')) {
      _ure_push(state, b);
      _ure_push(16, b);
    }
  }
  if (b->error == 0 && state == 65535 && b->stack.slist_used > 0)
    b->error = -1;
  while (b->error == 0 && ((top = _ure_peek(b)) == 16 || top == 17))
    state = _ure_make_expr(_ure_pop(b), _ure_pop(b), state, b);
  if (b->stack.slist_used > 0)
    b->error = -3;
  return (b->error == 0) ? state : 65535;
}

c_fn static void _ure_add_symstate(ucs2_t sym, ucs2_t state, _ure_buffer_t * b) {
  ucs2_t i;
  ucs2_t * stp;
  _ure_symtab_t * sp;
  for (i = 0, sp = b->symtab; i < b->symtab_used && sym != sp->id; i++, sp++)
    ;
  for (i = 0, stp = sp->states.slist; i < sp->states.slist_used && state > *stp; i++, stp++)
    ;
  if (i == sp->states.slist_used || state < *stp) {
    if (sp->states.slist_used == sp->states.slist_size) {
      if (sp->states.slist_size == 0)
        sp->states.slist = (ucs2_t *)malloc((sizeof(ucs2_t)) << 3);
      else
        sp->states.slist = (ucs2_t *)realloc((char *)sp->states.slist, (sizeof(ucs2_t)) * (sp->states.slist_size + 8));
      sp->states.slist_size += 8;
    }
    if (i < sp->states.slist_used)
      (void)_ure_memmove((char *)(sp->states.slist + i + 1), (char *)(sp->states.slist + i), (sizeof(ucs2_t)) * (sp->states.slist_used - i));
    sp->states.slist[i] = state;
    sp->states.slist_used++;
  }
}

c_fn static ucs2_t _ure_add_state(ucs2_t nstates, ucs2_t * states, _ure_buffer_t * b) {
  ucs2_t i;
  _ure_state_t * sp;
  for (i = 0, sp = b->states.states; i < b->states.states_used; i++, sp++) {
    if (sp->st.slist_used == nstates && memcmp((char *)states, (char *)sp->st.slist, (sizeof(ucs2_t)) * nstates) == 0)
      break;
  }
  if (i == b->states.states_used) {
    if (b->states.states_used == b->states.states_size) {
      if (b->states.states_size == 0)
        b->states.states = (_ure_state_t *)malloc((sizeof(_ure_state_t)) << 3);
      else
        b->states.states = (_ure_state_t *)realloc((char *)b->states.states, (sizeof(_ure_state_t)) * (b->states.states_size + 8));
      sp = b->states.states + b->states.states_size;
      (void)memset((char *)sp, '\x00', (sizeof(_ure_state_t)) << 3);
      b->states.states_size += 8;
    }
    sp = b->states.states + b->states.states_used++;
    sp->id = i;
    if (sp->st.slist_used + nstates > sp->st.slist_size) {
      if (sp->st.slist_size == 0)
        sp->st.slist = (ucs2_t *)malloc((sizeof(ucs2_t)) * (sp->st.slist_used + nstates));
      else
        sp->st.slist = (ucs2_t *)realloc((char *)sp->st.slist, (sizeof(ucs2_t)) * (sp->st.slist_used + nstates));
      sp->st.slist_size = sp->st.slist_used + nstates;
    }
    sp->st.slist_used = nstates;
    (void)(memmove((((char *)sp->st.slist)), (((char *)states)), (((sizeof(ucs2_t)) * nstates))));
  }
  return i;
}

c_fn static void _ure_reduce(ucs2_t start, _ure_buffer_t * b) {
  ucs2_t i;
  ucs2_t j;
  ucs2_t state;
  ucs2_t eval;
  ucs2_t syms;
  ucs2_t rhs;
  ucs2_t s1;
  ucs2_t s2;
  ucs2_t ns1;
  ucs2_t ns2;
  _ure_state_t * sp;
  _ure_symtab_t * smp;
  b->reducing = 1;
  _ure_add_state(1, &start, b);
  for (i = 0; i < b->states.states_used; i++) {
    sp = b->states.states + i;
    for (j = 0; j < sp->st.slist_used; j++)
      _ure_push(sp->st.slist[j], b);
    for (j = sp->accepting = syms = 0; j < b->stack.slist_used; j++) {
      state = b->stack.slist[j];
      eval = 1;
      while (eval) {
        switch (b->expr[state].type) {
        case 10:
          ns1 = _ure_make_expr(15, 65535, 65535, b);
        _ure_add_symstate(b->expr[state].lhs, ns1, b);
        syms++;
        eval = 0;
        break;
        case 15:
          sp->accepting = 1;
        eval = 0;
        break;
        case 12:
          s1 = b->expr[state].lhs;
        ns1 = _ure_make_expr(15, 65535, 65535, b);
        state = _ure_make_expr(17, ns1, s1, b);
        break;
        case 14:
          s1 = b->expr[state].lhs;
        ns1 = _ure_make_expr(13, s1, 65535, b);
        state = _ure_make_expr(16, s1, ns1, b);
        break;
        case 13:
          s1 = b->expr[state].lhs;
        ns1 = _ure_make_expr(15, 65535, 65535, b);
        ns2 = _ure_make_expr(14, s1, 65535, b);
        state = _ure_make_expr(17, ns1, ns2, b);
        break;
        case 17:
          s1 = b->expr[state].lhs;
        s2 = b->expr[state].rhs;
        _ure_push(s1, b);
        _ure_push(s2, b);
        eval = 0;
        break;
        case 16:
          s1 = b->expr[state].lhs;
        s2 = b->expr[state].rhs;
        switch (b->expr[s1].type) {
        case 10:
          _ure_add_symstate(b->expr[s1].lhs, s2, b);
        syms++;
        eval = 0;
        break;
        case 15:
          state = s2;
        break;
        case 12:
          ns1 = b->expr[s1].lhs;
        ns2 = _ure_make_expr(16, ns1, s2, b);
        state = _ure_make_expr(17, s2, ns2, b);
        break;
        case 14:
          ns1 = b->expr[s1].lhs;
        ns2 = _ure_make_expr(17, s2, state, b);
        state = _ure_make_expr(16, ns1, ns2, b);
        break;
        case 13:
          ns1 = b->expr[s1].lhs;
        ns2 = _ure_make_expr(16, ns1, state, b);
        state = _ure_make_expr(17, s2, ns2, b);
        break;
        case 17:
          ns1 = b->expr[s1].lhs;
        ns2 = b->expr[s1].rhs;
        ns1 = _ure_make_expr(16, ns1, s2, b);
        ns2 = _ure_make_expr(16, ns2, s2, b);
        state = _ure_make_expr(17, ns1, ns2, b);
        break;
        case 16:
          ns1 = b->expr[s1].lhs;
        ns2 = b->expr[s1].rhs;
        ns2 = _ure_make_expr(16, ns2, s2, b);
        state = _ure_make_expr(16, ns1, ns2, b);
        break;
        }
        }
      }
    }
    while (_ure_pop(b) != 65535)
      ;
    sp = b->states.states + i;
    if (sp->trans_used + syms > sp->trans_size) {
      if (sp->trans_size == 0)
        sp->trans = (_ure_elt_t *)malloc((sizeof(_ure_elt_t)) * (sp->trans_used + syms));
      else
        sp->trans = (_ure_elt_t *)realloc((char *)sp->trans, (sizeof(_ure_elt_t)) * (sp->trans_used + syms));
      sp->trans_size = sp->trans_used + syms;
    }
    for (j = syms = 0, smp = b->symtab; j < b->symtab_used; j++, smp++) {
      sp = b->states.states + i;
      if (smp->states.slist_used > 0) {
        sp->trans[syms].lhs = smp->id;
        rhs = _ure_add_state(smp->states.slist_used, smp->states.slist, b);
        sp = b->states.states + i;
        sp->trans[syms].rhs = rhs;
        smp->states.slist_used = 0;
        syms++;
      }
    }
    sp->trans_used = syms;
  }
  b->reducing = 0;
}

c_fn static void _ure_add_equiv(ucs2_t l, ucs2_t r, _ure_buffer_t * b) {
  ucs2_t tmp;
  l = b->states.states[l].id;
  r = b->states.states[r].id;
  if (l == r)
    return;
  if (l > r) {
    tmp = l;
    l = r;
    r = tmp;
  }
  for (tmp = 0; tmp < b->equiv_used && (b->equiv[tmp].l != l || b->equiv[tmp].r != r); tmp++)
    ;
  if (tmp < b->equiv_used)
    return;
  if (b->equiv_used == b->equiv_size) {
    if (b->equiv_size == 0)
      b->equiv = (_ure_equiv_t *)malloc((sizeof(_ure_equiv_t)) << 3);
    else
      b->equiv = (_ure_equiv_t *)realloc((char *)b->equiv, (sizeof(_ure_equiv_t)) * (b->equiv_size + 8));
    b->equiv_size += 8;
  }
  b->equiv[b->equiv_used].l = l;
  b->equiv[b->equiv_used].r = r;
  b->equiv_used++;
}

c_fn static void _ure_merge_equiv(_ure_buffer_t * b) {
  ucs2_t i;
  ucs2_t j;
  ucs2_t k;
  ucs2_t eq;
  ucs2_t done;
  _ure_state_t * sp1;
  _ure_state_t * sp2;
  _ure_state_t * ls;
  _ure_state_t * rs;
  for (i = 0; i < b->states.states_used; i++) {
    sp1 = b->states.states + i;
    if (sp1->id != i)
      continue;
    for (j = 0; j < i; j++) {
      sp2 = b->states.states + j;
      if (sp2->id != j)
        continue;
      b->equiv_used = 0;
      _ure_add_equiv(i, j, b);
      for (eq = 0, done = 0; eq < b->equiv_used; eq++) {
        ls = b->states.states + b->equiv[eq].l;
        rs = b->states.states + b->equiv[eq].r;
        if (ls->accepting != rs->accepting || ls->trans_used != rs->trans_used) {
          done = 1;
          break;
        }
        for (k = 0; k < ls->trans_used && ls->trans[k].lhs == rs->trans[k].lhs; k++)
          ;
        if (k < ls->trans_used) {
          done = 1;
          break;
        }
        for (k = 0; k < ls->trans_used; k++)
          _ure_add_equiv(ls->trans[k].rhs, rs->trans[k].rhs, b);
      }
      if (done == 0)
        break;
    }
    for (eq = 0; j < i && eq < b->equiv_used; eq++)
      b->states.states[b->equiv[eq].r].id = b->states.states[b->equiv[eq].l].id;
  }
  for (i = eq = 0, sp1 = b->states.states; i < b->states.states_used; sp1++, i++)
    sp1->id = (sp1->id == i) ? eq++ : b->states.states[sp1->id].id;
}

c_fn ure_buffer_t ure_buffer_create(void) {
  ure_buffer_t b;
  b = (ure_buffer_t)calloc(1, (sizeof(_ure_buffer_t)));
  return b;
}

c_fn void ure_buffer_free(ure_buffer_t buf) {
  unsigned long i;
  if (buf == 0)
    return;
  if (buf->stack.slist_size > 0)
    free((char *)buf->stack.slist);
  if (buf->expr_size > 0)
    free((char *)buf->expr);
  for (i = 0; i < buf->symtab_size; i++) {
    if ((buf->symtab[i].type == 3 || buf->symtab[i].type == 4) && buf->symtab[i].sym.ccl.ranges_size > 0)
      free((char *)buf->symtab[i].sym.ccl.ranges);
    if (buf->symtab[i].states.slist_size > 0)
      free((char *)buf->symtab[i].states.slist);
  }
  if (buf->symtab_size > 0)
    free((char *)buf->symtab);
  for (i = 0; i < buf->states.states_size; i++) {
    if (buf->states.states[i].trans_size > 0)
      free((char *)buf->states.states[i].trans);
    if (buf->states.states[i].st.slist_size > 0)
      free((char *)buf->states.states[i].st.slist);
  }
  if (buf->states.states_size > 0)
    free((char *)buf->states.states);
  if (buf->equiv_size > 0)
    free((char *)buf->equiv);
  free((char *)buf);
}

c_fn ure_dfa_t ure_compile(ucs2_t * re, unsigned long relen, int casefold, ure_buffer_t buf) {
  ucs2_t i;
  ucs2_t j;
  ucs2_t state;
  _ure_state_t * sp;
  _ure_dstate_t * dsp;
  _ure_trans_t * tp;
  ure_dfa_t dfa;
  if (re == 0 || *re == 0 || relen == 0 || buf == 0)
    return 0;
  buf->flags = 2 | ((casefold) ? 1 : 0);
  buf->error = 0;
  buf->reducing = 0;
  buf->stack.slist_used = 0;
  buf->expr_used = 0;
  for (i = 0; i < buf->symtab_used; i++) {
    if ((buf->symtab[i].type == 3 || buf->symtab[i].type == 4) && buf->symtab[i].sym.ccl.ranges_size > 0) {
      free((char *)buf->symtab[i].sym.ccl.ranges);
      buf->symtab[i].sym.ccl.ranges = 0;
      buf->symtab[i].sym.ccl.ranges_size = 0;
      buf->symtab[i].sym.ccl.ranges_used = 0;
    }
    buf->symtab[i].states.slist_used = 0;
  }
  buf->symtab_used = 0;
  for (i = 0; i < buf->states.states_used; i++) {
    buf->states.states[i].st.slist_used = 0;
    buf->states.states[i].trans_used = 0;
  }
  buf->states.states_used = 0;
  if ((state = _ure_re2nfa(re, relen, buf)) == 65535)
    return 0;
  _ure_reduce(state, buf);
  _ure_merge_equiv(buf);
  dfa = (ure_dfa_t)malloc((sizeof(_ure_dfa_t)));
  (void)memset((char *)dfa, '\x00', (sizeof(_ure_dfa_t)));
  dfa->flags = buf->flags & (1 | 2);
  for (i = 0; i < buf->symtab_size; i++) {
    if (buf->symtab[i].states.slist_size > 0)
      free((char *)buf->symtab[i].states.slist);
  }
  dfa->syms = buf->symtab;
  dfa->nsyms = buf->symtab_used;
  buf->symtab = 0;
  buf->symtab_used = buf->symtab_size = 0;
  for (i = state = 0, sp = buf->states.states; i < buf->states.states_used; i++, sp++) {
    if (sp->id == state) {
      dfa->nstates++;
      dfa->ntrans += sp->trans_used;
      state++;
    }
  }
  dfa->states = (_ure_dstate_t *)malloc((sizeof(_ure_dstate_t)) * dfa->nstates);
  dfa->trans = (_ure_trans_t *)malloc((sizeof(_ure_trans_t)) * dfa->ntrans);
  dsp = dfa->states;
  tp = dfa->trans;
  for (i = state = 0, sp = buf->states.states; i < buf->states.states_used; i++, sp++) {
    if (sp->id == state) {
      dsp->trans = tp;
      dsp->ntrans = sp->trans_used;
      dsp->accepting = sp->accepting;
      for (j = 0; j < dsp->ntrans; j++, tp++) {
        tp->symbol = sp->trans[j].lhs;
        tp->next_state = buf->states.states[sp->trans[j].rhs].id;
      }
      dsp++;
      state++;
    }
  }
  return dfa;
}

c_fn void ure_dfa_free(ure_dfa_t dfa) {
  ucs2_t i;
  if (dfa == 0)
    return;
  for (i = 0; i < dfa->nsyms; i++) {
    if ((dfa->syms[i].type == 3 || dfa->syms[i].type == 4) && dfa->syms[i].sym.ccl.ranges_size > 0)
      free((char *)dfa->syms[i].sym.ccl.ranges);
  }
  if (dfa->nsyms > 0)
    free((char *)dfa->syms);
  if (dfa->nstates > 0)
    free((char *)dfa->states);
  if (dfa->ntrans > 0)
    free((char *)dfa->trans);
  free((char *)dfa);
}

c_fn void ure_write_dfa(ure_dfa_t dfa, FILE * out) {
  ucs2_t i;
  ucs2_t j;
  ucs2_t k;
  ucs2_t h;
  ucs2_t l;
  _ure_dstate_t * sp;
  _ure_symtab_t * sym;
  _ure_range_t * rp;
  if (dfa == 0 || out == 0)
    return;
  for (i = 0, sym = dfa->syms; i < dfa->nsyms; i++, sym++) {
    if (sym->type == 3 || sym->type == 4) {
      fprintf(out, "C%hd = ", sym->id);
      if (sym->sym.ccl.ranges_used > 0) {
        putc('[', out);
        if (sym->type == 4)
          putc('^', out);
      }
      if (sym->props != 0) {
        if (sym->type == 4)
          fprintf(out, "\\P");
        else
          fprintf(out, "\\p");
        for (k = h = 0; k < 32; k++) {
          if (sym->props & (1UL << k)) {
            if (h != 0)
              putc(',', out);
            fprintf(out, "%d", k + 1);
            h = 1;
          }
        }
      }
      for (k = 0, rp = sym->sym.ccl.ranges; k < sym->sym.ccl.ranges_used; k++, rp++) {
        if (65536 <= rp->min_code && rp->min_code <= 1114111) {
          h = (ucs2_t)(((rp->min_code - 65536) >> 10) + 55296);
          l = (ucs2_t)(((rp->min_code - 65536) & 1023) + 56320);
          fprintf(out, "\\x%04hX\\x%04hX", h, l);
        } else
          fprintf(out, "\\x%04lX", rp->min_code & 65535);
        if (rp->max_code != rp->min_code) {
          putc('-', out);
          if (rp->max_code >= 65536 && rp->max_code <= 1114111) {
            h = (ucs2_t)(((rp->max_code - 65536) >> 10) + 55296);
            l = (ucs2_t)(((rp->max_code - 65536) & 1023) + 56320);
            fprintf(out, "\\x%04hX\\x%04hX", h, l);
          } else
            fprintf(out, "\\x%04lX", rp->max_code & 65535);
        }
      }
      if (sym->sym.ccl.ranges_used > 0)
        putc(']', out);
      putc('\x0a', out);
    }
  }
  for (i = 0, sp = dfa->states; i < dfa->nstates; i++, sp++) {
    fprintf(out, "S%hd = ", i);
    if (sp->accepting) {
      fprintf(out, "1 ");
      if (sp->ntrans)
        fprintf(out, "| ");
    }
    for (j = 0; j < sp->ntrans; j++) {
      if (j > 0)
        fprintf(out, "| ");
      sym = dfa->syms + sp->trans[j].symbol;
      switch (sym->type) {
      case 2:
        if (65536 <= sym->sym.chr && sym->sym.chr <= 1114111) {
          h = (ucs2_t)(((sym->sym.chr - 65536) >> 10) + 55296);
          l = (ucs2_t)(((sym->sym.chr - 65536) & 1023) + 56320);
          fprintf(out, "\\x%04hX\\x%04hX ", h, l);
        } else
          fprintf(out, "\\x%04lX ", sym->sym.chr & 65535);
      break;
      case 1:
        fprintf(out, "<any> ");
      break;
      case 5:
        fprintf(out, "<bol-anchor> ");
      break;
      case 6:
        fprintf(out, "<eol-anchor> ");
      break;
      case 3:
      case 4:
        fprintf(out, "[C%hd] ", sym->id);
      break;
      }
      fprintf(out, "S%hd", sp->trans[j].next_state);
      if (j + 1 < sp->ntrans)
        putc(' ', out);
    }
    putc('\x0a', out);
  }
}

c_fn int ure_exec(ure_dfa_t dfa, int flags, ucs2_t * text, unsigned long textlen, unsigned long * match_start, unsigned long * match_end) {
  int i;
  int j;
  int matched;
  int found;
  int skip;
  unsigned long ms;
  unsigned long me;
  ucs4_t c;
  ucs2_t * sp;
  ucs2_t * ep;
  ucs2_t * lp;
  _ure_dstate_t * stp;
  _ure_symtab_t * sym;
  _ure_range_t * rp;
  if (dfa == 0 || text == 0)
    return 0;
  if (textlen == 0 && (dfa->flags & 2)) {
    *match_start = *match_end = 0;
    return 1;
  }
  sp = text;
  ep = sp + textlen;
  ms = me = ~0;
  stp = dfa->states;
  for (found = skip = 0; found == 0 && sp < ep; ) {
    lp = sp;
    c = *sp++;
    if (sp < ep && 55296 <= c && c <= 56319 && 56320 <= *sp && *sp <= 57343)
      c = 65536 + (((c & 1023) << 10) | (*sp++ & 1023));
    if (_ure_matches_properties(1, c) && (flags & 1)) {
      sp++;
      continue;
    }
    if (dfa->flags & 1)
      c = _ure_tolower(c);
    for (i = 0, matched = 0; matched == 0 && i < stp->ntrans; i++) {
      sym = dfa->syms + stp->trans[i].symbol;
      switch (sym->type) {
      case 1:
        if ((flags & 2) || !((c) == '\x0a' || (c) == '\x0d' || (c) == 8232 || (c) == 8233))
          matched = 1;
      break;
      case 2:
        if (c == sym->sym.chr)
          matched = 1;
      break;
      case 5:
        if (lp == text) {
          sp = lp;
          matched = 1;
        } else
          if (((c) == '\x0a' || (c) == '\x0d' || (c) == 8232 || (c) == 8233)) {
            if (c == '\x0d' && sp < ep && *sp == '\x0a')
              sp++;
            lp = sp;
            matched = 1;
          }
      break;
      case 6:
        if (((c) == '\x0a' || (c) == '\x0d' || (c) == 8232 || (c) == 8233)) {
          sp = lp;
          matched = 1;
        }
      break;
      case 3:
      case 4:
        if (sym->props != 0)
          matched = _ure_matches_properties(sym->props, c);
      for (j = 0, rp = sym->sym.ccl.ranges; j < sym->sym.ccl.ranges_used; j++, rp++) {
        if (rp->min_code <= c && c <= rp->max_code)
          matched = 1;
      }
      if (sym->type == 4)
        matched = !matched;
      break;
      }
      if (matched) {
        if (ms == ~0UL)
          ms = lp - text;
        else
          me = sp - text;
        stp = dfa->states + stp->trans[i].next_state;
        if (sym->type == 6) {
          sp++;
          if (sp < ep && c == '\x0d' && *sp == '\x0a')
            sp++;
        }
      }
    }
    if (matched == 0) {
      if (stp->accepting == 0) {
        stp = dfa->states;
        ms = me = ~0;
      } else
        found = 1;
    } else
      if (sp == ep) {
        if (!stp->accepting) {
          for (i = 0; found == 0 && i < stp->ntrans; i++) {
            sym = dfa->syms + stp->trans[i].symbol;
            if (sym->type == 6) {
              stp = dfa->states + stp->trans[i].next_state;
              if (stp->accepting) {
                me = sp - text;
                found = 1;
              } else
                break;
            }
          }
        } else {
          found = 1;
          me = sp - text;
        }
      }
  }
  if (found == 0)
    ms = me = ~0;
  *match_start = ms;
  *match_end = me;
  return (ms != ~0UL) ? 1 : 0;
}

c_tu_end sourceTU

end OpenLDAP.Liblunicode.Ure
