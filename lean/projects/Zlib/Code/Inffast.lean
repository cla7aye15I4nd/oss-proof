-- upstream-unit: zlib inffast.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Inffast

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "inffast.c"


c_typedef unsigned long size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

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

c_struct gz_header_s {
  int text;
  uLong time;
  int xflags;
  int os;
  Bytef * extra;
  uInt extra_len;
  uInt extra_max;
  Bytef * name;
  uInt name_max;
  Bytef * comment;
  uInt comm_max;
  int hcrc;
  int done;
};

c_typedef struct gz_header_s gz_header;

c_typedef gz_header * gz_headerp;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef struct {
  unsigned char op;
  unsigned char bits;
  unsigned short val;
} code;

c_typedef enum { HEAD = 16180, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC } inflate_mode;

c_struct inflate_state {
  z_streamp strm;
  inflate_mode mode;
  int last;
  int wrap;
  int reqwrap;
  int havedict;
  int flags;
  unsigned int dmax;
  unsigned long check;
  unsigned long total;
  gz_headerp head;
  unsigned int reqbits;
  unsigned int wbits;
  unsigned int wsize;
  unsigned int whave;
  unsigned int wnext;
  unsigned char * window;
  unsigned long hold;
  unsigned int bits;
  unsigned int length;
  unsigned int offset;
  unsigned int extra;
  const code * lencode;
  const code * distcode;
  unsigned int lenbits;
  unsigned int distbits;
  unsigned int ncode;
  unsigned int nlen;
  unsigned int ndist;
  unsigned int have;
  code * next;
  unsigned short lens[320];
  unsigned short work[288];
  code codes[1732];
  int sane;
  int back;
  unsigned int was;
};

#[unproved]
c_fn static unsigned long load64(unsigned char * p) {
  unsigned long v = 1;
  if (*(unsigned char *)&v) {
    memcpy(&v, p, 8);
    return v;
  }
  memcpy(&v, p, 8);
  return __builtin_bswap64(v);
  return (unsigned long)p[0] | ((unsigned long)p[1] << 8) | ((unsigned long)p[2] << 16) | ((unsigned long)p[3] << 24) | ((unsigned long)p[4] << 32) | ((unsigned long)p[5] << 40) | ((unsigned long)p[6] << 48) | ((unsigned long)p[7] << 56);
}

abbrev «load64» := sourceTU_fn_load64

#[unproved]
c_fn static unsigned char * copy_back(unsigned char * out, unsigned int dist, unsigned int len) {
  unsigned char * from = out - dist;
  unsigned char * stop = out + len;
  if (dist >= 16) {
    do {
      memcpy(out, from, 16);
      out += 16;
      from += 16;
    } while (out < stop);
    return stop;
  }
  if (dist >= 8) {
    do {
      memcpy(out, from, 8);
      out += 8;
      from += 8;
    } while (out < stop);
    return stop;
  }
  if (dist == 1) {
    unsigned long run = *from;
    run |= run << 8;
    run |= run << 16;
    run |= run << 32;
    do {
      memcpy(out, &run, 8);
      out += 8;
    } while (out < stop);
    return stop;
  }
  do {
    unsigned long v;
    memcpy(&v, from, 8);
    memcpy(out, &v, 8);
    out += dist;
    from += dist;
  } while (out < stop);
  return stop;
}

abbrev «copy_back» := sourceTU_fn_copy_back

#[unproved]
c_fn void C2L_HIDDEN inflate_fast(z_streamp strm, unsigned int start) {
  struct inflate_state * state;
  unsigned char * in;
  unsigned char * last;
  unsigned char * out;
  unsigned char * beg;
  unsigned char * end;
  unsigned int wsize;
  unsigned int whave;
  unsigned int wnext;
  unsigned char * window;
  int back;
  unsigned long hold;
  unsigned int bits;
  const code * lcode;
  const code * dcode;
  unsigned int lmask;
  unsigned int dmask;
  const code * here;
  unsigned int op;
  unsigned int len;
  unsigned int dist;
  unsigned char * from;
  unsigned long hold8;
  unsigned char * last8;
  unsigned char * end8;
  state = (struct inflate_state *)strm->state;
  in = strm->next_in;
  last = in + (strm->avail_in - 5);
  out = strm->next_out;
  beg = out - (start - strm->avail_out);
  end = out + (strm->avail_out - 257);
  wsize = state->wsize;
  whave = state->whave;
  wnext = state->wnext;
  window = state->window;
  back = window != 0 && out + strm->avail_out == window + wsize;
  hold = state->hold;
  bits = state->bits;
  lcode = state->lencode;
  dcode = state->distcode;
  lmask = (1U << state->lenbits) - 1;
  dmask = (1U << state->distbits) - 1;
  if (!back && strm->avail_in >= 16 && strm->avail_out >= 2 + 258 + 15) {
    last8 = in + (strm->avail_in - 16);
    end8 = out + (strm->avail_out - (2 + 258 + 15));
    hold8 = hold;
    do {
      hold8 |= load64(in) << bits;
      in += (63 - bits) >> 3;
      bits |= 56;
      here = lcode + (hold8 & lmask);
      if (here->op == 0) {
        hold8 >>= here->bits;
        bits -= here->bits;
        ;
        *out++ = (unsigned char)(here->val);
        here = lcode + (hold8 & lmask);
        if (here->op == 0) {
          hold8 >>= here->bits;
          bits -= here->bits;
          ;
          *out++ = (unsigned char)(here->val);
          here = lcode + (hold8 & lmask);
          if (here->op == 0) {
            hold8 >>= here->bits;
            bits -= here->bits;
            ;
            *out++ = (unsigned char)(here->val);
            continue;
          }
        }
        hold8 |= load64(in) << bits;
        in += (63 - bits) >> 3;
        bits |= 56;
      }
      dolen8:
      op = (unsigned int)(here->bits);
      hold8 >>= op;
      bits -= op;
      op = (unsigned int)(here->op);
      if (op == 0) {
        ;
        *out++ = (unsigned char)(here->val);
      } else
        if (op & 16) {
          len = (unsigned int)(here->val);
          op &= 15;
          len += (unsigned int)hold8 & ((1U << op) - 1);
          hold8 >>= op;
          bits -= op;
          ;
          here = dcode + (hold8 & dmask);
          dodist8:
          op = (unsigned int)(here->bits);
          hold8 >>= op;
          bits -= op;
          op = (unsigned int)(here->op);
          if (op & 16) {
            dist = (unsigned int)(here->val);
            op &= 15;
            dist += (unsigned int)hold8 & ((1U << op) - 1);
            hold8 >>= op;
            bits -= op;
            ;
            op = (unsigned int)(out - beg);
            if (dist > op) {
              op = dist - op;
              if (op > whave) {
                if (state->sane) {
                  strm->msg = (char *)"invalid distance too far back";
                  state->mode = BAD;
                  break;
                }
              }
              from = window;
              if (wnext == 0)
                from += wsize - op;
              else
                if (wnext < op) {
                  from += wsize + wnext - op;
                  op -= wnext;
                  if (op < len) {
                    memcpy(out, from, op);
                    out += op;
                    len -= op;
                    from = window;
                    op = wnext;
                  }
                } else
                  from += wnext - op;
              if (op > len)
                op = len;
              memcpy(out, from, op);
              out += op;
              len -= op;
              if (len)
                out = copy_back(out, dist, len);
            } else
              out = copy_back(out, dist, len);
          } else
            if ((op & 64) == 0) {
              here = dcode + here->val + (hold8 & ((1U << op) - 1));
              goto dodist8;
            } else {
              strm->msg = (char *)"invalid distance code";
              state->mode = BAD;
              break;
            }
        } else
          if ((op & 64) == 0) {
            here = lcode + here->val + (hold8 & ((1U << op) - 1));
            goto dolen8;
          } else
            if (op & 32) {
              ;
              state->mode = TYPE;
              break;
            } else {
              strm->msg = (char *)"invalid literal/length code";
              state->mode = BAD;
              break;
            }
    } while (in <= last8 && out <= end8);
    len = bits >> 3;
    in -= len;
    bits -= len << 3;
    hold = (unsigned long)(hold8 & ((1U << bits) - 1));
    if (state->mode != LEN || out >= end)
      goto leave;
  }
  do {
    if (bits < 15) {
      hold += (unsigned long)(*in++) << bits;
      bits += 8;
      hold += (unsigned long)(*in++) << bits;
      bits += 8;
    }
    here = lcode + (hold & lmask);
    dolen:
    op = (unsigned int)(here->bits);
    hold >>= op;
    bits -= op;
    op = (unsigned int)(here->op);
    if (op == 0) {
      ;
      *out++ = (unsigned char)(here->val);
    } else
      if (op & 16) {
        len = (unsigned int)(here->val);
        op &= 15;
        if (op) {
          if (bits < op) {
            hold += (unsigned long)(*in++) << bits;
            bits += 8;
          }
          len += (unsigned int)hold & ((1U << op) - 1);
          hold >>= op;
          bits -= op;
        }
        ;
        if (bits < 15) {
          hold += (unsigned long)(*in++) << bits;
          bits += 8;
          hold += (unsigned long)(*in++) << bits;
          bits += 8;
        }
        here = dcode + (hold & dmask);
        dodist:
        op = (unsigned int)(here->bits);
        hold >>= op;
        bits -= op;
        op = (unsigned int)(here->op);
        if (op & 16) {
          dist = (unsigned int)(here->val);
          op &= 15;
          if (bits < op) {
            hold += (unsigned long)(*in++) << bits;
            bits += 8;
            if (bits < op) {
              hold += (unsigned long)(*in++) << bits;
              bits += 8;
            }
          }
          dist += (unsigned int)hold & ((1U << op) - 1);
          hold >>= op;
          bits -= op;
          ;
          op = (unsigned int)(out - beg);
          if (dist > op) {
            op = dist - op;
            if (op > whave) {
              if (state->sane) {
                strm->msg = (char *)"invalid distance too far back";
                state->mode = BAD;
                break;
              }
            }
            from = window;
            if (wnext == 0) {
              from += wsize - op;
              if (op < len) {
                len -= op;
                do {
                  *out++ = *from++;
                } while (.-op);
                from = out - dist;
              }
            } else
              if (wnext < op) {
                from += wsize + wnext - op;
                op -= wnext;
                if (op < len) {
                  len -= op;
                  do {
                    *out++ = *from++;
                  } while (.-op);
                  from = window;
                  if (wnext < len) {
                    op = wnext;
                    len -= op;
                    do {
                      *out++ = *from++;
                    } while (.-op);
                    from = out - dist;
                  }
                }
              } else {
                from += wnext - op;
                if (op < len) {
                  len -= op;
                  do {
                    *out++ = *from++;
                  } while (.-op);
                  from = out - dist;
                }
              }
            while (len > 2) {
              *out++ = *from++;
              *out++ = *from++;
              *out++ = *from++;
              len -= 3;
            }
            if (len) {
              *out++ = *from++;
              if (len > 1)
                *out++ = *from++;
            }
          } else {
            from = out - dist;
            do {
              *out++ = *from++;
              *out++ = *from++;
              *out++ = *from++;
              len -= 3;
            } while (len > 2);
            if (len) {
              *out++ = *from++;
              if (len > 1)
                *out++ = *from++;
            }
          }
        } else
          if ((op & 64) == 0) {
            here = dcode + here->val + (hold & ((1U << op) - 1));
            goto dodist;
          } else {
            strm->msg = (char *)"invalid distance code";
            state->mode = BAD;
            break;
          }
      } else
        if ((op & 64) == 0) {
          here = lcode + here->val + (hold & ((1U << op) - 1));
          goto dolen;
        } else
          if (op & 32) {
            ;
            state->mode = TYPE;
            break;
          } else {
            strm->msg = (char *)"invalid literal/length code";
            state->mode = BAD;
            break;
          }
  } while (in < last && out < end);
  leave:
  len = bits >> 3;
  in -= len;
  bits -= len << 3;
  hold &= (1U << bits) - 1;
  strm->next_in = in;
  strm->next_out = out;
  strm->avail_in = (unsigned int)(in < last ? 5 + (last - in) : 5 - (in - last));
  strm->avail_out = (unsigned int)(out < end ? 257 + (end - out) : 257 - (out - end));
  state->hold = hold;
  state->bits = bits;
  return;
}

abbrev «inflate_fast» := sourceTU_fn_inflate_fast

c_tu_end sourceTU

end Zlib.Code.Inffast
