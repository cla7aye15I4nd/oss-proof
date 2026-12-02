import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.Asn1Parse

open C99

c_tu_begin sourceTU "crypto/asn1/asn1_parse.c"


c_typedef unsigned long size_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto const BIO_METHOD * BIO_f_prefix(void);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern ASN1_OBJECT * d2i_ASN1_OBJECT(ASN1_OBJECT * * a, const unsigned char * * in, long len);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * d2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * in, long len);

c_proto extern void ASN1_ENUMERATED_free(ASN1_ENUMERATED * a);

c_proto extern ASN1_ENUMERATED * d2i_ASN1_ENUMERATED(ASN1_ENUMERATED * * a, const unsigned char * * in, long len);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * d2i_ASN1_OCTET_STRING(ASN1_OCTET_STRING * * a, const unsigned char * * in, long len);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto const char * ASN1_tag2str(int tag);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto static int asn1_parse2(BIO * bp, const unsigned char * * pp, long length, int offset, int depth, int indent, int dump);

c_fn static int asn1_print_info(BIO * bp, long offset, int depth, int hl, long len, int tag, int xclass, int constructed, int indent) {
  char str[128];
  const char * p;
  int pop_f_prefix = 0;
  long saved_indent = -1;
  int i = 0;
  int n;
  BIO * bio = ((void *)0);
  if (constructed & 32)
    p = "cons: ";
  else
    p = "prim: ";
  if (constructed != (32 | 1)) {
    n = snprintf(str, (sizeof((str))), "%5ld:d=%-2d hl=%ld l=%4ld %s", offset, depth, (long)hl, len, p);
  } else {
    n = snprintf(str, (sizeof((str))), "%5ld:d=%-2d hl=%ld l=inf  %s", offset, depth, (long)hl, p);
  }
  if (n <= 0 || (size_t)n >= (sizeof((str))))
    goto err;
  if (bp != ((void *)0)) {
    if (BIO_ctrl((bp), 79, 0, (void *)(str)) <= 0) {
      if ((bio = BIO_new(BIO_f_prefix())) == ((void *)0) || (bp = BIO_push(bio, bp)) == ((void *)0))
        goto err;
      pop_f_prefix = 1;
    }
    saved_indent = BIO_ctrl((bp), 81, 0, ((void *)0));
    if (BIO_ctrl((bp), 79, 0, (void *)(str)) <= 0 || BIO_ctrl((bp), 80, (indent), ((void *)0)) <= 0)
      goto err;
  }
  p = str;
  if ((xclass & 192) == 192)
    snprintf(str, (sizeof((str))), "priv [ %d ] ", tag);
  else
    if ((xclass & 128) == 128)
      snprintf(str, (sizeof((str))), "cont [ %d ]", tag);
    else
      if ((xclass & 64) == 64)
        snprintf(str, (sizeof((str))), "appl [ %d ]", tag);
      else
        if (tag > 30)
          snprintf(str, (sizeof((str))), "<ASN1 %d>", tag);
        else
          p = ASN1_tag2str(tag);
  i = (BIO_printf(bp, "%-18s", p) > 0);
  err:
  if (saved_indent >= 0)
    BIO_ctrl((bp), 80, (saved_indent), ((void *)0));
  if (pop_f_prefix)
    BIO_pop(bp);
  BIO_free(bio);
  return i;
}

c_fn int ASN1_parse(BIO * bp, const unsigned char * pp, long len, int indent) {
  return asn1_parse2(bp, &pp, len, 0, 0, indent, 0);
}

c_fn int ASN1_parse_dump(BIO * bp, const unsigned char * pp, long len, int indent, int dump) {
  return asn1_parse2(bp, &pp, len, 0, 0, indent, dump);
}

c_fn static int asn1_parse2(BIO * bp, const unsigned char * * pp, long length, int offset, int depth, int indent, int dump) {
  const unsigned char * p;
  const unsigned char * ep;
  const unsigned char * tot;
  const unsigned char * op;
  const unsigned char * opp;
  long len;
  int tag;
  int xclass;
  int ret = 0;
  int nl;
  int hl;
  int j;
  int r;
  ASN1_OBJECT * o = ((void *)0);
  ASN1_OCTET_STRING * os = ((void *)0);
  ASN1_INTEGER * ai = ((void *)0);
  ASN1_ENUMERATED * ae = ((void *)0);
  int dump_indent;
  int dump_cont = 0;
  if (depth > 128) {
    BIO_puts(bp, "BAD RECURSION DEPTH\x0a");
    return 0;
  }
  dump_indent = 6;
  p = *pp;
  tot = p + length;
  while (length > 0) {
    op = p;
    j = ASN1_get_object(&p, &len, &tag, &xclass, length);
    if (j & 128) {
      BIO_puts(bp, "Error in encoding\x0a");
      goto end;
    }
    hl = (int)(p - op);
    length -= hl;
    if (!asn1_print_info(bp, (long)offset + (long)(op - *pp), depth, hl, len, tag, xclass, j, (indent) ? depth : 0))
      goto end;
    if (j & 32) {
      const unsigned char * sp = p;
      ep = p + len;
      if (BIO_write(bp, "\x0a", 1) <= 0)
        goto end;
      if (len > length) {
        BIO_printf(bp, "length is greater than %ld\x0a", length);
        goto end;
      }
      if ((j == 33) && (len == 0)) {
        for (; ; ) {
          r = asn1_parse2(bp, &p, (long)(tot - p), offset + (int)(p - *pp), depth + 1, indent, dump);
          if (r == 0)
            goto end;
          if ((r == 2) || (p >= tot)) {
            len = (long)(p - sp);
            break;
          }
        }
      } else {
        long tmp = len;
        while (p < ep) {
          sp = p;
          r = asn1_parse2(bp, &p, tmp, offset + (int)(p - *pp), depth + 1, indent, dump);
          if (r == 0)
            goto end;
          tmp -= (long)(p - sp);
        }
      }
    } else
      if (xclass != 0) {
        p += len;
        if (BIO_write(bp, "\x0a", 1) <= 0)
          goto end;
      } else {
        nl = 0;
        if ((tag == 19) || (tag == 20) || (tag == 22) || (tag == 26) || (tag == 18) || (tag == 12) || (tag == 23) || (tag == 24)) {
          if (BIO_write(bp, ":", 1) <= 0)
            goto end;
          if ((len > 0) && BIO_write(bp, (const char *)p, (int)len) != (int)len)
            goto end;
        } else
          if (tag == 6) {
            opp = op;
            if (d2i_ASN1_OBJECT(&o, &opp, len + hl) != ((void *)0)) {
              if (BIO_write(bp, ":", 1) <= 0)
                goto end;
              i2a_ASN1_OBJECT(bp, o);
            } else {
              if (BIO_puts(bp, ":BAD OBJECT") <= 0)
                goto end;
              dump_cont = 1;
            }
          } else
            if (tag == 1) {
              if (len != 1) {
                if (BIO_puts(bp, ":BAD BOOLEAN") <= 0)
                  goto end;
                dump_cont = 1;
              }
              if (len > 0)
                BIO_printf(bp, ":%u", p[0]);
            } else
              if (tag == 30) {
              } else
                if (tag == 4) {
                  int i;
                  int printable = 1;
                  opp = op;
                  os = d2i_ASN1_OCTET_STRING(((void *)0), &opp, len + hl);
                  if (os != ((void *)0) && os->length > 0) {
                    opp = os->data;
                    for (i = 0; i < os->length; i++) {
                      if (((opp[i] < ' ') && (opp[i] != '\x0a') && (opp[i] != '\x0d') && (opp[i] != '\x09')) || (opp[i] > '~')) {
                        printable = 0;
                        break;
                      }
                    }
                    if (printable) {
                      if (BIO_write(bp, ":", 1) <= 0)
                        goto end;
                      if (BIO_write(bp, (const char *)opp, os->length) <= 0)
                        goto end;
                    } else
                      if (!dump) {
                        if (BIO_write(bp, "[HEX DUMP]:", 11) <= 0)
                          goto end;
                        for (i = 0; i < os->length; i++) {
                          if (BIO_printf(bp, "%02X", opp[i]) <= 0)
                            goto end;
                        }
                      } else {
                        if (!nl) {
                          if (BIO_write(bp, "\x0a", 1) <= 0)
                            goto end;
                        }
                        if (BIO_dump_indent(bp, (const char *)opp, ((dump == -1 || dump > os->length) ? os->length : dump), dump_indent) <= 0)
                          goto end;
                        nl = 1;
                      }
                  }
                  ASN1_OCTET_STRING_free(os);
                  os = ((void *)0);
                } else
                  if (tag == 2) {
                    int i;
                    opp = op;
                    ai = d2i_ASN1_INTEGER(((void *)0), &opp, len + hl);
                    if (ai != ((void *)0)) {
                      if (BIO_write(bp, ":", 1) <= 0)
                        goto end;
                      if (ai->type == (2 | 256))
                        if (BIO_write(bp, "-", 1) <= 0)
                          goto end;
                      for (i = 0; i < ai->length; i++) {
                        if (BIO_printf(bp, "%02X", ai->data[i]) <= 0)
                          goto end;
                      }
                      if (ai->length == 0) {
                        if (BIO_write(bp, "00", 2) <= 0)
                          goto end;
                      }
                    } else {
                      if (BIO_puts(bp, ":BAD INTEGER") <= 0)
                        goto end;
                      dump_cont = 1;
                    }
                    ASN1_INTEGER_free(ai);
                    ai = ((void *)0);
                  } else
                    if (tag == 10) {
                      int i;
                      opp = op;
                      ae = d2i_ASN1_ENUMERATED(((void *)0), &opp, len + hl);
                      if (ae != ((void *)0)) {
                        if (BIO_write(bp, ":", 1) <= 0)
                          goto end;
                        if (ae->type == (10 | 256))
                          if (BIO_write(bp, "-", 1) <= 0)
                            goto end;
                        for (i = 0; i < ae->length; i++) {
                          if (BIO_printf(bp, "%02X", ae->data[i]) <= 0)
                            goto end;
                        }
                        if (ae->length == 0) {
                          if (BIO_write(bp, "00", 2) <= 0)
                            goto end;
                        }
                      } else {
                        if (BIO_puts(bp, ":BAD ENUMERATED") <= 0)
                          goto end;
                        dump_cont = 1;
                      }
                      ASN1_ENUMERATED_free(ae);
                      ae = ((void *)0);
                    } else
                      if (len > 0 && dump) {
                        if (!nl) {
                          if (BIO_write(bp, "\x0a", 1) <= 0)
                            goto end;
                        }
                        if (BIO_dump_indent(bp, (const char *)p, ((dump == -1 || dump > len) ? len : dump), dump_indent) <= 0)
                          goto end;
                        nl = 1;
                      }
        if (dump_cont) {
          int i;
          const unsigned char * tmp = op + hl;
          if (BIO_puts(bp, ":[") <= 0)
            goto end;
          for (i = 0; i < len; i++) {
            if (BIO_printf(bp, "%02X", tmp[i]) <= 0)
              goto end;
          }
          if (BIO_puts(bp, "]") <= 0)
            goto end;
          dump_cont = 0;
        }
        if (!nl) {
          if (BIO_write(bp, "\x0a", 1) <= 0)
            goto end;
        }
        p += len;
        if ((tag == 0) && (xclass == 0)) {
          ret = 2;
          goto end;
        }
      }
    length -= len;
  }
  ret = 1;
  end:
  ASN1_OBJECT_free(o);
  ASN1_OCTET_STRING_free(os);
  ASN1_INTEGER_free(ai);
  ASN1_ENUMERATED_free(ae);
  *pp = p;
  return ret;
}

c_fn const char * ASN1_tag2str(int tag) {
  static const char *const tag2str[31] = {
    "EOC", "BOOLEAN", "INTEGER", "BIT STRING", "OCTET STRING", "NULL", "OBJECT", "OBJECT DESCRIPTOR",
    "EXTERNAL", "REAL", "ENUMERATED", "<ASN1 11>", "UTF8STRING", "<ASN1 13>", "<ASN1 14>", "<ASN1 15>",
    "SEQUENCE", "SET", "NUMERICSTRING", "PRINTABLESTRING", "T61STRING", "VIDEOTEXSTRING", "IA5STRING", "UTCTIME",
    "GENERALIZEDTIME", "GRAPHICSTRING", "VISIBLESTRING", "GENERALSTRING", "UNIVERSALSTRING", "<ASN1 29>", "BMPSTRING"
  };
  if ((tag == (2 | 256)) || (tag == (10 | 256)))
    tag &= ~256;
  if (tag < 0 || tag > 30)
    return "(unknown)";
  return tag2str[tag];
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.Asn1Parse
