import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Base64

open C99

c_tu_begin sourceTU "libraries/liblutil/base64.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_proto extern int lutil_b64_ntop(const unsigned char * arg0, size_t arg1, char * arg2, size_t arg3);

c_proto extern int lutil_b64_pton(const char * arg0, unsigned char * arg1, size_t arg2);

c_global static const char Base64[65] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

c_global static const char Pad64 = '=';

c_fn int lutil_b64_ntop(const unsigned char * src, size_t srclength, char * target, size_t targsize) {
  size_t datalength = 0;
  unsigned char input[3];
  unsigned char output[4];
  size_t i;
  while (2 < srclength) {
    input[0] = *src++;
    input[1] = *src++;
    input[2] = *src++;
    srclength -= 3;
    output[0] = input[0] >> 2;
    output[1] = ((input[0] & 3) << 4) + (input[1] >> 4);
    output[2] = ((input[1] & 15) << 2) + (input[2] >> 6);
    output[3] = input[2] & 63;
    ((void)(sizeof(((output[0] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[0] < 64) { } else __assert_fail("output[0] < 64", "base64.c", 139, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((output[1] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[1] < 64) { } else __assert_fail("output[1] < 64", "base64.c", 140, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((output[2] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[2] < 64) { } else __assert_fail("output[2] < 64", "base64.c", 141, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((output[3] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[3] < 64) { } else __assert_fail("output[3] < 64", "base64.c", 142, __PRETTY_FUNCTION__); }));
    if (datalength + 4 > targsize)
      return (-1);
    target[datalength++] = Base64[output[0]];
    target[datalength++] = Base64[output[1]];
    target[datalength++] = Base64[output[2]];
    target[datalength++] = Base64[output[3]];
  }
  if (0 != srclength) {
    input[0] = input[1] = input[2] = '\x00';
    for (i = 0; i < srclength; i++)
      input[i] = *src++;
    output[0] = input[0] >> 2;
    output[1] = ((input[0] & 3) << 4) + (input[1] >> 4);
    output[2] = ((input[1] & 15) << 2) + (input[2] >> 6);
    ((void)(sizeof(((output[0] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[0] < 64) { } else __assert_fail("output[0] < 64", "base64.c", 162, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((output[1] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[1] < 64) { } else __assert_fail("output[1] < 64", "base64.c", 163, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((output[2] < 64) ? 1 : 0))), __c_stmt_expr({ if (output[2] < 64) { } else __assert_fail("output[2] < 64", "base64.c", 164, __PRETTY_FUNCTION__); }));
    if (datalength + 4 > targsize)
      return (-1);
    target[datalength++] = Base64[output[0]];
    target[datalength++] = Base64[output[1]];
    if (srclength == 1)
      target[datalength++] = Pad64;
    else
      target[datalength++] = Base64[output[2]];
    target[datalength++] = Pad64;
  }
  if (datalength >= targsize)
    return (-1);
  target[datalength] = '\x00';
  return (datalength);
}

c_fn int lutil_b64_pton(const char * src, unsigned char * target, size_t targsize) {
  int tarindex;
  int state;
  int ch;
  char * pos;
  state = 0;
  tarindex = 0;
  while ((ch = *src++) != '\x00') {
    if ((((ch) & ~127) == 0) && ((*__ctype_b_loc())[(int)((ch))] & (unsigned short)_ISspace))
      continue;
    if (ch == Pad64)
      break;
    pos = strchr(Base64, ch);
    if (pos == 0)
      return (-1);
    switch (state) {
    case 0:
      if (target) {
        if ((size_t)tarindex >= targsize)
          return (-1);
        target[tarindex] = (pos - Base64) << 2;
      }
    state = 1;
    break;
    case 1:
      if (target) {
        if ((size_t)tarindex + 1 >= targsize)
          return (-1);
        target[tarindex] |= (pos - Base64) >> 4;
        target[tarindex + 1] = ((pos - Base64) & 15) << 4;
      }
    tarindex++;
    state = 2;
    break;
    case 2:
      if (target) {
        if ((size_t)tarindex + 1 >= targsize)
          return (-1);
        target[tarindex] |= (pos - Base64) >> 2;
        target[tarindex + 1] = ((pos - Base64) & 3) << 6;
      }
    tarindex++;
    state = 3;
    break;
    case 3:
      if (target) {
        if ((size_t)tarindex >= targsize)
          return (-1);
        target[tarindex] |= (pos - Base64);
      }
    tarindex++;
    state = 0;
    break;
    default:
      abort();
    }
  }
  if (ch == Pad64) {
    ch = *src++;
    switch (state) {
    case 0:
    case 1:
      return (-1);
    case 2:
      for ((void)((void *)0); ch != '\x00'; ch = *src++)
        if (!((((ch) & ~127) == 0) && ((*__ctype_b_loc())[(int)((ch))] & (unsigned short)_ISspace)))
          break;
    if (ch != Pad64)
      return (-1);
    ch = *src++;
    case 3:
      for ((void)((void *)0); ch != '\x00'; ch = *src++)
        if (!((((ch) & ~127) == 0) && ((*__ctype_b_loc())[(int)((ch))] & (unsigned short)_ISspace)))
          return (-1);
    if (target && target[tarindex] != 0)
      return (-1);
    }
  } else {
    if (state != 0)
      return (-1);
  }
  return (tarindex);
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Base64
