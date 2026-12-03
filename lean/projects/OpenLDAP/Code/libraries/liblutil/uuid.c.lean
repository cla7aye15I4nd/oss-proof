import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Uuid

open C99

c_tu_begin sourceTU "libraries/liblutil/uuid.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned char uuid_t[16];

c_proto extern void uuid_generate(unsigned char * out);

c_proto extern void uuid_unparse_lower(const unsigned char * uu, char * out);

c_proto extern size_t lutil_uuidstr(char * buf, size_t len);

c_proto extern int lutil_uuidstr_from_normalized(char * uuid, size_t uuidlen, char * buf, size_t buflen);

c_fn size_t lutil_uuidstr(char * buf, size_t len) {
  uuid_t uu;
  if (buf == ((void *)0) || len < 37) {
    return 0;
  }
  uuid_generate(uu);
  uuid_unparse_lower(uu, buf);
  return strlen(buf);
}

c_fn int lutil_uuidstr_from_normalized(char * uuid, size_t uuidlen, char * buf, size_t buflen) {
  unsigned char nibble;
  int i;
  int d = 0;
  ((void)(sizeof(((uuid != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (uuid != ((void *)0)) { } else __assert_fail("uuid != NULL", "uuid.c", 397, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "uuid.c", 398, __PRETTY_FUNCTION__); }));
  if (uuidlen != 16)
    return -1;
  if (buflen < 36)
    return -1;
  for (i = 0; i < 16; i++) {
    if (i == 4 || i == 6 || i == 8 || i == 10) {
      buf[(i << 1) + d] = '-';
      d += 1;
    }
    nibble = (uuid[i] >> 4) & 15;
    if (nibble < 10) {
      buf[(i << 1) + d] = nibble + '0';
    } else {
      buf[(i << 1) + d] = nibble - 10 + 'a';
    }
    nibble = (uuid[i]) & 15;
    if (nibble < 10) {
      buf[(i << 1) + d + 1] = nibble + '0';
    } else {
      buf[(i << 1) + d + 1] = nibble - 10 + 'a';
    }
  }
  if (buflen > 36)
    buf[36] = '\x00';
  return 36;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Uuid
