import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnigbrk.UlcGraphemeBreaks

open C99

c_tu_begin sourceTU "lib/unigbrk/ulc-grapheme-breaks.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_proto extern void u8_grapheme_breaks(const uint8_t * s, size_t n, char * p);

c_proto extern void ulc_grapheme_breaks(const char * s, size_t n, char * p);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_pp "inline"
c_fn _Bool libunistring_c_isalnum(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isalpha(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isascii(int c) {
  switch (c) {
  case ' ':
  case '\x07':
  case '\x08':
  case '\x0c':
  case '\x0a':
  case '\x0d':
  case '\x09':
  case '\x0b':
  case '\x00':
  case '\x01':
  case '\x02':
  case '\x03':
  case '\x04':
  case '\x05':
  case '\x06':
  case '\x0e':
  case '\x0f':
  case '\x10':
  case '\x11':
  case '\x12':
  case '\x13':
  case '\x14':
  case '\x15':
  case '\x16':
  case '\x17':
  case '\x18':
  case '\x19':
  case '\x1a':
  case '\x1b':
  case '\x1c':
  case '\x1d':
  case '\x1e':
  case '\x1f':
  case '\x7f':
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isblank(int c) {
  return c == ' ' || c == '\x09';
}

c_pp "inline"
c_fn _Bool libunistring_c_iscntrl(int c) {
  switch (c) {
  case '\x07':
  case '\x08':
  case '\x0c':
  case '\x0a':
  case '\x0d':
  case '\x09':
  case '\x0b':
  case '\x00':
  case '\x01':
  case '\x02':
  case '\x03':
  case '\x04':
  case '\x05':
  case '\x06':
  case '\x0e':
  case '\x0f':
  case '\x10':
  case '\x11':
  case '\x12':
  case '\x13':
  case '\x14':
  case '\x15':
  case '\x16':
  case '\x17':
  case '\x18':
  case '\x19':
  case '\x1a':
  case '\x1b':
  case '\x1c':
  case '\x1d':
  case '\x1e':
  case '\x1f':
  case '\x7f':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isdigit(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isgraph(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_islower(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isprint(int c) {
  switch (c) {
  case ' ':
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_ispunct(int c) {
  switch (c) {
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isspace(int c) {
  switch (c) {
  case ' ':
  case '\x09':
  case '\x0a':
  case '\x0b':
  case '\x0c':
  case '\x0d':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isupper(int c) {
  switch (c) {
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isxdigit(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn int libunistring_c_tolower(int c) {
  switch (c) {
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return c - 'A' + 'a';
  default:
    return c;
  }
}

c_pp "inline"
c_fn int libunistring_c_toupper(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
    return c - 'a' + 'A';
  default:
    return c;
  }
}

c_pp "extern int libunistring_c_strcasecmp(const char *, const char *) __attribute__((pure));"
c_proto extern int libunistring_c_strcasecmp(const char * s1, const char * s2);

c_fn static inline int strcaseeq9(const char * s1, const char * s2) {
  return libunistring_c_strcasecmp(s1 + 9, s2 + 9) == 0;
}

c_fn static inline int strcaseeq8(const char * s1, const char * s2, char s28) {
  if ((libunistring_c_isupper(s28) ? ((s1[8]) & ~32) == (s28) : (s1[8]) == (s28))) {
    if (s28 == 0)
      return 1;
    else
      return strcaseeq9(s1, s2);
  } else
    return 0;
}

c_fn static inline int strcaseeq7(const char * s1, const char * s2, char s27, char s28) {
  if ((libunistring_c_isupper(s27) ? ((s1[7]) & ~32) == (s27) : (s1[7]) == (s27))) {
    if (s27 == 0)
      return 1;
    else
      return strcaseeq8(s1, s2, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq6(const char * s1, const char * s2, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s26) ? ((s1[6]) & ~32) == (s26) : (s1[6]) == (s26))) {
    if (s26 == 0)
      return 1;
    else
      return strcaseeq7(s1, s2, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq5(const char * s1, const char * s2, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s25) ? ((s1[5]) & ~32) == (s25) : (s1[5]) == (s25))) {
    if (s25 == 0)
      return 1;
    else
      return strcaseeq6(s1, s2, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq4(const char * s1, const char * s2, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s24) ? ((s1[4]) & ~32) == (s24) : (s1[4]) == (s24))) {
    if (s24 == 0)
      return 1;
    else
      return strcaseeq5(s1, s2, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq3(const char * s1, const char * s2, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s23) ? ((s1[3]) & ~32) == (s23) : (s1[3]) == (s23))) {
    if (s23 == 0)
      return 1;
    else
      return strcaseeq4(s1, s2, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq2(const char * s1, const char * s2, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s22) ? ((s1[2]) & ~32) == (s22) : (s1[2]) == (s22))) {
    if (s22 == 0)
      return 1;
    else
      return strcaseeq3(s1, s2, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq1(const char * s1, const char * s2, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s21) ? ((s1[1]) & ~32) == (s21) : (s1[1]) == (s21))) {
    if (s21 == 0)
      return 1;
    else
      return strcaseeq2(s1, s2, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq0(const char * s1, const char * s2, char s20, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s20) ? ((s1[0]) & ~32) == (s20) : (s1[0]) == (s20))) {
    if (s20 == 0)
      return 1;
    else
      return strcaseeq1(s1, s2, s21, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_proto extern const char * locale_charset(void);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern uint8_t * u8_conv_from_encoding(const char * fromcode, enum iconv_ilseq_handler handler, const char * src, size_t srclen, size_t * offsets, uint8_t * resultbuf, size_t * lengthp);

c_fn static int is_utf8_encoding(const char * encoding) {
  if (strcaseeq0(encoding, "UTF-8", 'U', 'T', 'F', '-', '8', 0, 0, 0, 0))
    return 1;
  return 0;
}

c_fn static void ascii_grapheme_breaks(const char * s, size_t n, char * p) {
  p[0] = 1;
  {
    size_t i = 1;
    for (; i < n; i++) {
      _Bool is_ascii = libunistring_c_isprint(s[i]) || libunistring_c_isspace(s[i]);
      p[i] = is_ascii && (s[i] != '\x0a' || s[i - 1] != '\x0d');
    }
  }
}

c_fn void ulc_grapheme_breaks(const char * s, size_t n, char * p) {
  if (n > 0) {
    const char * encoding = locale_charset();
    if (is_utf8_encoding(encoding))
      u8_grapheme_breaks((const uint8_t *)s, n, p);
    else {
      size_t * offsets = (n <= (size_t)-1 / (sizeof(size_t)) ? (size_t *)malloc(n * (sizeof(size_t))) : ((void *)0));
      if (offsets != ((void *)0)) {
        size_t m;
        uint8_t * t = u8_conv_from_encoding(encoding, iconveh_question_mark, s, n, offsets, ((void *)0), &m);
        if (t != ((void *)0)) {
          char * q = (char *)(m > 0 ? malloc(m) : ((void *)0));
          if (m == 0 || q != ((void *)0)) {
            u8_grapheme_breaks(t, m, q);
            memset(p, 0, n);
            {
              size_t i = 0;
              for (; i < n; i++)
                if (offsets[i] != (size_t)(-1))
                  p[i] = q[offsets[i]];
            }
            free(q);
            free(t);
            free(offsets);
            return;
          }
          free(t);
        }
        free(offsets);
      }
      ascii_grapheme_breaks(s, n, p);
    }
  }
}

c_tu_end sourceTU

end Libunistring.LibUnigbrk.UlcGraphemeBreaks
