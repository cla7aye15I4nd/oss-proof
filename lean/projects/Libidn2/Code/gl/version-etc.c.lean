import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.VersionEtc

open C99

c_tu_begin sourceTU "gl/version-etc.c"

c_include "stdarg.h"


c_fwd struct __va_list_tag;

c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_global extern FILE * stdout;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_proto extern int printf(const char * __format, ...);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_global extern const char version_etc_copyright[];

c_proto extern void version_etc_arn(FILE * stream, const char * command_name, const char * package, const char * version, const char *const * authors, size_t n_authors);

c_proto extern void version_etc_ar(FILE * stream, const char * command_name, const char * package, const char * version, const char *const * authors);

c_proto extern void version_etc_va(FILE * stream, const char * command_name, const char * package, const char * version, va_list authors);

c_proto extern void version_etc(FILE * stream, const char * command_name, const char * package, const char * version, ...);

c_proto extern void emit_bug_reporting_address(void);

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_pp "extern char * dcngettext(const char *, const char *, const char *, unsigned long, int) __attribute__((nothrow));"
c_proto extern char * dcngettext(const char * __domainname, const char * __msgid1, const char * __msgid2, unsigned long __n, int __category);

c_fn static inline const char * pgettext_aux(const char * domain, const char * msg_ctxt_id, const char * msgid, int category) {
  const char * translation = dcgettext(domain, msg_ctxt_id, category);
  if (translation == msg_ctxt_id)
    return msgid;
  else
    return translation;
}

c_fn static inline const char * npgettext_aux(const char * domain, const char * msg_ctxt_id, const char * msgid, const char * msgid_plural, unsigned long n, int category) {
  const char * translation = dcngettext(domain, msg_ctxt_id, msgid_plural, n, category);
  if (translation == msg_ctxt_id || translation == msgid_plural)
    return (n == 1 ? msgid : msgid_plural);
  else
    return translation;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto extern void free(void * arg0);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"

c_fn static inline const char * dcpgettext_expr(const char * domain, const char * msgctxt, const char * msgid, int category) {
  size_t msgctxt_len = strlen(msgctxt) + 1;
  size_t msgid_len = strlen(msgid) + 1;
  const char * translation;
  char buf[1024];
  char * msg_ctxt_id = (msgctxt_len + msgid_len <= (sizeof((buf))) ? buf : (char *)malloc(msgctxt_len + msgid_len));
  if (msg_ctxt_id != ((void *)0)) {
    memcpy(msg_ctxt_id, msgctxt, msgctxt_len - 1);
    msg_ctxt_id[msgctxt_len - 1] = '\x04';
    memcpy(msg_ctxt_id + msgctxt_len, msgid, msgid_len);
    translation = dcgettext(domain, msg_ctxt_id, category);
    int found_translation = (translation != msg_ctxt_id);
    if (msg_ctxt_id != buf)
      free(msg_ctxt_id);
    if (found_translation)
      return translation;
  }
  return msgid;
}

c_fn static inline const char * dcnpgettext_expr(const char * domain, const char * msgctxt, const char * msgid, const char * msgid_plural, unsigned long n, int category) {
  size_t msgctxt_len = strlen(msgctxt) + 1;
  size_t msgid_len = strlen(msgid) + 1;
  const char * translation;
  char buf[1024];
  char * msg_ctxt_id = (msgctxt_len + msgid_len <= (sizeof((buf))) ? buf : (char *)malloc(msgctxt_len + msgid_len));
  if (msg_ctxt_id != ((void *)0)) {
    memcpy(msg_ctxt_id, msgctxt, msgctxt_len - 1);
    msg_ctxt_id[msgctxt_len - 1] = '\x04';
    memcpy(msg_ctxt_id + msgctxt_len, msgid, msgid_len);
    translation = dcngettext(domain, msg_ctxt_id, msgid_plural, n, category);
    int found_translation = !(translation == msg_ctxt_id || translation == msgid_plural);
    if (msg_ctxt_id != buf)
      free(msg_ctxt_id);
    if (found_translation)
      return translation;
  }
  return (n == 1 ? msgid : msgid_plural);
}

c_enum { COPYRIGHT_YEAR = 2026 };

c_fn void version_etc_arn(FILE * stream, const char * command_name, const char * package, const char * version, const char *const * authors, size_t n_authors) {
  if (command_name)
    fprintf(stream, "%s (%s) %s\x0a", command_name, package, version);
  else
    fprintf(stream, "%s %s\x0a", package, version);
  fprintf(stream, version_etc_copyright, dcgettext("gnulib", "(C)", 5), COPYRIGHT_YEAR);
  fputs("\x0a", stream);
  fprintf(stream, dcgettext("gnulib", "License GPLv3+: GNU GPL version 3 or later <%s>.\x0aThis is free software: you are free to change and redistribute it.\x0aThere is NO WARRANTY, to the extent permitted by law.\x0a", 5), "https://gnu.org/licenses/gpl.html");
  fputs("\x0a", stream);
  switch (n_authors) {
  case 0:
    break;
  case 1:
    fprintf(stream, dcgettext("gnulib", "Written by %s.\x0a", 5), authors[0]);
  break;
  case 2:
    fprintf(stream, dcgettext("gnulib", "Written by %s and %s.\x0a", 5), authors[0], authors[1]);
  break;
  case 3:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, and %s.\x0a", 5), authors[0], authors[1], authors[2]);
  break;
  case 4:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0aand %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3]);
  break;
  case 5:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, and %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4]);
  break;
  case 6:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, %s, and %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4], authors[5]);
  break;
  case 7:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, %s, %s, and %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4], authors[5], authors[6]);
  break;
  case 8:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, %s, %s, %s,\x0aand %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4], authors[5], authors[6], authors[7]);
  break;
  case 9:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, %s, %s, %s,\x0a%s, and %s.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4], authors[5], authors[6], authors[7], authors[8]);
  break;
  default:
    fprintf(stream, dcgettext("gnulib", "Written by %s, %s, %s,\x0a%s, %s, %s, %s,\x0a%s, %s, and others.\x0a", 5), authors[0], authors[1], authors[2], authors[3], authors[4], authors[5], authors[6], authors[7], authors[8]);
  break;
  }
}

c_fn void version_etc_ar(FILE * stream, const char * command_name, const char * package, const char * version, const char *const * authors) {
  size_t n_authors;
  for (n_authors = 0; authors[n_authors]; n_authors++)
    ;
  version_etc_arn(stream, command_name, package, version, authors, n_authors);
}

c_fn void version_etc_va(FILE * stream, const char * command_name, const char * package, const char * version, va_list authors) {
  size_t n_authors;
  const char * authtab[10];
  for (n_authors = 0; n_authors < 10 && (authtab[n_authors] = va_arg(authors, const char *)) != ((void *)0); n_authors++)
    ;
  version_etc_arn(stream, command_name, package, version, authtab, n_authors);
}

c_fn void version_etc(FILE * stream, const char * command_name, const char * package, const char * version, ...) {
  va_list authors;
  __builtin_va_start(authors, version);
  version_etc_va(stream, command_name, package, version, authors);
  __builtin_va_end(authors);
}

c_fn void emit_bug_reporting_address(void) {
  fputs("\x0a", stdout);
  printf(dcgettext("gnulib", "Report bugs to: %s\x0a", 5), "help-libidn@gnu.org");
  printf(dcgettext("gnulib", "%s home page: <%s>\x0a", 5), "Libidn2", "https://www.gnu.org/software/libidn/#libidn2");
  printf(dcgettext("gnulib", "General help using GNU software: <%s>\x0a", 5), "https://www.gnu.org/gethelp/");
}

c_tu_end sourceTU

end Libidn2.Gl.VersionEtc
