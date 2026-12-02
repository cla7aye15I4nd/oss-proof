import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssLog

open C99

c_tu_begin sourceTU "crypto/bio/bss_log.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_proto extern void closelog(void);

c_proto extern void openlog(const char * __ident, int __option, int __facility);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

c_proto static int slg_write(BIO * h, const char * buf, int num);

c_proto static int slg_puts(BIO * h, const char * str);

c_proto static long slg_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int slg_new(BIO * h);

c_proto static int slg_free(BIO * data);

c_proto static void xopenlog(BIO * bp, char * name, int level);

c_proto static void xsyslog(BIO * bp, int priority, const char * string);

c_proto static void xcloselog(BIO * bp);

c_global static const BIO_METHOD methods_slg = {
  (1 | 1024), "syslog", bwrite_conv, slg_write, ((void *)0), ((void *)0), slg_puts, ((void *)0),
  slg_ctrl, slg_new, slg_free, ((void *)0)
};

c_fn const BIO_METHOD * BIO_s_log(void) {
  return &methods_slg;
}

c_fn static int slg_new(BIO * bi) {
  bi->init = 1;
  bi->num = 0;
  bi->ptr = ((void *)0);
  xopenlog(bi, "application", (3 << 3));
  return 1;
}

c_fn static int slg_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  xcloselog(a);
  return 1;
}

c_struct c2lean_anon_1 {
  int strl;
  char str[10];
  int log_level;
};

c_fn static int slg_write(BIO * b, const char * in, int inl) {
  int ret = inl;
  char * buf;
  char * pp;
  int priority;
  int i;
  static const struct c2lean_anon_1 mapping[20] = {
    { 6, "PANIC ", 0 }, { 6, "EMERG ", 0 }, { 4, "EMR ", 0 }, { 6, "ALERT ", 1 }, { 4, "ALR ", 1 }, { 5, "CRIT ", 2 }, { 4, "CRI ", 2 }, { 6, "ERROR ", 3 },
    { 4, "ERR ", 3 }, { 8, "WARNING ", 4 }, { 5, "WARN ", 4 }, { 4, "WAR ", 4 }, { 7, "NOTICE ", 5 }, { 5, "NOTE ", 5 }, { 4, "NOT ", 5 }, { 5, "INFO ", 6 },
    { 4, "INF ", 6 }, { 6, "DEBUG ", 7 }, { 4, "DBG ", 7 }, { 0, "", 3 }
  };
  if (inl < 0)
    return 0;
  if ((buf = CRYPTO_malloc(inl + 1, "crypto/bio/bss_log.c", 161)) == ((void *)0))
    return 0;
  memcpy(buf, in, inl);
  buf[inl] = '\x00';
  i = 0;
  while (strncmp(buf, mapping[i].str, mapping[i].strl) != 0)
    i++;
  priority = mapping[i].log_level;
  pp = buf + mapping[i].strl;
  xsyslog(b, priority, pp);
  CRYPTO_free(buf, "crypto/bio/bss_log.c", 174);
  return ret;
}

c_fn static long slg_ctrl(BIO * b, int cmd, long num, void * ptr) {
  switch (cmd) {
  case 4:
    xcloselog(b);
  xopenlog(b, ptr, num);
  break;
  default:
    break;
  }
  return 0;
}

c_fn static int slg_puts(BIO * bp, const char * str) {
  int n;
  int ret;
  n = strlen(str);
  ret = slg_write(bp, str, n);
  return ret;
}

c_fn static void xopenlog(BIO * bp, char * name, int level) {
  openlog(name, 1 | 2, level);
}

c_fn static void xsyslog(BIO * bp, int priority, const char * string) {
  syslog(priority, "%s", string);
}

c_fn static void xcloselog(BIO * bp) {
  closelog();
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssLog
