import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Passwd

open C99

c_tu_begin sourceTU "libraries/liblutil/passwd.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef unsigned int ber_uint_t;

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_typedef unsigned int ac_uint4;

c_struct lutil_MD5Context {
  ber_uint_t buf[4];
  ber_uint_t bits[2];
  unsigned char in[64];
};

c_proto extern void lutil_MD5Init(struct lutil_MD5Context * context);

c_proto extern void lutil_MD5Update(struct lutil_MD5Context * context, const unsigned char * buf, ber_len_t len);

c_proto extern void lutil_MD5Final(unsigned char * digest, struct lutil_MD5Context * context);

c_typedef struct lutil_MD5Context lutil_MD5_CTX;

c_typedef ac_uint4 uint32;

c_typedef struct {
  uint32 state[5];
  uint32 count[2];
  unsigned char buffer[64];
} lutil_SHA1_CTX;

c_proto extern void lutil_SHA1Init(lutil_SHA1_CTX * context);

c_proto extern void lutil_SHA1Update(lutil_SHA1_CTX * context, const unsigned char * data, uint32 len);

c_proto extern void lutil_SHA1Final(unsigned char * digest, lutil_SHA1_CTX * context);

c_proto extern int lutil_b64_ntop(const unsigned char * arg0, size_t arg1, char * arg2, size_t arg3);

c_proto extern int lutil_b64_pton(const char * arg0, unsigned char * arg1, size_t arg2);

c_proto extern int lutil_entropy(unsigned char * buf, ber_len_t nbytes);

c_typedef_fn int LUTIL_PASSWD_CHK_FUNC(const struct berval *, const struct berval *, const struct berval *, const char * *);

c_typedef_fn int LUTIL_PASSWD_HASH_FUNC(const struct berval *, const struct berval *, struct berval *, const char * *);

c_proto extern int lutil_passwd_add(struct berval * scheme, LUTIL_PASSWD_CHK_FUNC * chk_fn, LUTIL_PASSWD_HASH_FUNC * hash_fn);

c_proto extern void lutil_passwd_init(void);

c_proto extern void lutil_passwd_destroy(void);

c_proto extern int lutil_passwd(const struct berval * passwd, const struct berval * cred, const char * * methods, const char * * text);

c_proto extern int lutil_passwd_generate(struct berval * pw, ber_len_t arg1);

c_proto extern int lutil_passwd_hash(const struct berval * passwd, const char * method, struct berval * hash, const char * * text);

c_proto extern int lutil_passwd_scheme(const char * scheme);

c_proto extern int lutil_salt_format(const char * format);

c_proto extern int lutil_passwd_string64(const struct berval * sc, const struct berval * hash, struct berval * b64, const struct berval * salt);

c_global static const unsigned char crypt64[65] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz1234567890./";

c_struct pw_scheme {
  struct berval name;
  LUTIL_PASSWD_CHK_FUNC * chk_fn;
  LUTIL_PASSWD_HASH_FUNC * hash_fn;
};

c_struct pw_slist {
  struct pw_slist * next;
  struct pw_scheme s;
};

c_proto static int chk_md5(const struct berval * arg0, const struct berval * arg1, const struct berval * arg2, const char * * arg3);

c_proto static int chk_smd5(const struct berval * arg0, const struct berval * arg1, const struct berval * arg2, const char * * arg3);

c_proto static int hash_smd5(const struct berval * arg0, const struct berval * arg1, struct berval * arg2, const char * * arg3);

c_proto static int hash_md5(const struct berval * arg0, const struct berval * arg1, struct berval * arg2, const char * * arg3);

c_proto static int chk_ssha1(const struct berval * arg0, const struct berval * arg1, const struct berval * arg2, const char * * arg3);

c_proto static int chk_sha1(const struct berval * arg0, const struct berval * arg1, const struct berval * arg2, const char * * arg3);

c_proto static int hash_sha1(const struct berval * arg0, const struct berval * arg1, struct berval * arg2, const char * * arg3);

c_proto static int hash_ssha1(const struct berval * arg0, const struct berval * arg1, struct berval * arg2, const char * * arg3);

c_global static struct pw_slist * pw_schemes;

c_global static int pw_inited;

c_global static const struct pw_scheme pw_schemes_default[5] = { { { ((sizeof(("{SSHA}"))) - 1), (char *)("{SSHA}") }, chk_ssha1, hash_ssha1 }, { { ((sizeof(("{SHA}"))) - 1), (char *)("{SHA}") }, chk_sha1, hash_sha1 }, { { ((sizeof(("{SMD5}"))) - 1), (char *)("{SMD5}") }, chk_smd5, hash_smd5 }, { { ((sizeof(("{MD5}"))) - 1), (char *)("{MD5}") }, chk_md5, hash_md5 }, { { 0L, ((void *)0) }, ((void *)0), ((void *)0) } };

c_fn int lutil_passwd_add(struct berval * scheme, LUTIL_PASSWD_CHK_FUNC * chk, LUTIL_PASSWD_HASH_FUNC * hash) {
  struct pw_slist * ptr;
  if (!pw_inited)
    lutil_passwd_init();
  ptr = ber_memalloc((sizeof(struct pw_slist)));
  if (!ptr)
    return -1;
  ptr->next = pw_schemes;
  ptr->s.name = *scheme;
  ptr->s.chk_fn = chk;
  ptr->s.hash_fn = hash;
  pw_schemes = ptr;
  return 0;
}

c_fn void lutil_passwd_init(void) {
  struct pw_scheme * s;
  pw_inited = 1;
  for (s = (struct pw_scheme *)pw_schemes_default; s->name.bv_val; s++) {
    if (lutil_passwd_add(&s->name, s->chk_fn, s->hash_fn))
      break;
  }
}

c_fn void lutil_passwd_destroy(void) {
  struct pw_slist * ptr;
  struct pw_slist * next;
  for (ptr = pw_schemes; ptr; ptr = next) {
    next = ptr->next;
    ber_memfree(ptr);
  }
  pw_schemes = ((void *)0);
  pw_inited = 0;
}

c_fn static const struct pw_scheme * get_scheme(const char * scheme) {
  struct pw_slist * pws;
  struct berval bv;
  if (!pw_inited)
    lutil_passwd_init();
  bv.bv_val = strchr(scheme, '}');
  if (!bv.bv_val)
    return ((void *)0);
  bv.bv_len = bv.bv_val - scheme + 1;
  bv.bv_val = (char *)scheme;
  for (pws = pw_schemes; pws; pws = pws->next) {
    if (((&bv)->bv_len < (&pws->s.name)->bv_len ? -1 : ((&bv)->bv_len > (&pws->s.name)->bv_len ? 1 : strncasecmp((&bv)->bv_val, (&pws->s.name)->bv_val, (&bv)->bv_len))) == 0) {
      return &(pws->s);
    }
  }
  return ((void *)0);
}

c_fn int lutil_passwd_scheme(const char * scheme) {
  if (scheme == ((void *)0)) {
    return 0;
  }
  return get_scheme(scheme) != ((void *)0);
}

c_fn static int is_allowed_scheme(const char * scheme, const char * * schemes) {
  int i;
  if (schemes == ((void *)0))
    return 1;
  for (i = 0; schemes[i] != ((void *)0); i++) {
    if (strcasecmp(scheme, schemes[i]) == 0) {
      return 1;
    }
  }
  return 0;
}

c_fn static struct berval * passwd_scheme(const struct pw_scheme * scheme, const struct berval * passwd, struct berval * bv, const char * * allowed) {
  if (!is_allowed_scheme(scheme->name.bv_val, allowed)) {
    return ((void *)0);
  }
  if (passwd->bv_len >= scheme->name.bv_len) {
    if (strncasecmp(passwd->bv_val, scheme->name.bv_val, scheme->name.bv_len) == 0) {
      bv->bv_val = &passwd->bv_val[scheme->name.bv_len];
      bv->bv_len = passwd->bv_len - scheme->name.bv_len;
      return bv;
    }
  }
  return ((void *)0);
}

c_fn int lutil_passwd(const struct berval * passwd, const struct berval * cred, const char * * schemes, const char * * text) {
  struct pw_slist * pws;
  if (text)
    *text = ((void *)0);
  if (cred == ((void *)0) || cred->bv_len == 0 || passwd == ((void *)0) || passwd->bv_len == 0) {
    return -1;
  }
  if (!pw_inited)
    lutil_passwd_init();
  for (pws = pw_schemes; pws; pws = pws->next) {
    if (pws->s.chk_fn) {
      struct berval x;
      struct berval * p = passwd_scheme(&(pws->s), passwd, &x, schemes);
      if (p != ((void *)0)) {
        return (pws->s.chk_fn)(&(pws->s.name), p, cred, text);
      }
    }
  }
  return 1;
}

c_fn int lutil_passwd_generate(struct berval * pw, ber_len_t len) {
  if (len < 1)
    return -1;
  pw->bv_len = len;
  pw->bv_val = ber_memalloc(len + 1);
  if (pw->bv_val == ((void *)0)) {
    pw->bv_len = 0;
    return -1;
  }
  if (lutil_entropy((unsigned char *)pw->bv_val, pw->bv_len) < 0) {
    ber_memfree(pw->bv_val);
    do {
      (pw)->bv_len = 0;
      (pw)->bv_val = ((void *)0);
    } while (0);
    return -1;
  }
  for (len = 0; len < pw->bv_len; len++) {
    pw->bv_val[len] = crypt64[pw->bv_val[len] % ((sizeof((crypt64))) - 1)];
  }
  pw->bv_val[len] = '\x00';
  return 0;
}

c_fn int lutil_passwd_hash(const struct berval * passwd, const char * method, struct berval * hash, const char * * text) {
  const struct pw_scheme * sc = get_scheme(method);
  hash->bv_val = ((void *)0);
  hash->bv_len = 0;
  if (sc == ((void *)0)) {
    if (text)
      *text = "scheme not recognized";
    return -1;
  }
  if (!sc->hash_fn) {
    if (text)
      *text = "scheme provided no hash function";
    return -1;
  }
  if (text)
    *text = ((void *)0);
  return (sc->hash_fn)(&sc->name, passwd, hash, text);
}

c_fn int lutil_passwd_string64(const struct berval * sc, const struct berval * hash, struct berval * b64, const struct berval * salt) {
  int rc;
  struct berval string;
  size_t b64len;
  if (salt) {
    string.bv_len = hash->bv_len + salt->bv_len;
    string.bv_val = ber_memalloc(string.bv_len + 1);
    if (string.bv_val == ((void *)0)) {
      return (-1);
    }
    (memmove(((string.bv_val)), ((hash->bv_val)), ((hash->bv_len))));
    (memmove(((&string.bv_val[hash->bv_len])), ((salt->bv_val)), ((salt->bv_len))));
    string.bv_val[string.bv_len] = '\x00';
  } else {
    string = *hash;
  }
  b64len = (((string.bv_len) + 2) / 3 * 4) + 1;
  b64->bv_len = b64len + sc->bv_len;
  b64->bv_val = ber_memalloc(b64->bv_len + 1);
  if (b64->bv_val == ((void *)0)) {
    if (salt)
      ber_memfree(string.bv_val);
    return (-1);
  }
  (memmove(((b64->bv_val)), ((sc->bv_val)), ((sc->bv_len))));
  rc = lutil_b64_ntop((unsigned char *)string.bv_val, string.bv_len, &b64->bv_val[sc->bv_len], b64len);
  if (salt)
    ber_memfree(string.bv_val);
  if (rc < 0) {
    ber_memfree(b64->bv_val);
    do {
      (b64)->bv_len = 0;
      (b64)->bv_val = ((void *)0);
    } while (0);
    return (-1);
  }
  b64->bv_len = sc->bv_len + rc;
  ((void)(sizeof(((strlen(b64->bv_val) == b64->bv_len) ? 1 : 0))), __c_stmt_expr({ if (strlen(b64->bv_val) == b64->bv_len) { } else __assert_fail("strlen(b64->bv_val) == b64->bv_len", "passwd.c", 450, __PRETTY_FUNCTION__); }));
  return (0);
}

c_fn static int decode_b64_bv(const struct berval * b64, unsigned char * buf, size_t len) {
  char * tmp;
  int rc;
  if (b64->bv_val == ((void *)0) || memchr(b64->bv_val, '\x00', b64->bv_len) != ((void *)0)) {
    return -1;
  }
  tmp = ber_memalloc(b64->bv_len + 1);
  if (tmp == ((void *)0)) {
    return -1;
  }
  (memmove(((tmp)), ((b64->bv_val)), ((b64->bv_len))));
  tmp[b64->bv_len] = '\x00';
  rc = lutil_b64_pton(tmp, buf, len);
  ber_memfree(tmp);
  return rc;
}

c_fn static int chk_ssha1(const struct berval * sc, const struct berval * passwd, const struct berval * cred, const char * * text) {
  lutil_SHA1_CTX SHA1context;
  unsigned char SHA1digest[20];
  int rc;
  unsigned char * orig_pass = ((void *)0);
  size_t decode_len = ((passwd->bv_len) / 4 * 3);
  if (decode_len <= (sizeof((SHA1digest)))) {
    return (-1);
  }
  orig_pass = (unsigned char *)ber_memalloc(decode_len + 1);
  if (orig_pass == ((void *)0))
    return (-1);
  rc = decode_b64_bv(passwd, orig_pass, decode_len);
  if (rc <= (int)((sizeof((SHA1digest))))) {
    ber_memfree(orig_pass);
    return (-1);
  }
  lutil_SHA1Init(&SHA1context);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)cred->bv_val, cred->bv_len);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)&orig_pass[(sizeof((SHA1digest)))], rc - (sizeof((SHA1digest))));
  lutil_SHA1Final(SHA1digest, &SHA1context);
  rc = memcmp((char *)orig_pass, (char *)SHA1digest, (sizeof((SHA1digest))));
  ber_memfree(orig_pass);
  return rc ? (-1) : (0);
}

c_fn static int chk_sha1(const struct berval * sc, const struct berval * passwd, const struct berval * cred, const char * * text) {
  lutil_SHA1_CTX SHA1context;
  unsigned char SHA1digest[20];
  int rc;
  unsigned char * orig_pass = ((void *)0);
  size_t decode_len = ((passwd->bv_len) / 4 * 3);
  if (decode_len < (sizeof((SHA1digest)))) {
    return (-1);
  }
  orig_pass = (unsigned char *)ber_memalloc(decode_len + 1);
  if (orig_pass == ((void *)0))
    return (-1);
  rc = decode_b64_bv(passwd, orig_pass, decode_len);
  if (rc != (sizeof((SHA1digest)))) {
    ber_memfree(orig_pass);
    return (-1);
  }
  lutil_SHA1Init(&SHA1context);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)cred->bv_val, cred->bv_len);
  lutil_SHA1Final(SHA1digest, &SHA1context);
  rc = memcmp((char *)orig_pass, (char *)SHA1digest, (sizeof((SHA1digest))));
  ber_memfree(orig_pass);
  return rc ? (-1) : (0);
}

c_fn static int chk_smd5(const struct berval * sc, const struct berval * passwd, const struct berval * cred, const char * * text) {
  lutil_MD5_CTX MD5context;
  unsigned char MD5digest[16];
  int rc;
  unsigned char * orig_pass = ((void *)0);
  size_t decode_len = ((passwd->bv_len) / 4 * 3);
  if (decode_len <= (sizeof((MD5digest)))) {
    return (-1);
  }
  orig_pass = (unsigned char *)ber_memalloc(decode_len + 1);
  if (orig_pass == ((void *)0))
    return (-1);
  rc = decode_b64_bv(passwd, orig_pass, decode_len);
  if (rc <= (int)((sizeof((MD5digest))))) {
    ber_memfree(orig_pass);
    return (-1);
  }
  lutil_MD5Init(&MD5context);
  lutil_MD5Update(&MD5context, (const unsigned char *)cred->bv_val, cred->bv_len);
  lutil_MD5Update(&MD5context, &orig_pass[(sizeof((MD5digest)))], rc - (sizeof((MD5digest))));
  lutil_MD5Final(MD5digest, &MD5context);
  rc = memcmp((char *)orig_pass, (char *)MD5digest, (sizeof((MD5digest))));
  ber_memfree(orig_pass);
  return rc ? (-1) : (0);
}

c_fn static int chk_md5(const struct berval * sc, const struct berval * passwd, const struct berval * cred, const char * * text) {
  lutil_MD5_CTX MD5context;
  unsigned char MD5digest[16];
  int rc;
  unsigned char * orig_pass = ((void *)0);
  size_t decode_len = ((passwd->bv_len) / 4 * 3);
  if (decode_len < (sizeof((MD5digest)))) {
    return (-1);
  }
  orig_pass = (unsigned char *)ber_memalloc(decode_len + 1);
  if (orig_pass == ((void *)0))
    return (-1);
  rc = decode_b64_bv(passwd, orig_pass, decode_len);
  if (rc != (sizeof((MD5digest)))) {
    ber_memfree(orig_pass);
    return (-1);
  }
  lutil_MD5Init(&MD5context);
  lutil_MD5Update(&MD5context, (const unsigned char *)cred->bv_val, cred->bv_len);
  lutil_MD5Final(MD5digest, &MD5context);
  rc = memcmp((char *)orig_pass, (char *)MD5digest, (sizeof((MD5digest))));
  ber_memfree(orig_pass);
  return rc ? (-1) : (0);
}

c_fn static int hash_ssha1(const struct berval * scheme, const struct berval * passwd, struct berval * hash, const char * * text) {
  lutil_SHA1_CTX SHA1context;
  unsigned char SHA1digest[20];
  char saltdata[4];
  struct berval digest;
  struct berval salt;
  digest.bv_val = (char *)SHA1digest;
  digest.bv_len = (sizeof((SHA1digest)));
  salt.bv_val = saltdata;
  salt.bv_len = (sizeof((saltdata)));
  if (lutil_entropy((unsigned char *)salt.bv_val, salt.bv_len) < 0) {
    return (-1);
  }
  lutil_SHA1Init(&SHA1context);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)passwd->bv_val, passwd->bv_len);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)salt.bv_val, salt.bv_len);
  lutil_SHA1Final(SHA1digest, &SHA1context);
  return lutil_passwd_string64(scheme, &digest, hash, &salt);
}

c_fn static int hash_sha1(const struct berval * scheme, const struct berval * passwd, struct berval * hash, const char * * text) {
  lutil_SHA1_CTX SHA1context;
  unsigned char SHA1digest[20];
  struct berval digest;
  digest.bv_val = (char *)SHA1digest;
  digest.bv_len = (sizeof((SHA1digest)));
  lutil_SHA1Init(&SHA1context);
  lutil_SHA1Update(&SHA1context, (const unsigned char *)passwd->bv_val, passwd->bv_len);
  lutil_SHA1Final(SHA1digest, &SHA1context);
  return lutil_passwd_string64(scheme, &digest, hash, ((void *)0));
}

c_fn static int hash_smd5(const struct berval * scheme, const struct berval * passwd, struct berval * hash, const char * * text) {
  lutil_MD5_CTX MD5context;
  unsigned char MD5digest[16];
  char saltdata[4];
  struct berval digest;
  struct berval salt;
  digest.bv_val = (char *)MD5digest;
  digest.bv_len = (sizeof((MD5digest)));
  salt.bv_val = saltdata;
  salt.bv_len = (sizeof((saltdata)));
  if (lutil_entropy((unsigned char *)salt.bv_val, salt.bv_len) < 0) {
    return (-1);
  }
  lutil_MD5Init(&MD5context);
  lutil_MD5Update(&MD5context, (const unsigned char *)passwd->bv_val, passwd->bv_len);
  lutil_MD5Update(&MD5context, (const unsigned char *)salt.bv_val, salt.bv_len);
  lutil_MD5Final(MD5digest, &MD5context);
  return lutil_passwd_string64(scheme, &digest, hash, &salt);
}

c_fn static int hash_md5(const struct berval * scheme, const struct berval * passwd, struct berval * hash, const char * * text) {
  lutil_MD5_CTX MD5context;
  unsigned char MD5digest[16];
  struct berval digest;
  digest.bv_val = (char *)MD5digest;
  digest.bv_len = (sizeof((MD5digest)));
  lutil_MD5Init(&MD5context);
  lutil_MD5Update(&MD5context, (const unsigned char *)passwd->bv_val, passwd->bv_len);
  lutil_MD5Final(MD5digest, &MD5context);
  return lutil_passwd_string64(scheme, &digest, hash, ((void *)0));
  ;
}

c_fn int lutil_salt_format(const char * format) {
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Passwd
