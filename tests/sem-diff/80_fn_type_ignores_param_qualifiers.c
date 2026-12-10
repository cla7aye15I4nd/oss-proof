/* C17 6.7.6.3p15: in the type of a function each parameter is taken unqualified, so
 * `unsigned long (*)(unsigned char *, const void *, const unsigned long)` is the type
 * of a function defined with a plain `unsigned long len`, and a function defined with
 * `const int x` is called through `int (*)(int)`. Calling through either pointer is
 * defined (curl calls `Curl_md5it` this way in lib/vauth/digest.c). The `const` of a
 * parameter is still a property of the object: its address is a `const int *`. */

typedef unsigned long (*hash_fn)(unsigned char *out, const void *in, const unsigned long len);

static unsigned long sum(unsigned char *out, const void *in, unsigned long len)
{
  const unsigned char *p = in;
  unsigned long s = 0;
  while(len--)
    s += *p++;
  *out = (unsigned char)s;
  return s;
}

static int twice(const int x)
{
  return x + x;
}

static int through_address(const int x)
{
  const int *p = &x;
  return *p + 1;
}

static unsigned long run(hash_fn h, unsigned char *out, const char *text, unsigned long n)
{
  return h(out, text, n);
}

static int apply(int (*f)(int), int v)
{
  return f(v);
}

int main(void)
{
  unsigned char out = 0;
  int (*const_param)(const int) = twice;
  if(run(sum, &out, "abc", 3) != 294 || out != 38)
    return 1;
  if(apply(twice, 21) != 42 || const_param(4) != 8)
    return 2;
  if(apply(through_address, 9) != 10)
    return 3;
  return 0;
}
