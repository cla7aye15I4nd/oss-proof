import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Punycode

open C99

c_tu_begin sourceTU "lib/punycode.c"


c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_enum {
  IDN2_OK = 0,
  IDN2_MALLOC = -100,
  IDN2_NO_CODESET = -101,
  IDN2_ICONV_FAIL = -102,
  IDN2_ENCODING_ERROR = -200,
  IDN2_NFC = -201,
  IDN2_PUNYCODE_BAD_INPUT = -202,
  IDN2_PUNYCODE_BIG_OUTPUT = -203,
  IDN2_PUNYCODE_OVERFLOW = -204,
  IDN2_TOO_BIG_DOMAIN = -205,
  IDN2_TOO_BIG_LABEL = -206,
  IDN2_INVALID_ALABEL = -207,
  IDN2_UALABEL_MISMATCH = -208,
  IDN2_INVALID_FLAGS = -209,
  IDN2_NOT_NFC = -300,
  IDN2_2HYPHEN = -301,
  IDN2_HYPHEN_STARTEND = -302,
  IDN2_LEADING_COMBINING = -303,
  IDN2_DISALLOWED = -304,
  IDN2_CONTEXTJ = -305,
  IDN2_CONTEXTJ_NO_RULE = -306,
  IDN2_CONTEXTO = -307,
  IDN2_CONTEXTO_NO_RULE = -308,
  IDN2_UNASSIGNED = -309,
  IDN2_BIDI = -310,
  IDN2_DOT_IN_LABEL = -311,
  IDN2_INVALID_TRANSITIONAL = -312,
  IDN2_INVALID_NONTRANSITIONAL = -313,
  IDN2_ALABEL_ROUNDTRIP_FAILED = -314
};

c_pp "extern int idn2_punycode_encode(const uint32_t *, size_t, char *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_encode(const uint32_t * input, size_t input_length, char * output, size_t * output_length);

c_pp "extern int idn2_punycode_decode(const char *, size_t, uint32_t *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_decode(const char * input, size_t input_length, uint32_t * output, size_t * output_length);

c_enum {
  base = 36,
  tmin = 1,
  tmax = 26,
  skew = 38,
  damp = 700,
  initial_bias = 72,
  initial_n = 128,
  delimiter = 45
};

c_fn static char encode_digit(uint32_t d, int flag) {
  return d + 22 + 75 * (d < 26) - ((flag != 0) << 5);
}

c_fn static unsigned int decode_digit(int cp) {
  if (cp >= 'a' && cp <= 'z')
    return cp - 'a';
  if (cp >= '0' && cp <= '9')
    return cp - '0' + 26;
  if (cp >= 'A' && cp <= 'Z')
    return cp - 'A';
  return 0;
}

c_pp "static uint32_t adapt(uint32_t, uint32_t, int) __attribute__((const));"
c_proto static uint32_t adapt(uint32_t delta, uint32_t numpoints, int firsttime);

c_fn static uint32_t adapt(uint32_t delta, uint32_t numpoints, int firsttime) {
  uint32_t k;
  delta = firsttime ? delta / damp : delta >> 1;
  delta += delta / numpoints;
  for (k = 0; delta > ((base - tmin) * tmax) / 2; k += base) {
    delta /= base - tmin;
  }
  return k + (base - tmin + 1) * delta / (delta + skew);
}

c_fn int idn2_punycode_encode(const uint32_t * input, size_t input_length, char * output, size_t * output_length) {
  uint32_t our_input_length;
  uint32_t n;
  uint32_t delta;
  uint32_t h;
  uint32_t b;
  uint32_t bias;
  uint32_t j;
  uint32_t m;
  uint32_t q;
  uint32_t k;
  uint32_t t;
  size_t out;
  size_t max_out;
  if (input_length > (4294967295U))
    return IDN2_PUNYCODE_OVERFLOW;
  our_input_length = (uint32_t)input_length;
  n = initial_n;
  delta = 0;
  out = 0;
  max_out = *output_length;
  bias = initial_bias;
  for (j = 0; j < our_input_length; ++j) {
    if (((uint32_t)(input[j]) < 128)) {
      if (max_out - out < 2)
        return IDN2_PUNYCODE_BIG_OUTPUT;
      output[out++] = (char)input[j];
    } else
      if (input[j] > 1114111 || (input[j] >= 55296 && input[j] <= 56319))
        return IDN2_PUNYCODE_BAD_INPUT;
  }
  h = b = (uint32_t)out;
  if (b > 0)
    output[out++] = delimiter;
  while (h < our_input_length) {
    for (m = (4294967295U), j = 0; j < our_input_length; ++j) {
      if (input[j] >= n && input[j] < m)
        m = input[j];
    }
    if (m - n > ((4294967295U) - delta) / (h + 1))
      return IDN2_PUNYCODE_OVERFLOW;
    delta += (m - n) * (h + 1);
    n = m;
    for (j = 0; j < our_input_length; ++j) {
      if (input[j] < n) {
        if (++delta == 0)
          return IDN2_PUNYCODE_OVERFLOW;
      }
      if (input[j] == n) {
        for (q = delta, k = base; ; k += base) {
          if (out >= max_out)
            return IDN2_PUNYCODE_BIG_OUTPUT;
          t = k <= bias ? tmin : k >= bias + tmax ? tmax : k - bias;
          if (q < t)
            break;
          output[out++] = encode_digit(t + (q - t) % (base - t), 0);
          q = (q - t) / (base - t);
        }
        output[out++] = encode_digit(q, 0);
        bias = adapt(delta, h + 1, h == b);
        delta = 0;
        ++h;
      }
    }
    ++delta, ++n;
  }
  *output_length = out;
  return IDN2_OK;
}

c_fn int idn2_punycode_decode(const char * input, size_t input_length, uint32_t * output, size_t * output_length) {
  uint32_t n;
  uint32_t out = 0;
  uint32_t i;
  uint32_t max_out;
  uint32_t bias;
  uint32_t oldi;
  uint32_t w;
  uint32_t k;
  uint32_t digit;
  uint32_t t;
  size_t b = 0;
  size_t j;
  size_t in;
  if (!input_length)
    return IDN2_PUNYCODE_BAD_INPUT;
  for (j = 0; j < input_length; ++j) {
    if (!((input[j] >= 'a' && input[j] <= 'z') || (input[j] >= '0' && input[j] <= '9') || (input[j] >= 'A' && input[j] <= 'Z') || input[j] == '-' || input[j] == '_'))
      return IDN2_PUNYCODE_BAD_INPUT;
    if (input[j] == delimiter)
      b = j;
  }
  max_out = *output_length > (4294967295U) ? (4294967295U) : (uint32_t)*output_length;
  if (input[b] == delimiter) {
    if (!b || b == input_length - 1)
      return IDN2_PUNYCODE_BAD_INPUT;
    if (b >= max_out)
      return IDN2_PUNYCODE_BIG_OUTPUT;
    for (j = 0; j < b; j++)
      output[out++] = input[j];
    b += 1;
  }
  n = initial_n;
  i = 0;
  bias = initial_bias;
  for (in = b; in < input_length; ++out) {
    for (oldi = i, w = 1, k = base; ; k += base) {
      if (in >= input_length)
        return IDN2_PUNYCODE_BAD_INPUT;
      digit = decode_digit(input[in++]);
      if (digit >= base)
        return IDN2_PUNYCODE_BAD_INPUT;
      if (digit > ((4294967295U) - i) / w)
        return IDN2_PUNYCODE_OVERFLOW;
      i += digit * w;
      t = k <= bias ? tmin : k >= bias + tmax ? tmax : k - bias;
      if (digit < t)
        break;
      if (w > (4294967295U) / (base - t))
        return IDN2_PUNYCODE_OVERFLOW;
      w *= (base - t);
    }
    bias = adapt(i - oldi, out + 1, oldi == 0);
    if (i / (out + 1) > (4294967295U) - n)
      return IDN2_PUNYCODE_OVERFLOW;
    n += i / (out + 1);
    if (n > 1114111 || (n >= 55296 && n <= 56319))
      return IDN2_PUNYCODE_BAD_INPUT;
    i %= (out + 1);
    if (out >= max_out)
      return IDN2_PUNYCODE_BIG_OUTPUT;
    memmove(output + i + 1, output + i, (out - i) * (sizeof(*output)));
    output[i++] = n;
  }
  *output_length = (size_t)out;
  return IDN2_OK;
}

c_pp "extern int _idn2_punycode_decode(size_t, const char *, size_t *, uint32_t *) __attribute__((visibility(\"default\")));"
c_proto extern int _idn2_punycode_decode(size_t input_length, const char * input, size_t * output_length, uint32_t * output);

c_pp "extern int _idn2_punycode_encode(size_t, const uint32_t *, size_t *, char *) __attribute__((visibility(\"default\")));"
c_proto extern int _idn2_punycode_encode(size_t input_length, const uint32_t * input, size_t * output_length, char * output);

c_fn int _idn2_punycode_decode(size_t input_length, const char * input, size_t * output_length, uint32_t * output) {
  return idn2_punycode_decode(input, input_length, output, output_length);
}

c_fn int _idn2_punycode_encode(size_t input_length, const uint32_t * input, size_t * output_length, char * output) {
  return idn2_punycode_encode(input, input_length, output, output_length);
}

c_tu_end sourceTU

end Libidn2.Lib.Punycode
