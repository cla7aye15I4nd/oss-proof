/* Two constructs of mbedTLS that curl-core links.
 *
 * 1. `0 && e` does not evaluate `e`. mbedTLS's `ARRAY_LENGTH` static assertion
 *    puts `sizeof` of an anonymous record with a bit-field of constant width
 *    there; Clang never lays that record out, so the operand must not be
 *    lowered. A side effect behind `0 &&` must not happen either.
 * 2. An `asm` statement with an empty template and input operands only emits no
 *    instruction (`mbedtls_platform_zeroize`, musl's `explicit_bzero`): it is a
 *    barrier that keeps the preceding `memset` alive.
 */
#include <stddef.h>
#include <string.h>

#define STATIC_ASSERT_EXPR(const_expr, msg) \
  (0 && sizeof(struct { unsigned int STATIC_ASSERT : 1 - 2 * !(const_expr); }))
#define STATIC_ASSERT_THEN_RETURN(condition, msg, value) \
  (STATIC_ASSERT_EXPR(condition, msg) ? 0 : (value))
#define IS_ARRAY_NOT_POINTER(arg) \
  (!__builtin_types_compatible_p(__typeof__(arg), __typeof__(&(arg)[0])))
#define ARRAY_LENGTH_UNSAFE(array) (sizeof(array) / sizeof(*(array)))
#define ARRAY_LENGTH(array) \
  (STATIC_ASSERT_THEN_RETURN(IS_ARRAY_NOT_POINTER(array), "", \
                             ARRAY_LENGTH_UNSAFE(array)))

static const char *const names[] = { "resumption", "psk_ephemeral", "early" };

static void *(*const volatile memset_func)(void *, int, size_t) = memset;

static void zeroize(void *buf, size_t len) {
  if (len > 0) {
    memset_func(buf, 0, len);
    /* The operand's type is a variable length array, which the translator
     * rejects through Clang's -Wvla; mbedTLS switches the diagnostic off here,
     * and the statement is replaced by an empty one. */
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wvla"
    __asm__ __volatile__("" : : "m"(*(char (*)[len])buf) :);
#pragma clang diagnostic pop
  }
}

static void zeroize_reg(void *buf, size_t len) {
  memset(buf, 0, len);
  __asm__ __volatile__("" : : "r"(buf) : "memory");
}

int main(void) {
  unsigned char key[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
  unsigned char iv[4] = { 9, 9, 9, 9 };
  int touched = 0;
  int sum = 0;
  size_t i;

  for (i = 0; i < ARRAY_LENGTH(names); i++) sum += (int)strlen(names[i]);
  if (0 && (touched = 1)) sum += 1000;
  if ((0) && (touched = 2) && sum) sum += 2000;

  zeroize(key, sizeof(key));
  zeroize_reg(iv, sizeof(iv));
  for (i = 0; i < sizeof(key); i++) sum += key[i];
  for (i = 0; i < sizeof(iv); i++) sum += iv[i];

  /* 10 + 13 + 5 = 28, three names, nothing behind `0 &&` ran */
  return sum + (int)ARRAY_LENGTH(names) + touched == 31 ? 0 : 1;
}
