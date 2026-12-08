/*
 * Regression tests for all real c2lean / Core-IR bugs caught by running the
 * full unmodified 235-TU Profile-0 curl binary on upstream curl/tests/data/test*:
 *   1. Bare function-typedef pointer (`typedef int op_t(int); op_t *fn;`)
 *   2. Void function taking a function-pointer parameter (`void f(..., void (*cb)(...))`)
 *   3. Array of const function pointers (`int (*const tbl[2])(int)`)
 *   4. Function-local nested typedefs sharing the same name across functions + enum typedef
 *   5. Pointer compound assignment (`+=` / `-=`) on struct member lvalues with `size_t`
 *   6. Pointer subtraction by unsigned `size_t` (`p - u_len`)
 *   7. C11 §6.2.2p4 internal linkage: `static` prototype followed by non-`static` definition
 */
#include <stddef.h>
#include <stdint.h>

typedef enum {
    RC_OK = 0,
    RC_ERR = 1,
    RC_DONE = 2
} MyCode;

typedef enum {
    S_NEG = -1,
    S_ZERO = 0
} SignedCode;

typedef int unary_op_t(int);

struct Cursor {
    const char *ptr;
};

/* 7. Forward static declaration followed by definition omitting `static` */
static int internal_add(int a, int b);

static int inc1(int x) { return x + 1; }
static int inc2(int x) { return x + 2; }

/* 2. Void function with function-pointer parameter */
static void apply_cb(int *out, int x, void (*cb)(int *, int)) {
    cb(out, x);
}

static void store_double(int *out, int x) {
    *out = x * 2;
}

/* 4. Two functions defining different local typedefs with the same name */
static MyCode local_td_a(int x) {
    typedef int (*local_fn)(int);
    local_fn f = inc1;
    return f(x) == x + 1 ? RC_OK : RC_ERR;
}

static MyCode local_td_b(int x, int y) {
    typedef int (*local_fn)(int, int);
    local_fn f = internal_add;
    return f(x, y) == x + y ? RC_DONE : RC_ERR;
}

/* Definition omits `static`, must still inherit internal linkage per C11 §6.2.2p4 */
int internal_add(int a, int b) {
    return a + b;
}

int main(void) {
    /* 1. Bare function typedef pointer */
    unary_op_t *op = inc2;
    if (op(5) != 7) return 1;

    /* 2. Void function taking fn-ptr param */
    int doubled = 0;
    apply_cb(&doubled, 9, store_double);
    if (doubled != 18) return 2;

    /* 3. Array of const function pointers */
    int (*const tbl[2])(int) = { inc1, inc2 };
    if (tbl[0](10) != 11 || tbl[1](10) != 12) return 3;

    /* 4. Per-function nested typedefs + unsigned & signed enum typedefs */
    if (local_td_a(4) != RC_OK) return 4;
    if (local_td_b(3, 4) != RC_DONE) return 5;
    SignedCode sc = S_NEG;
    long sc_wide = (long)sc;
    if (sc_wide != -1L) return 9;
    double df = 2.5;
    if ((int)(df * 2.0) != 5) return 10;

    /* 5 & 6. Pointer += / -= on struct member and ptr - size_t */
    const char buf[8] = { 'a', 'b', 'c', 'd', 'e', 'f', 'g', 0 };
    struct Cursor cur = { buf };
    size_t step = 5;
    size_t back = 2;
    cur.ptr += step;
    if (*cur.ptr != 'f') return 6;
    cur.ptr -= back;
    if (*cur.ptr != 'd') return 7;
    const char *q = cur.ptr - back;
    if (*q != 'b') return 8;

    return 42;
}
