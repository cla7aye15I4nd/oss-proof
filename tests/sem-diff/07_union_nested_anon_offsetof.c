#include <stddef.h>
#include <stdint.h>

/* Unnamed typedef struct (zlib gz_state pattern) */
typedef struct {
  int mode;
  union {
    struct {
      int lo;
      int hi;
    };
    uint64_t full;
  };
} gz_like_state;

union u_pun {
  uint32_t u;
  int32_t s;
};

int main(void) {
  gz_like_state st;
  st.mode = 3;
  st.lo = 11;
  st.hi = 17;
  size_t off_hi = offsetof(gz_like_state, hi);

  union u_pun p;
  p.u = 5;
  int v = p.s;
  return st.mode + st.lo + st.hi + v + (int)off_hi; /* 3 + 11 + 17 + 5 + 12 = 48 */
}
