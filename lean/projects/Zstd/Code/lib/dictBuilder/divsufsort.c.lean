import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.Divsufsort

open C99

c_tu_begin sourceTU "lib/dictBuilder/divsufsort.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto int divsufsort(const unsigned char * T, int * SA, int n, int openMP);

c_proto int divbwt(const unsigned char * T, unsigned char * U, int * A, int n, unsigned char * num_indexes, int * indexes, int openMP);

c_global static const int lg_table[256] = {
  -1, 0, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 3, 3, 3, 3,
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4,
  5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7
};

c_fn static inline int ss_ilg(int n) {
  return (n & 65280) ? 8 + lg_table[(n >> 8) & 255] : 0 + lg_table[(n >> 0) & 255];
}

c_global static const int sqq_table[256] = {
  0, 16, 22, 27, 32, 35, 39, 42,
  45, 48, 50, 53, 55, 57, 59, 61,
  64, 65, 67, 69, 71, 73, 75, 76,
  78, 80, 81, 83, 84, 86, 87, 89,
  90, 91, 93, 94, 96, 97, 98, 99,
  101, 102, 103, 104, 106, 107, 108, 109,
  110, 112, 113, 114, 115, 116, 117, 118,
  119, 120, 121, 122, 123, 124, 125, 126,
  128, 128, 129, 130, 131, 132, 133, 134,
  135, 136, 137, 138, 139, 140, 141, 142,
  143, 144, 144, 145, 146, 147, 148, 149,
  150, 150, 151, 152, 153, 154, 155, 155,
  156, 157, 158, 159, 160, 160, 161, 162,
  163, 163, 164, 165, 166, 167, 167, 168,
  169, 170, 170, 171, 172, 173, 173, 174,
  175, 176, 176, 177, 178, 178, 179, 180,
  181, 181, 182, 183, 183, 184, 185, 185,
  186, 187, 187, 188, 189, 189, 190, 191,
  192, 192, 193, 193, 194, 195, 195, 196,
  197, 197, 198, 199, 199, 200, 201, 201,
  202, 203, 203, 204, 204, 205, 206, 206,
  207, 208, 208, 209, 209, 210, 211, 211,
  212, 212, 213, 214, 214, 215, 215, 216,
  217, 217, 218, 218, 219, 219, 220, 221,
  221, 222, 222, 223, 224, 224, 225, 225,
  226, 226, 227, 227, 228, 229, 229, 230,
  230, 231, 231, 232, 232, 233, 234, 234,
  235, 235, 236, 236, 237, 237, 238, 238,
  239, 240, 240, 241, 241, 242, 242, 243,
  243, 244, 244, 245, 245, 246, 246, 247,
  247, 248, 248, 249, 249, 250, 250, 251,
  251, 252, 252, 253, 253, 254, 254, 255
};

c_fn static inline int ss_isqrt(int x) {
  int y;
  int e;
  if (x >= ((1024) * (1024))) {
    return (1024);
  }
  e = ((unsigned int)x & 4294901760U) ? (((unsigned int)x & 4278190080U) ? 24 + lg_table[(x >> 24) & 255] : 16 + lg_table[(x >> 16) & 255]) : ((x & 65280) ? 8 + lg_table[(x >> 8) & 255] : 0 + lg_table[(x >> 0) & 255]);
  if (e >= 16) {
    y = sqq_table[x >> ((e - 6) - (e & 1))] << ((e >> 1) - 7);
    if (e >= 24) {
      y = (y + 1 + x / y) >> 1;
    }
    y = (y + 1 + x / y) >> 1;
  } else
    if (e >= 8) {
      y = (sqq_table[x >> ((e - 6) - (e & 1))] >> (7 - (e >> 1))) + 1;
    } else {
      return sqq_table[x] >> 4;
    }
  return (x < (y * y)) ? y - 1 : y;
}

c_fn static inline int ss_compare(const unsigned char * T, const int * p1, const int * p2, int depth) {
  const unsigned char * U1;
  const unsigned char * U2;
  const unsigned char * U1n;
  const unsigned char * U2n;
  for (U1 = T + depth + *p1, U2 = T + depth + *p2, U1n = T + *(p1 + 1) + 2, U2n = T + *(p2 + 1) + 2; (U1 < U1n) && (U2 < U2n) && (*U1 == *U2); ++U1, ++U2) {
  }
  return U1 < U1n ? (U2 < U2n ? *U1 - *U2 : 1) : (U2 < U2n ? -1 : 0);
}

c_fn static void ss_insertionsort(const unsigned char * T, const int * PA, int * first, int * last, int depth) {
  int * i;
  int * j;
  int t;
  int r;
  if (last - first < 2) {
    return;
  }
  for (i = last - 1; first < i; ) {
    .-i;
    for (t = *i, j = i + 1; 0 < (r = ss_compare(T, PA + t, PA + *j, depth)); ) {
      do {
        *(j - 1) = *j;
      } while ((++j < last) && (*j < 0));
      if (last <= j) {
        break;
      }
    }
    if (r == 0) {
      *j = ~*j;
    }
    *(j - 1) = t;
  }
}

c_fn static inline void ss_fixdown(const unsigned char * Td, const int * PA, int * SA, int i, int size) {
  int j;
  int k;
  int v;
  int c;
  int d;
  int e;
  for (v = SA[i], c = Td[PA[v]]; (j = 2 * i + 1) < size; SA[i] = SA[k], i = k) {
    d = Td[PA[SA[k = j++]]];
    if (d < (e = Td[PA[SA[j]]])) {
      k = j;
      d = e;
    }
    if (d <= c) {
      break;
    }
  }
  SA[i] = v;
}

c_fn static void ss_heapsort(const unsigned char * Td, const int * PA, int * SA, int size) {
  int i;
  int m;
  int t;
  m = size;
  if ((size % 2) == 0) {
    m.-;
    if (Td[PA[SA[m / 2]]] < Td[PA[SA[m]]]) {
      do {
        t = (SA[m]);
        (SA[m]) = (SA[m / 2]);
        (SA[m / 2]) = t;
      } while (0);
    }
  }
  for (i = m / 2 - 1; 0 <= i; .-i) {
    ss_fixdown(Td, PA, SA, i, m);
  }
  if ((size % 2) == 0) {
    do {
      t = (SA[0]);
      (SA[0]) = (SA[m]);
      (SA[m]) = t;
    } while (0);
    ss_fixdown(Td, PA, SA, 0, m);
  }
  for (i = m - 1; 0 < i; .-i) {
    t = SA[0], SA[0] = SA[i];
    ss_fixdown(Td, PA, SA, 0, i);
    SA[i] = t;
  }
}

c_fn static inline int * ss_median3(const unsigned char * Td, const int * PA, int * v1, int * v2, int * v3) {
  int * t;
  if (Td[PA[*v1]] > Td[PA[*v2]]) {
    do {
      t = (v1);
      (v1) = (v2);
      (v2) = t;
    } while (0);
  }
  if (Td[PA[*v2]] > Td[PA[*v3]]) {
    if (Td[PA[*v1]] > Td[PA[*v3]]) {
      return v1;
    } else {
      return v3;
    }
  }
  return v2;
}

c_fn static inline int * ss_median5(const unsigned char * Td, const int * PA, int * v1, int * v2, int * v3, int * v4, int * v5) {
  int * t;
  if (Td[PA[*v2]] > Td[PA[*v3]]) {
    do {
      t = (v2);
      (v2) = (v3);
      (v3) = t;
    } while (0);
  }
  if (Td[PA[*v4]] > Td[PA[*v5]]) {
    do {
      t = (v4);
      (v4) = (v5);
      (v5) = t;
    } while (0);
  }
  if (Td[PA[*v2]] > Td[PA[*v4]]) {
    do {
      t = (v2);
      (v2) = (v4);
      (v4) = t;
    } while (0);
    do {
      t = (v3);
      (v3) = (v5);
      (v5) = t;
    } while (0);
  }
  if (Td[PA[*v1]] > Td[PA[*v3]]) {
    do {
      t = (v1);
      (v1) = (v3);
      (v3) = t;
    } while (0);
  }
  if (Td[PA[*v1]] > Td[PA[*v4]]) {
    do {
      t = (v1);
      (v1) = (v4);
      (v4) = t;
    } while (0);
    do {
      t = (v3);
      (v3) = (v5);
      (v5) = t;
    } while (0);
  }
  if (Td[PA[*v3]] > Td[PA[*v4]]) {
    return v4;
  }
  return v3;
}

c_fn static inline int * ss_pivot(const unsigned char * Td, const int * PA, int * first, int * last) {
  int * middle;
  int t;
  t = (((void)(0)), (int)(last - first));
  middle = first + t / 2;
  if (t <= 512) {
    if (t <= 32) {
      return ss_median3(Td, PA, first, middle, last - 1);
    } else {
      t >>= 2;
      return ss_median5(Td, PA, first, first + t, middle, last - 1 - t, last - 1);
    }
  }
  t >>= 3;
  first = ss_median3(Td, PA, first, first + t, first + (t << 1));
  middle = ss_median3(Td, PA, middle - t, middle, middle + t);
  last = ss_median3(Td, PA, last - 1 - (t << 1), last - 1 - t, last - 1);
  return ss_median3(Td, PA, first, middle, last);
}

c_fn static inline int * ss_partition(const int * PA, int * first, int * last, int depth) {
  int * a;
  int * b;
  int t;
  for (a = first - 1, b = last; ; ) {
    for (; (++a < b) && ((PA[*a] + depth) >= (PA[*a + 1] + 1)); ) {
      *a = ~*a;
    }
    for (; (a < .-b) && ((PA[*b] + depth) < (PA[*b + 1] + 1)); ) {
    }
    if (b <= a) {
      break;
    }
    t = ~*b;
    *b = *a;
    *a = t;
  }
  if (first < a) {
    *first = ~*first;
  }
  return a;
}

c_struct c2lean_anon_1 {
  int * a;
  int * b;
  int c;
  int d;
};

c_fn static void ss_mintrosort(const unsigned char * T, const int * PA, int * first, int * last, int depth) {
  struct c2lean_anon_1 stack[16];
  const unsigned char * Td;
  int * a;
  int * b;
  int * c;
  int * d;
  int * e;
  int * f;
  int s;
  int t;
  int ssize;
  int limit;
  int v;
  int x = 0;
  for (ssize = 0, limit = ss_ilg((((void)(0)), (int)(last - first))); ; ) {
    if ((last - first) <= (8)) {
      if (1 < (last - first)) {
        ss_insertionsort(T, PA, first, last, depth);
      }
      do {
        ((void)(0));
        if (ssize == 0) {
          return;
        }
        (first) = stack[.-ssize].a, (last) = stack[ssize].b, (depth) = stack[ssize].c, (limit) = stack[ssize].d;
      } while (0);
      continue;
    }
    Td = T + depth;
    if (limit.- == 0) {
      ss_heapsort(Td, PA, first, (((void)(0)), (int)(last - first)));
    }
    if (limit < 0) {
      for (a = first + 1, v = Td[PA[*first]]; a < last; ++a) {
        if ((x = Td[PA[*a]]) != v) {
          if (1 < (a - first)) {
            break;
          }
          v = x;
          first = a;
        }
      }
      if (Td[PA[*first] - 1] < v) {
        first = ss_partition(PA, first, a, depth);
      }
      if ((a - first) <= (last - a)) {
        if (1 < (a - first)) {
          do {
            ((void)(0));
            stack[ssize].a = (a), stack[ssize].b = (last), stack[ssize].c = (depth), stack[ssize++].d = (-1);
          } while (0);
          last = a, depth += 1, limit = ss_ilg((((void)(0)), (int)(a - first)));
        } else {
          first = a, limit = -1;
        }
      } else {
        if (1 < (last - a)) {
          do {
            ((void)(0));
            stack[ssize].a = (first), stack[ssize].b = (a), stack[ssize].c = (depth + 1), stack[ssize++].d = (ss_ilg((((void)(0)), (int)(a - first))));
          } while (0);
          first = a, limit = -1;
        } else {
          last = a, depth += 1, limit = ss_ilg((((void)(0)), (int)(a - first)));
        }
      }
      continue;
    }
    a = ss_pivot(Td, PA, first, last);
    v = Td[PA[*a]];
    do {
      t = (*first);
      (*first) = (*a);
      (*a) = t;
    } while (0);
    for (b = first; (++b < last) && ((x = Td[PA[*b]]) == v); ) {
    }
    if (((a = b) < last) && (x < v)) {
      for (; (++b < last) && ((x = Td[PA[*b]]) <= v); ) {
        if (x == v) {
          do {
            t = (*b);
            (*b) = (*a);
            (*a) = t;
          } while (0);
          ++a;
        }
      }
    }
    for (c = last; (b < .-c) && ((x = Td[PA[*c]]) == v); ) {
    }
    if ((b < (d = c)) && (x > v)) {
      for (; (b < .-c) && ((x = Td[PA[*c]]) >= v); ) {
        if (x == v) {
          do {
            t = (*c);
            (*c) = (*d);
            (*d) = t;
          } while (0);
          .-d;
        }
      }
    }
    for (; b < c; ) {
      do {
        t = (*b);
        (*b) = (*c);
        (*c) = t;
      } while (0);
      for (; (++b < c) && ((x = Td[PA[*b]]) <= v); ) {
        if (x == v) {
          do {
            t = (*b);
            (*b) = (*a);
            (*a) = t;
          } while (0);
          ++a;
        }
      }
      for (; (b < .-c) && ((x = Td[PA[*c]]) >= v); ) {
        if (x == v) {
          do {
            t = (*c);
            (*c) = (*d);
            (*d) = t;
          } while (0);
          .-d;
        }
      }
    }
    if (a <= d) {
      c = b - 1;
      if ((s = (((void)(0)), (int)(a - first))) > (t = (((void)(0)), (int)(b - a)))) {
        s = t;
      }
      for (e = first, f = b - s; 0 < s; .-s, ++e, ++f) {
        do {
          t = (*e);
          (*e) = (*f);
          (*f) = t;
        } while (0);
      }
      if ((s = (((void)(0)), (int)(d - c))) > (t = (((void)(0)), (int)(last - d - 1)))) {
        s = t;
      }
      for (e = b, f = last - s; 0 < s; .-s, ++e, ++f) {
        do {
          t = (*e);
          (*e) = (*f);
          (*f) = t;
        } while (0);
      }
      a = first + (b - a), c = last - (d - c);
      b = (v <= Td[PA[*a] - 1]) ? a : ss_partition(PA, a, c, depth);
      if ((a - first) <= (last - c)) {
        if ((last - c) <= (c - b)) {
          do {
            ((void)(0));
            stack[ssize].a = (b), stack[ssize].b = (c), stack[ssize].c = (depth + 1), stack[ssize++].d = (ss_ilg((((void)(0)), (int)(c - b))));
          } while (0);
          do {
            ((void)(0));
            stack[ssize].a = (c), stack[ssize].b = (last), stack[ssize].c = (depth), stack[ssize++].d = (limit);
          } while (0);
          last = a;
        } else
          if ((a - first) <= (c - b)) {
            do {
              ((void)(0));
              stack[ssize].a = (c), stack[ssize].b = (last), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            do {
              ((void)(0));
              stack[ssize].a = (b), stack[ssize].b = (c), stack[ssize].c = (depth + 1), stack[ssize++].d = (ss_ilg((((void)(0)), (int)(c - b))));
            } while (0);
            last = a;
          } else {
            do {
              ((void)(0));
              stack[ssize].a = (c), stack[ssize].b = (last), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            do {
              ((void)(0));
              stack[ssize].a = (first), stack[ssize].b = (a), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            first = b, last = c, depth += 1, limit = ss_ilg((((void)(0)), (int)(c - b)));
          }
      } else {
        if ((a - first) <= (c - b)) {
          do {
            ((void)(0));
            stack[ssize].a = (b), stack[ssize].b = (c), stack[ssize].c = (depth + 1), stack[ssize++].d = (ss_ilg((((void)(0)), (int)(c - b))));
          } while (0);
          do {
            ((void)(0));
            stack[ssize].a = (first), stack[ssize].b = (a), stack[ssize].c = (depth), stack[ssize++].d = (limit);
          } while (0);
          first = c;
        } else
          if ((last - c) <= (c - b)) {
            do {
              ((void)(0));
              stack[ssize].a = (first), stack[ssize].b = (a), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            do {
              ((void)(0));
              stack[ssize].a = (b), stack[ssize].b = (c), stack[ssize].c = (depth + 1), stack[ssize++].d = (ss_ilg((((void)(0)), (int)(c - b))));
            } while (0);
            first = c;
          } else {
            do {
              ((void)(0));
              stack[ssize].a = (first), stack[ssize].b = (a), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            do {
              ((void)(0));
              stack[ssize].a = (c), stack[ssize].b = (last), stack[ssize].c = (depth), stack[ssize++].d = (limit);
            } while (0);
            first = b, last = c, depth += 1, limit = ss_ilg((((void)(0)), (int)(c - b)));
          }
      }
    } else {
      limit += 1;
      if (Td[PA[*first] - 1] < v) {
        first = ss_partition(PA, first, last, depth);
        limit = ss_ilg((((void)(0)), (int)(last - first)));
      }
      depth += 1;
    }
  }
}

c_fn static inline void ss_blockswap(int * a, int * b, int n) {
  int t;
  for (; 0 < n; .-n, ++a, ++b) {
    t = *a, *a = *b, *b = t;
  }
}

c_fn static inline void ss_rotate(int * first, int * middle, int * last) {
  int * a;
  int * b;
  int t;
  int l;
  int r;
  l = (((void)(0)), (int)(middle - first));
  r = (((void)(0)), (int)(last - middle));
  for (; (0 < l) && (0 < r); ) {
    if (l == r) {
      ss_blockswap(first, middle, l);
      break;
    }
    if (l < r) {
      a = last - 1, b = middle - 1;
      t = *a;
      do {
        *a.- = *b, *b.- = *a;
        if (b < first) {
          *a = t;
          last = a;
          if ((r -= l + 1) <= l) {
            break;
          }
          a -= 1, b = middle - 1;
          t = *a;
        }
      } while (1);
    } else {
      a = first, b = middle;
      t = *a;
      do {
        *a++ = *b, *b++ = *a;
        if (last <= b) {
          *a = t;
          first = a + 1;
          if ((l -= r + 1) <= r) {
            break;
          }
          a += 1, b = middle;
          t = *a;
        }
      } while (1);
    }
  }
}

c_fn static void ss_inplacemerge(const unsigned char * T, const int * PA, int * first, int * middle, int * last, int depth) {
  const int * p;
  int * a;
  int * b;
  int len;
  int half;
  int q;
  int r;
  int x;
  for (; ; ) {
    if (*(last - 1) < 0) {
      x = 1;
      p = PA + ~*(last - 1);
    } else {
      x = 0;
      p = PA + *(last - 1);
    }
    for (a = first, len = (((void)(0)), (int)(middle - first)), half = len >> 1, r = -1; 0 < len; len = half, half >>= 1) {
      b = a + half;
      q = ss_compare(T, PA + ((0 <= *b) ? *b : ~*b), p, depth);
      if (q < 0) {
        a = b + 1;
        half -= (len & 1) ^ 1;
      } else {
        r = q;
      }
    }
    if (a < middle) {
      if (r == 0) {
        *a = ~*a;
      }
      ss_rotate(a, middle, last);
      last -= middle - a;
      middle = a;
      if (first == middle) {
        break;
      }
    }
    .-last;
    if (x != 0) {
      while (*.-last < 0) {
      }
    }
    if (middle == last) {
      break;
    }
  }
}

c_fn static void ss_mergeforward(const unsigned char * T, const int * PA, int * first, int * middle, int * last, int * buf, int depth) {
  int * a;
  int * b;
  int * c;
  int * bufend;
  int t;
  int r;
  bufend = buf + (middle - first) - 1;
  ss_blockswap(buf, first, (((void)(0)), (int)(middle - first)));
  for (t = *(a = first), b = buf, c = middle; ; ) {
    r = ss_compare(T, PA + *b, PA + *c, depth);
    if (r < 0) {
      do {
        *a++ = *b;
        if (bufend <= b) {
          *bufend = t;
          return;
        }
        *b++ = *a;
      } while (*b < 0);
    } else
      if (r > 0) {
        do {
          *a++ = *c, *c++ = *a;
          if (last <= c) {
            while (b < bufend) {
              *a++ = *b, *b++ = *a;
            }
            *a = *b, *b = t;
            return;
          }
        } while (*c < 0);
      } else {
        *c = ~*c;
        do {
          *a++ = *b;
          if (bufend <= b) {
            *bufend = t;
            return;
          }
          *b++ = *a;
        } while (*b < 0);
        do {
          *a++ = *c, *c++ = *a;
          if (last <= c) {
            while (b < bufend) {
              *a++ = *b, *b++ = *a;
            }
            *a = *b, *b = t;
            return;
          }
        } while (*c < 0);
      }
  }
}

c_fn static void ss_mergebackward(const unsigned char * T, const int * PA, int * first, int * middle, int * last, int * buf, int depth) {
  const int * p1;
  const int * p2;
  int * a;
  int * b;
  int * c;
  int * bufend;
  int t;
  int r;
  int x;
  bufend = buf + (last - middle) - 1;
  ss_blockswap(buf, middle, (((void)(0)), (int)(last - middle)));
  x = 0;
  if (*bufend < 0) {
    p1 = PA + ~*bufend;
    x |= 1;
  } else {
    p1 = PA + *bufend;
  }
  if (*(middle - 1) < 0) {
    p2 = PA + ~*(middle - 1);
    x |= 2;
  } else {
    p2 = PA + *(middle - 1);
  }
  for (t = *(a = last - 1), b = bufend, c = middle - 1; ; ) {
    r = ss_compare(T, p1, p2, depth);
    if (0 < r) {
      if (x & 1) {
        do {
          *a.- = *b, *b.- = *a;
        } while (*b < 0);
        x ^= 1;
      }
      *a.- = *b;
      if (b <= buf) {
        *buf = t;
        break;
      }
      *b.- = *a;
      if (*b < 0) {
        p1 = PA + ~*b;
        x |= 1;
      } else {
        p1 = PA + *b;
      }
    } else
      if (r < 0) {
        if (x & 2) {
          do {
            *a.- = *c, *c.- = *a;
          } while (*c < 0);
          x ^= 2;
        }
        *a.- = *c, *c.- = *a;
        if (c < first) {
          while (buf < b) {
            *a.- = *b, *b.- = *a;
          }
          *a = *b, *b = t;
          break;
        }
        if (*c < 0) {
          p2 = PA + ~*c;
          x |= 2;
        } else {
          p2 = PA + *c;
        }
      } else {
        if (x & 1) {
          do {
            *a.- = *b, *b.- = *a;
          } while (*b < 0);
          x ^= 1;
        }
        *a.- = ~*b;
        if (b <= buf) {
          *buf = t;
          break;
        }
        *b.- = *a;
        if (x & 2) {
          do {
            *a.- = *c, *c.- = *a;
          } while (*c < 0);
          x ^= 2;
        }
        *a.- = *c, *c.- = *a;
        if (c < first) {
          while (buf < b) {
            *a.- = *b, *b.- = *a;
          }
          *a = *b, *b = t;
          break;
        }
        if (*b < 0) {
          p1 = PA + ~*b;
          x |= 1;
        } else {
          p1 = PA + *b;
        }
        if (*c < 0) {
          p2 = PA + ~*c;
          x |= 2;
        } else {
          p2 = PA + *c;
        }
      }
  }
}

c_struct c2lean_anon_2 {
  int * a;
  int * b;
  int * c;
  int d;
};

c_fn static void ss_swapmerge(const unsigned char * T, const int * PA, int * first, int * middle, int * last, int * buf, int bufsize, int depth) {
  struct c2lean_anon_2 stack[32];
  int * l;
  int * r;
  int * lm;
  int * rm;
  int m;
  int len;
  int half;
  int ssize;
  int check;
  int next;
  for (check = 0, ssize = 0; ; ) {
    if ((last - middle) <= bufsize) {
      if ((first < middle) && (middle < last)) {
        ss_mergebackward(T, PA, first, middle, last, buf, depth);
      }
      do {
        if (((check) & 1) || (((check) & 2) && (ss_compare(T, PA + ((0 <= (*((first) - 1))) ? (*((first) - 1)) : (~(*((first) - 1)))), PA + *(first), depth) == 0))) {
          *(first) = ~*(first);
        }
        if (((check) & 4) && ((ss_compare(T, PA + ((0 <= (*((last) - 1))) ? (*((last) - 1)) : (~(*((last) - 1)))), PA + *(last), depth) == 0))) {
          *(last) = ~*(last);
        }
      } while (0);
      do {
        ((void)(0));
        if (ssize == 0) {
          return;
        }
        (first) = stack[.-ssize].a, (middle) = stack[ssize].b, (last) = stack[ssize].c, (check) = stack[ssize].d;
      } while (0);
      continue;
    }
    if ((middle - first) <= bufsize) {
      if (first < middle) {
        ss_mergeforward(T, PA, first, middle, last, buf, depth);
      }
      do {
        if (((check) & 1) || (((check) & 2) && (ss_compare(T, PA + ((0 <= (*((first) - 1))) ? (*((first) - 1)) : (~(*((first) - 1)))), PA + *(first), depth) == 0))) {
          *(first) = ~*(first);
        }
        if (((check) & 4) && ((ss_compare(T, PA + ((0 <= (*((last) - 1))) ? (*((last) - 1)) : (~(*((last) - 1)))), PA + *(last), depth) == 0))) {
          *(last) = ~*(last);
        }
      } while (0);
      do {
        ((void)(0));
        if (ssize == 0) {
          return;
        }
        (first) = stack[.-ssize].a, (middle) = stack[ssize].b, (last) = stack[ssize].c, (check) = stack[ssize].d;
      } while (0);
      continue;
    }
    for (m = 0, len = (((void)(0)), (int)((((middle - first) < (last - middle)) ? (middle - first) : (last - middle)))), half = len >> 1; 0 < len; len = half, half >>= 1) {
      if (ss_compare(T, PA + ((0 <= (*(middle + m + half))) ? (*(middle + m + half)) : (~(*(middle + m + half)))), PA + ((0 <= (*(middle - m - half - 1))) ? (*(middle - m - half - 1)) : (~(*(middle - m - half - 1)))), depth) < 0) {
        m += half + 1;
        half -= (len & 1) ^ 1;
      }
    }
    if (0 < m) {
      lm = middle - m, rm = middle + m;
      ss_blockswap(lm, middle, m);
      l = r = middle, next = 0;
      if (rm < last) {
        if (*rm < 0) {
          *rm = ~*rm;
          if (first < lm) {
            for (; *.-l < 0; ) {
            }
            next |= 4;
          }
          next |= 1;
        } else
          if (first < lm) {
            for (; *r < 0; ++r) {
            }
            next |= 2;
          }
      }
      if ((l - first) <= (last - r)) {
        do {
          ((void)(0));
          stack[ssize].a = (r), stack[ssize].b = (rm), stack[ssize].c = (last), stack[ssize++].d = ((next & 3) | (check & 4));
        } while (0);
        middle = lm, last = l, check = (check & 3) | (next & 4);
      } else {
        if ((next & 2) && (r == middle)) {
          next ^= 6;
        }
        do {
          ((void)(0));
          stack[ssize].a = (first), stack[ssize].b = (lm), stack[ssize].c = (l), stack[ssize++].d = ((check & 3) | (next & 4));
        } while (0);
        first = r, middle = rm, check = (next & 3) | (check & 4);
      }
    } else {
      if (ss_compare(T, PA + ((0 <= (*(middle - 1))) ? (*(middle - 1)) : (~(*(middle - 1)))), PA + *middle, depth) == 0) {
        *middle = ~*middle;
      }
      do {
        if (((check) & 1) || (((check) & 2) && (ss_compare(T, PA + ((0 <= (*((first) - 1))) ? (*((first) - 1)) : (~(*((first) - 1)))), PA + *(first), depth) == 0))) {
          *(first) = ~*(first);
        }
        if (((check) & 4) && ((ss_compare(T, PA + ((0 <= (*((last) - 1))) ? (*((last) - 1)) : (~(*((last) - 1)))), PA + *(last), depth) == 0))) {
          *(last) = ~*(last);
        }
      } while (0);
      do {
        ((void)(0));
        if (ssize == 0) {
          return;
        }
        (first) = stack[.-ssize].a, (middle) = stack[ssize].b, (last) = stack[ssize].c, (check) = stack[ssize].d;
      } while (0);
    }
  }
}

c_fn static void sssort(const unsigned char * T, const int * PA, int * first, int * last, int * buf, int bufsize, int depth, int n, int lastsuffix) {
  int * a;
  int * b;
  int * middle;
  int * curbuf;
  int j;
  int k;
  int curbufsize;
  int limit;
  int i;
  if (lastsuffix != 0) {
    ++first;
  }
  if ((bufsize < (1024)) && (bufsize < (((void)(0)), (int)(last - first))) && (bufsize < (limit = ss_isqrt((((void)(0)), (int)(last - first)))))) {
    if ((1024) < limit) {
      limit = (1024);
    }
    buf = middle = last - limit, bufsize = limit;
  } else {
    middle = last, limit = 0;
  }
  for (a = first, i = 0; (1024) < (middle - a); a += (1024), ++i) {
    ss_mintrosort(T, PA, a, a + (1024), depth);
    curbufsize = (((void)(0)), (int)(last - (a + (1024))));
    curbuf = a + (1024);
    if (curbufsize <= bufsize) {
      curbufsize = bufsize, curbuf = buf;
    }
    for (b = a, k = (1024), j = i; j & 1; b -= k, k <<= 1, j >>= 1) {
      ss_swapmerge(T, PA, b - k, b, b + k, curbuf, curbufsize, depth);
    }
  }
  ss_mintrosort(T, PA, a, middle, depth);
  for (k = (1024); i != 0; k <<= 1, i >>= 1) {
    if (i & 1) {
      ss_swapmerge(T, PA, a - k, a, middle, buf, bufsize, depth);
      a -= k;
    }
  }
  if (limit != 0) {
    ss_mintrosort(T, PA, middle, last, depth);
    ss_inplacemerge(T, PA, first, middle, last, depth);
  }
  if (lastsuffix != 0) {
    int PAi[2];
    PAi[0] = PA[*(first - 1)], PAi[1] = n - 2;
    for (a = first, i = *(first - 1); (a < last) && ((*a < 0) || (0 < ss_compare(T, &(PAi[0]), PA + *a, depth))); ++a) {
      *(a - 1) = *a;
    }
    *(a - 1) = i;
  }
}

c_fn static inline int tr_ilg(int n) {
  return (n & 4294901760U) ? ((n & 4278190080U) ? 24 + lg_table[(n >> 24) & 255] : 16 + lg_table[(n >> 16) & 255]) : ((n & 65280) ? 8 + lg_table[(n >> 8) & 255] : 0 + lg_table[(n >> 0) & 255]);
}

c_fn static void tr_insertionsort(const int * ISAd, int * first, int * last) {
  int * a;
  int * b;
  int t;
  int r;
  for (a = first + 1; a < last; ++a) {
    for (t = *a, b = a; 0 > (r = ISAd[t] - ISAd[*(b - 1)]); ) {
      do {
        *b = *(b - 1);
        .-b;
      } while ((first < b) && (*(b - 1) < 0));
      if (b == first) {
        break;
      }
    }
    if (r == 0) {
      *(b - 1) = ~*(b - 1);
    }
    *b = t;
  }
}

c_fn static inline void tr_fixdown(const int * ISAd, int * SA, int i, int size) {
  int j;
  int k;
  int v;
  int c;
  int d;
  int e;
  for (v = SA[i], c = ISAd[v]; (j = 2 * i + 1) < size; SA[i] = SA[k], i = k) {
    d = ISAd[SA[k = j++]];
    if (d < (e = ISAd[SA[j]])) {
      k = j;
      d = e;
    }
    if (d <= c) {
      break;
    }
  }
  SA[i] = v;
}

c_fn static void tr_heapsort(const int * ISAd, int * SA, int size) {
  int i;
  int m;
  int t;
  m = size;
  if ((size % 2) == 0) {
    m.-;
    if (ISAd[SA[m / 2]] < ISAd[SA[m]]) {
      do {
        t = (SA[m]);
        (SA[m]) = (SA[m / 2]);
        (SA[m / 2]) = t;
      } while (0);
    }
  }
  for (i = m / 2 - 1; 0 <= i; .-i) {
    tr_fixdown(ISAd, SA, i, m);
  }
  if ((size % 2) == 0) {
    do {
      t = (SA[0]);
      (SA[0]) = (SA[m]);
      (SA[m]) = t;
    } while (0);
    tr_fixdown(ISAd, SA, 0, m);
  }
  for (i = m - 1; 0 < i; .-i) {
    t = SA[0], SA[0] = SA[i];
    tr_fixdown(ISAd, SA, 0, i);
    SA[i] = t;
  }
}

c_fn static inline int * tr_median3(const int * ISAd, int * v1, int * v2, int * v3) {
  int * t;
  if (ISAd[*v1] > ISAd[*v2]) {
    do {
      t = (v1);
      (v1) = (v2);
      (v2) = t;
    } while (0);
  }
  if (ISAd[*v2] > ISAd[*v3]) {
    if (ISAd[*v1] > ISAd[*v3]) {
      return v1;
    } else {
      return v3;
    }
  }
  return v2;
}

c_fn static inline int * tr_median5(const int * ISAd, int * v1, int * v2, int * v3, int * v4, int * v5) {
  int * t;
  if (ISAd[*v2] > ISAd[*v3]) {
    do {
      t = (v2);
      (v2) = (v3);
      (v3) = t;
    } while (0);
  }
  if (ISAd[*v4] > ISAd[*v5]) {
    do {
      t = (v4);
      (v4) = (v5);
      (v5) = t;
    } while (0);
  }
  if (ISAd[*v2] > ISAd[*v4]) {
    do {
      t = (v2);
      (v2) = (v4);
      (v4) = t;
    } while (0);
    do {
      t = (v3);
      (v3) = (v5);
      (v5) = t;
    } while (0);
  }
  if (ISAd[*v1] > ISAd[*v3]) {
    do {
      t = (v1);
      (v1) = (v3);
      (v3) = t;
    } while (0);
  }
  if (ISAd[*v1] > ISAd[*v4]) {
    do {
      t = (v1);
      (v1) = (v4);
      (v4) = t;
    } while (0);
    do {
      t = (v3);
      (v3) = (v5);
      (v5) = t;
    } while (0);
  }
  if (ISAd[*v3] > ISAd[*v4]) {
    return v4;
  }
  return v3;
}

c_fn static inline int * tr_pivot(const int * ISAd, int * first, int * last) {
  int * middle;
  int t;
  t = (((void)(0)), (int)(last - first));
  middle = first + t / 2;
  if (t <= 512) {
    if (t <= 32) {
      return tr_median3(ISAd, first, middle, last - 1);
    } else {
      t >>= 2;
      return tr_median5(ISAd, first, first + t, middle, last - 1 - t, last - 1);
    }
  }
  t >>= 3;
  first = tr_median3(ISAd, first, first + t, first + (t << 1));
  middle = tr_median3(ISAd, middle - t, middle, middle + t);
  last = tr_median3(ISAd, last - 1 - (t << 1), last - 1 - t, last - 1);
  return tr_median3(ISAd, first, middle, last);
}

c_fwd struct _trbudget_t;

c_typedef struct _trbudget_t trbudget_t;

c_struct _trbudget_t {
  int chance;
  int remain;
  int incval;
  int count;
};

c_fn static inline void trbudget_init(trbudget_t * budget, int chance, int incval) {
  budget->chance = chance;
  budget->remain = budget->incval = incval;
}

c_fn static inline int trbudget_check(trbudget_t * budget, int size) {
  if (size <= budget->remain) {
    budget->remain -= size;
    return 1;
  }
  if (budget->chance == 0) {
    budget->count += size;
    return 0;
  }
  budget->remain += budget->incval - size;
  budget->chance -= 1;
  return 1;
}

c_fn static inline void tr_partition(const int * ISAd, int * first, int * middle, int * last, int * * pa, int * * pb, int v) {
  int * a;
  int * b;
  int * c;
  int * d;
  int * e;
  int * f;
  int t;
  int s;
  int x = 0;
  for (b = middle - 1; (++b < last) && ((x = ISAd[*b]) == v); ) {
  }
  if (((a = b) < last) && (x < v)) {
    for (; (++b < last) && ((x = ISAd[*b]) <= v); ) {
      if (x == v) {
        do {
          t = (*b);
          (*b) = (*a);
          (*a) = t;
        } while (0);
        ++a;
      }
    }
  }
  for (c = last; (b < .-c) && ((x = ISAd[*c]) == v); ) {
  }
  if ((b < (d = c)) && (x > v)) {
    for (; (b < .-c) && ((x = ISAd[*c]) >= v); ) {
      if (x == v) {
        do {
          t = (*c);
          (*c) = (*d);
          (*d) = t;
        } while (0);
        .-d;
      }
    }
  }
  for (; b < c; ) {
    do {
      t = (*b);
      (*b) = (*c);
      (*c) = t;
    } while (0);
    for (; (++b < c) && ((x = ISAd[*b]) <= v); ) {
      if (x == v) {
        do {
          t = (*b);
          (*b) = (*a);
          (*a) = t;
        } while (0);
        ++a;
      }
    }
    for (; (b < .-c) && ((x = ISAd[*c]) >= v); ) {
      if (x == v) {
        do {
          t = (*c);
          (*c) = (*d);
          (*d) = t;
        } while (0);
        .-d;
      }
    }
  }
  if (a <= d) {
    c = b - 1;
    if ((s = (((void)(0)), (int)(a - first))) > (t = (((void)(0)), (int)(b - a)))) {
      s = t;
    }
    for (e = first, f = b - s; 0 < s; .-s, ++e, ++f) {
      do {
        t = (*e);
        (*e) = (*f);
        (*f) = t;
      } while (0);
    }
    if ((s = (((void)(0)), (int)(d - c))) > (t = (((void)(0)), (int)(last - d - 1)))) {
      s = t;
    }
    for (e = b, f = last - s; 0 < s; .-s, ++e, ++f) {
      do {
        t = (*e);
        (*e) = (*f);
        (*f) = t;
      } while (0);
    }
    first += (b - a), last -= (d - c);
  }
  *pa = first, *pb = last;
}

c_fn static void tr_copy(int * ISA, const int * SA, int * first, int * a, int * b, int * last, int depth) {
  int * c;
  int * d;
  int * e;
  int s;
  int v;
  v = (((void)(0)), (int)(b - SA - 1));
  for (c = first, d = a; c < d; ++c) {
    if ((0 <= (s = *c - depth)) && (ISA[s] == v)) {
      *d = s;
      ISA[s] = (((void)(0)), (int)(d - SA));
      ++d;
    }
  }
  for (c = last, e = d, d = b; e < d; ) {
    .-c;
    if ((0 <= (s = *c - depth)) && (ISA[s] == v)) {
      *.-d = s;
      ISA[s] = (((void)(0)), (int)(d - SA));
    }
  }
}

c_fn static void tr_partialcopy(int * ISA, const int * SA, int * first, int * a, int * b, int * last, int depth) {
  int * c;
  int * d;
  int * e;
  int s;
  int v;
  int rank;
  int lastrank;
  int newrank = -1;
  v = (((void)(0)), (int)(b - SA - 1));
  lastrank = -1;
  for (c = first, d = a; c < d; ++c) {
    if ((0 <= (s = *c - depth)) && (ISA[s] == v)) {
      *d = s;
      rank = ISA[s + depth];
      if (lastrank != rank) {
        lastrank = rank;
        newrank = (((void)(0)), (int)(d - SA));
      }
      ISA[s] = newrank;
      ++d;
    }
  }
  lastrank = -1;
  for (e = d; first < e; ) {
    .-e;
    rank = ISA[*e];
    if (lastrank != rank) {
      lastrank = rank;
      newrank = (((void)(0)), (int)(e - SA));
    }
    if (newrank != rank) {
      ISA[*e] = newrank;
    }
  }
  lastrank = -1;
  for (c = last, e = d, d = b; e < d; ) {
    .-c;
    if ((0 <= (s = *c - depth)) && (ISA[s] == v)) {
      *.-d = s;
      rank = ISA[s + depth];
      if (lastrank != rank) {
        lastrank = rank;
        newrank = (((void)(0)), (int)(d - SA));
      }
      ISA[s] = newrank;
    }
  }
}

c_struct c2lean_anon_3 {
  const int * a;
  int * b;
  int * c;
  int d;
  int e;
};

c_fn static void tr_introsort(int * ISA, const int * ISAd, int * SA, int * first, int * last, trbudget_t * budget) {
  struct c2lean_anon_3 stack[64];
  int * a;
  int * b;
  int * c;
  int t;
  int v;
  int x = 0;
  int incr = (((void)(0)), (int)(ISAd - ISA));
  int limit;
  int next;
  int ssize;
  int trlink = -1;
  for (ssize = 0, limit = tr_ilg((((void)(0)), (int)(last - first))); ; ) {
    if (limit < 0) {
      if (limit == -1) {
        tr_partition(ISAd - incr, first, first, last, &a, &b, (((void)(0)), (int)(last - SA - 1)));
        if (a < last) {
          for (c = first, v = (((void)(0)), (int)(a - SA - 1)); c < a; ++c) {
            ISA[*c] = v;
          }
        }
        if (b < last) {
          for (c = a, v = (((void)(0)), (int)(b - SA - 1)); c < b; ++c) {
            ISA[*c] = v;
          }
        }
        if (1 < (b - a)) {
          do {
            ((void)(0));
            stack[ssize].a = (0), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (0), stack[ssize++].e = (0);
          } while (0);
          do {
            ((void)(0));
            stack[ssize].a = (ISAd - incr), stack[ssize].b = (first), stack[ssize].c = (last), stack[ssize].d = (-2), stack[ssize++].e = (trlink);
          } while (0);
          trlink = ssize - 2;
        }
        if ((a - first) <= (last - b)) {
          if (1 < (a - first)) {
            do {
              ((void)(0));
              stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (tr_ilg((((void)(0)), (int)(last - b)))), stack[ssize++].e = (trlink);
            } while (0);
            last = a, limit = tr_ilg((((void)(0)), (int)(a - first)));
          } else
            if (1 < (last - b)) {
              first = b, limit = tr_ilg((((void)(0)), (int)(last - b)));
            } else {
              do {
                ((void)(0));
                if (ssize == 0) {
                  return;
                }
                (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
              } while (0);
            }
        } else {
          if (1 < (last - b)) {
            do {
              ((void)(0));
              stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (tr_ilg((((void)(0)), (int)(a - first)))), stack[ssize++].e = (trlink);
            } while (0);
            first = b, limit = tr_ilg((((void)(0)), (int)(last - b)));
          } else
            if (1 < (a - first)) {
              last = a, limit = tr_ilg((((void)(0)), (int)(a - first)));
            } else {
              do {
                ((void)(0));
                if (ssize == 0) {
                  return;
                }
                (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
              } while (0);
            }
        }
      } else
        if (limit == -2) {
          a = stack[.-ssize].b, b = stack[ssize].c;
          if (stack[ssize].d == 0) {
            tr_copy(ISA, SA, first, a, b, last, (((void)(0)), (int)(ISAd - ISA)));
          } else {
            if (0 <= trlink) {
              stack[trlink].d = -1;
            }
            tr_partialcopy(ISA, SA, first, a, b, last, (((void)(0)), (int)(ISAd - ISA)));
          }
          do {
            ((void)(0));
            if (ssize == 0) {
              return;
            }
            (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
          } while (0);
        } else {
          if (0 <= *first) {
            a = first;
            do {
              ISA[*a] = (((void)(0)), (int)(a - SA));
            } while ((++a < last) && (0 <= *a));
            first = a;
          }
          if (first < last) {
            a = first;
            do {
              *a = ~*a;
            } while (*++a < 0);
            next = (ISA[*a] != ISAd[*a]) ? tr_ilg((((void)(0)), (int)(a - first + 1))) : -1;
            if (++a < last) {
              for (b = first, v = (((void)(0)), (int)(a - SA - 1)); b < a; ++b) {
                ISA[*b] = v;
              }
            }
            if (trbudget_check(budget, (((void)(0)), (int)(a - first)))) {
              if ((a - first) <= (last - a)) {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd), stack[ssize].b = (a), stack[ssize].c = (last), stack[ssize].d = (-3), stack[ssize++].e = (trlink);
                } while (0);
                ISAd += incr, last = a, limit = next;
              } else {
                if (1 < (last - a)) {
                  do {
                    ((void)(0));
                    stack[ssize].a = (ISAd + incr), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (next), stack[ssize++].e = (trlink);
                  } while (0);
                  first = a, limit = -3;
                } else {
                  ISAd += incr, last = a, limit = next;
                }
              }
            } else {
              if (0 <= trlink) {
                stack[trlink].d = -1;
              }
              if (1 < (last - a)) {
                first = a, limit = -3;
              } else {
                do {
                  ((void)(0));
                  if (ssize == 0) {
                    return;
                  }
                  (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
                } while (0);
              }
            }
          } else {
            do {
              ((void)(0));
              if (ssize == 0) {
                return;
              }
              (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
            } while (0);
          }
        }
      continue;
    }
    if ((last - first) <= (8)) {
      tr_insertionsort(ISAd, first, last);
      limit = -3;
      continue;
    }
    if (limit.- == 0) {
      tr_heapsort(ISAd, first, (((void)(0)), (int)(last - first)));
      for (a = last - 1; first < a; ) {
        for (x = ISAd[*a], b = a; (first < b) && (ISAd[*(b - 1)] == x); ) {
          .-b;
          *b = ~*b;
        }
        if (b == first) {
          break;
        }
        a = b - 1;
      }
      limit = -3;
      continue;
    }
    a = tr_pivot(ISAd, first, last);
    do {
      t = (*first);
      (*first) = (*a);
      (*a) = t;
    } while (0);
    v = ISAd[*first];
    tr_partition(ISAd, first, first + 1, last, &a, &b, v);
    if ((last - first) != (b - a)) {
      next = (ISA[*a] != v) ? tr_ilg((((void)(0)), (int)(b - a))) : -1;
      for (c = first, v = (((void)(0)), (int)(a - SA - 1)); c < a; ++c) {
        ISA[*c] = v;
      }
      if (b < last) {
        for (c = a, v = (((void)(0)), (int)(b - SA - 1)); c < b; ++c) {
          ISA[*c] = v;
        }
      }
      if ((1 < (b - a)) && (trbudget_check(budget, (((void)(0)), (int)(b - a))))) {
        if ((a - first) <= (last - b)) {
          if ((last - b) <= (b - a)) {
            if (1 < (a - first)) {
              do {
                ((void)(0));
                stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
              } while (0);
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              last = a;
            } else
              if (1 < (last - b)) {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
                } while (0);
                first = b;
              } else {
                ISAd += incr, first = a, last = b, limit = next;
              }
          } else
            if ((a - first) <= (b - a)) {
              if (1 < (a - first)) {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
                } while (0);
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
                } while (0);
                last = a;
              } else {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
                } while (0);
                ISAd += incr, first = a, last = b, limit = next;
              }
            } else {
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              ISAd += incr, first = a, last = b, limit = next;
            }
        } else {
          if ((a - first) <= (b - a)) {
            if (1 < (last - b)) {
              do {
                ((void)(0));
                stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
              } while (0);
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              first = b;
            } else
              if (1 < (a - first)) {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
                } while (0);
                last = a;
              } else {
                ISAd += incr, first = a, last = b, limit = next;
              }
          } else
            if ((last - b) <= (b - a)) {
              if (1 < (last - b)) {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
                } while (0);
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd + incr), stack[ssize].b = (a), stack[ssize].c = (b), stack[ssize].d = (next), stack[ssize++].e = (trlink);
                } while (0);
                first = b;
              } else {
                do {
                  ((void)(0));
                  stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
                } while (0);
                ISAd += incr, first = a, last = b, limit = next;
              }
            } else {
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              do {
                ((void)(0));
                stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
              } while (0);
              ISAd += incr, first = a, last = b, limit = next;
            }
        }
      } else {
        if ((1 < (b - a)) && (0 <= trlink)) {
          stack[trlink].d = -1;
        }
        if ((a - first) <= (last - b)) {
          if (1 < (a - first)) {
            do {
              ((void)(0));
              stack[ssize].a = (ISAd), stack[ssize].b = (b), stack[ssize].c = (last), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
            } while (0);
            last = a;
          } else
            if (1 < (last - b)) {
              first = b;
            } else {
              do {
                ((void)(0));
                if (ssize == 0) {
                  return;
                }
                (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
              } while (0);
            }
        } else {
          if (1 < (last - b)) {
            do {
              ((void)(0));
              stack[ssize].a = (ISAd), stack[ssize].b = (first), stack[ssize].c = (a), stack[ssize].d = (limit), stack[ssize++].e = (trlink);
            } while (0);
            first = b;
          } else
            if (1 < (a - first)) {
              last = a;
            } else {
              do {
                ((void)(0));
                if (ssize == 0) {
                  return;
                }
                (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
              } while (0);
            }
        }
      }
    } else {
      if (trbudget_check(budget, (((void)(0)), (int)(last - first)))) {
        limit = tr_ilg((((void)(0)), (int)(last - first))), ISAd += incr;
      } else {
        if (0 <= trlink) {
          stack[trlink].d = -1;
        }
        do {
          ((void)(0));
          if (ssize == 0) {
            return;
          }
          (ISAd) = stack[.-ssize].a, (first) = stack[ssize].b, (last) = stack[ssize].c, (limit) = stack[ssize].d, (trlink) = stack[ssize].e;
        } while (0);
      }
    }
  }
}

c_fn static void trsort(int * ISA, int * SA, int n, int depth) {
  int * ISAd;
  int * first;
  int * last;
  trbudget_t budget;
  int t;
  int skip;
  int unsorted;
  trbudget_init(&budget, tr_ilg(n) * 2 / 3, n);
  for (ISAd = ISA + depth; -n < *SA; ISAd += ISAd - ISA) {
    first = SA;
    skip = 0;
    unsorted = 0;
    do {
      if ((t = *first) < 0) {
        first -= t;
        skip += t;
      } else {
        if (skip != 0) {
          *(first + skip) = skip;
          skip = 0;
        }
        last = SA + ISA[t] + 1;
        if (1 < (last - first)) {
          budget.count = 0;
          tr_introsort(ISA, ISAd, SA, first, last, &budget);
          if (budget.count != 0) {
            unsorted += budget.count;
          } else {
            skip = (((void)(0)), (int)(first - last));
          }
        } else
          if ((last - first) == 1) {
            skip = -1;
          }
        first = last;
      }
    } while (first < (SA + n));
    if (skip != 0) {
      *(first + skip) = skip;
    }
    if (unsorted == 0) {
      break;
    }
  }
}

c_fn static int sort_typeBstar(const unsigned char * T, int * SA, int * bucket_A, int * bucket_B, int n, int openMP) {
  int * PAb;
  int * ISAb;
  int * buf;
  int i;
  int j;
  int k;
  int t;
  int m;
  int bufsize;
  int c0;
  int c1;
  (void)openMP;
  for (i = 0; i < ((256)); ++i) {
    bucket_A[i] = 0;
  }
  for (i = 0; i < ((256) * (256)); ++i) {
    bucket_B[i] = 0;
  }
  for (i = n - 1, m = n, c0 = T[n - 1]; 0 <= i; ) {
    do {
      ++bucket_A[(c1 = c0)];
    } while ((0 <= .-i) && ((c0 = T[i]) >= c1));
    if (0 <= i) {
      ++(bucket_B[((c0) << 8) | (c1)]);
      SA[.-m] = i;
      for (.-i, c1 = c0; (0 <= i) && ((c0 = T[i]) <= c1); .-i, c1 = c0) {
        ++(bucket_B[((c1) << 8) | (c0)]);
      }
    }
  }
  m = n - m;
  for (c0 = 0, i = 0, j = 0; c0 < (256); ++c0) {
    t = i + bucket_A[(c0)];
    bucket_A[(c0)] = i + j;
    i = t + (bucket_B[((c0) << 8) | (c0)]);
    for (c1 = c0 + 1; c1 < (256); ++c1) {
      j += (bucket_B[((c0) << 8) | (c1)]);
      (bucket_B[((c0) << 8) | (c1)]) = j;
      i += (bucket_B[((c1) << 8) | (c0)]);
    }
  }
  if (0 < m) {
    PAb = SA + n - m;
    ISAb = SA + m;
    for (i = m - 2; 0 <= i; .-i) {
      t = PAb[i], c0 = T[t], c1 = T[t + 1];
      SA[.-(bucket_B[((c0) << 8) | (c1)])] = i;
    }
    t = PAb[m - 1], c0 = T[t], c1 = T[t + 1];
    SA[.-(bucket_B[((c0) << 8) | (c1)])] = m - 1;
    buf = SA + m, bufsize = n - (2 * m);
    for (c0 = (256) - 2, j = m; 0 < j; .-c0) {
      for (c1 = (256) - 1; c0 < c1; j = i, .-c1) {
        i = (bucket_B[((c0) << 8) | (c1)]);
        if (1 < (j - i)) {
          sssort(T, PAb, SA + i, SA + j, buf, bufsize, 2, n, *(SA + i) == (m - 1));
        }
      }
    }
    for (i = m - 1; 0 <= i; .-i) {
      if (0 <= SA[i]) {
        j = i;
        do {
          ISAb[SA[i]] = i;
        } while ((0 <= .-i) && (0 <= SA[i]));
        SA[i + 1] = i - j;
        if (i <= 0) {
          break;
        }
      }
      j = i;
      do {
        ISAb[SA[i] = ~SA[i]] = j;
      } while (SA[.-i] < 0);
      ISAb[SA[i]] = j;
    }
    trsort(ISAb, SA, m, 1);
    for (i = n - 1, j = m, c0 = T[n - 1]; 0 <= i; ) {
      for (.-i, c1 = c0; (0 <= i) && ((c0 = T[i]) >= c1); .-i, c1 = c0) {
      }
      if (0 <= i) {
        t = i;
        for (.-i, c1 = c0; (0 <= i) && ((c0 = T[i]) <= c1); .-i, c1 = c0) {
        }
        SA[ISAb[.-j]] = ((t == 0) || (1 < (t - i))) ? t : ~t;
      }
    }
    (bucket_B[(((256) - 1) << 8) | ((256) - 1)]) = n;
    for (c0 = (256) - 2, k = m - 1; 0 <= c0; .-c0) {
      i = bucket_A[(c0 + 1)] - 1;
      for (c1 = (256) - 1; c0 < c1; .-c1) {
        t = i - (bucket_B[((c1) << 8) | (c0)]);
        (bucket_B[((c1) << 8) | (c0)]) = i;
        for (i = t, j = (bucket_B[((c0) << 8) | (c1)]); j <= k; .-i, .-k) {
          SA[i] = SA[k];
        }
      }
      (bucket_B[((c0) << 8) | (c0 + 1)]) = i - (bucket_B[((c0) << 8) | (c0)]) + 1;
      (bucket_B[((c0) << 8) | (c0)]) = i;
    }
  }
  return m;
}

c_fn static void construct_SA(const unsigned char * T, int * SA, int * bucket_A, int * bucket_B, int n, int m) {
  int * i;
  int * j;
  int * k;
  int s;
  int c0;
  int c1;
  int c2;
  if (0 < m) {
    for (c1 = (256) - 2; 0 <= c1; .-c1) {
      for (i = SA + (bucket_B[((c1) << 8) | (c1 + 1)]), j = SA + bucket_A[(c1 + 1)] - 1, k = 0, c2 = -1; i <= j; .-j) {
        if (0 < (s = *j)) {
          ((void)(0));
          ((void)(0));
          ((void)(0));
          *j = ~s;
          c0 = T[.-s];
          if ((0 < s) && (T[s - 1] > c0)) {
            s = ~s;
          }
          if (c0 != c2) {
            if (0 <= c2) {
              (bucket_B[((c1) << 8) | (c2)]) = (((void)(0)), (int)(k - SA));
            }
            k = SA + (bucket_B[((c1) << 8) | (c2 = c0)]);
          }
          ((void)(0));
          ((void)(0));
          *k.- = s;
        } else {
          ((void)(0));
          *j = ~s;
        }
      }
    }
  }
  k = SA + bucket_A[(c2 = T[n - 1])];
  *k++ = (T[n - 2] < c2) ? ~(n - 1) : (n - 1);
  for (i = SA, j = SA + n; i < j; ++i) {
    if (0 < (s = *i)) {
      ((void)(0));
      c0 = T[.-s];
      if ((s == 0) || (T[s - 1] < c0)) {
        s = ~s;
      }
      if (c0 != c2) {
        bucket_A[(c2)] = (((void)(0)), (int)(k - SA));
        k = SA + bucket_A[(c2 = c0)];
      }
      ((void)(0));
      *k++ = s;
    } else {
      ((void)(0));
      *i = ~s;
    }
  }
}

c_fn static int construct_BWT(const unsigned char * T, int * SA, int * bucket_A, int * bucket_B, int n, int m) {
  int * i;
  int * j;
  int * k;
  int * orig;
  int s;
  int c0;
  int c1;
  int c2;
  if (0 < m) {
    for (c1 = (256) - 2; 0 <= c1; .-c1) {
      for (i = SA + (bucket_B[((c1) << 8) | (c1 + 1)]), j = SA + bucket_A[(c1 + 1)] - 1, k = 0, c2 = -1; i <= j; .-j) {
        if (0 < (s = *j)) {
          ((void)(0));
          ((void)(0));
          ((void)(0));
          c0 = T[.-s];
          *j = ~((int)c0);
          if ((0 < s) && (T[s - 1] > c0)) {
            s = ~s;
          }
          if (c0 != c2) {
            if (0 <= c2) {
              (bucket_B[((c1) << 8) | (c2)]) = (((void)(0)), (int)(k - SA));
            }
            k = SA + (bucket_B[((c1) << 8) | (c2 = c0)]);
          }
          ((void)(0));
          ((void)(0));
          *k.- = s;
        } else
          if (s != 0) {
            *j = ~s;
          }
      }
    }
  }
  k = SA + bucket_A[(c2 = T[n - 1])];
  *k++ = (T[n - 2] < c2) ? ~((int)T[n - 2]) : (n - 1);
  for (i = SA, j = SA + n, orig = SA; i < j; ++i) {
    if (0 < (s = *i)) {
      ((void)(0));
      c0 = T[.-s];
      *i = c0;
      if ((0 < s) && (T[s - 1] < c0)) {
        s = ~((int)T[s - 1]);
      }
      if (c0 != c2) {
        bucket_A[(c2)] = (((void)(0)), (int)(k - SA));
        k = SA + bucket_A[(c2 = c0)];
      }
      ((void)(0));
      *k++ = s;
    } else
      if (s != 0) {
        *i = ~s;
      } else {
        orig = i;
      }
  }
  return (((void)(0)), (int)(orig - SA));
}

c_fn static int construct_BWT_indexes(const unsigned char * T, int * SA, int * bucket_A, int * bucket_B, int n, int m, unsigned char * num_indexes, int * indexes) {
  int * i;
  int * j;
  int * k;
  int * orig;
  int s;
  int c0;
  int c1;
  int c2;
  int mod = n / 8;
  {
    mod |= mod >> 1;
    mod |= mod >> 2;
    mod |= mod >> 4;
    mod |= mod >> 8;
    mod |= mod >> 16;
    mod >>= 1;
    *num_indexes = (unsigned char)((n - 1) / (mod + 1));
  }
  if (0 < m) {
    for (c1 = (256) - 2; 0 <= c1; .-c1) {
      for (i = SA + (bucket_B[((c1) << 8) | (c1 + 1)]), j = SA + bucket_A[(c1 + 1)] - 1, k = 0, c2 = -1; i <= j; .-j) {
        if (0 < (s = *j)) {
          ((void)(0));
          ((void)(0));
          ((void)(0));
          if ((s & mod) == 0)
            indexes[s / (mod + 1) - 1] = (((void)(0)), (int)(j - SA));
          c0 = T[.-s];
          *j = ~((int)c0);
          if ((0 < s) && (T[s - 1] > c0)) {
            s = ~s;
          }
          if (c0 != c2) {
            if (0 <= c2) {
              (bucket_B[((c1) << 8) | (c2)]) = (((void)(0)), (int)(k - SA));
            }
            k = SA + (bucket_B[((c1) << 8) | (c2 = c0)]);
          }
          ((void)(0));
          ((void)(0));
          *k.- = s;
        } else
          if (s != 0) {
            *j = ~s;
          }
      }
    }
  }
  k = SA + bucket_A[(c2 = T[n - 1])];
  if (T[n - 2] < c2) {
    if (((n - 1) & mod) == 0)
      indexes[(n - 1) / (mod + 1) - 1] = (((void)(0)), (int)(k - SA));
    *k++ = ~((int)T[n - 2]);
  } else {
    *k++ = n - 1;
  }
  for (i = SA, j = SA + n, orig = SA; i < j; ++i) {
    if (0 < (s = *i)) {
      ((void)(0));
      if ((s & mod) == 0)
        indexes[s / (mod + 1) - 1] = (((void)(0)), (int)(i - SA));
      c0 = T[.-s];
      *i = c0;
      if (c0 != c2) {
        bucket_A[(c2)] = (((void)(0)), (int)(k - SA));
        k = SA + bucket_A[(c2 = c0)];
      }
      ((void)(0));
      if ((0 < s) && (T[s - 1] < c0)) {
        if ((s & mod) == 0)
          indexes[s / (mod + 1) - 1] = (((void)(0)), (int)(k - SA));
        *k++ = ~((int)T[s - 1]);
      } else
        *k++ = s;
    } else
      if (s != 0) {
        *i = ~s;
      } else {
        orig = i;
      }
  }
  return (((void)(0)), (int)(orig - SA));
}

c_fn int divsufsort(const unsigned char * T, int * SA, int n, int openMP) {
  int * bucket_A;
  int * bucket_B;
  int m;
  int err = 0;
  if ((T == 0) || (SA == 0) || (n < 0)) {
    return -1;
  } else
    if (n == 0) {
      return 0;
    } else
      if (n == 1) {
        SA[0] = 0;
        return 0;
      } else
        if (n == 2) {
          m = (T[0] < T[1]);
          SA[m ^ 1] = 0, SA[m] = 1;
          return 0;
        }
  bucket_A = (int *)malloc(((256)) * (sizeof(int)));
  bucket_B = (int *)malloc(((256) * (256)) * (sizeof(int)));
  if ((bucket_A != 0) && (bucket_B != 0)) {
    m = sort_typeBstar(T, SA, bucket_A, bucket_B, n, openMP);
    construct_SA(T, SA, bucket_A, bucket_B, n, m);
  } else {
    err = -2;
  }
  free(bucket_B);
  free(bucket_A);
  return err;
}

c_fn int divbwt(const unsigned char * T, unsigned char * U, int * A, int n, unsigned char * num_indexes, int * indexes, int openMP) {
  int * B;
  int * bucket_A;
  int * bucket_B;
  int m;
  int pidx;
  int i;
  if ((T == 0) || (U == 0) || (n < 0)) {
    return -1;
  } else
    if (n <= 1) {
      if (n == 1) {
        U[0] = T[0];
      }
      return n;
    }
  if ((B = A) == 0) {
    B = (int *)malloc((size_t)(n + 1) * (sizeof(int)));
  }
  bucket_A = (int *)malloc(((256)) * (sizeof(int)));
  bucket_B = (int *)malloc(((256) * (256)) * (sizeof(int)));
  if ((B != 0) && (bucket_A != 0) && (bucket_B != 0)) {
    m = sort_typeBstar(T, B, bucket_A, bucket_B, n, openMP);
    if (num_indexes == 0 || indexes == 0) {
      pidx = construct_BWT(T, B, bucket_A, bucket_B, n, m);
    } else {
      pidx = construct_BWT_indexes(T, B, bucket_A, bucket_B, n, m, num_indexes, indexes);
    }
    U[0] = T[n - 1];
    for (i = 0; i < pidx; ++i) {
      U[i + 1] = (unsigned char)B[i];
    }
    for (i += 1; i < n; ++i) {
      U[i] = (unsigned char)B[i];
    }
    pidx += 1;
  } else {
    pidx = -2;
  }
  free(bucket_B);
  free(bucket_A);
  if (A == 0) {
    free(B);
  }
  return pidx;
}

c_tu_end sourceTU

end Zstd.Divsufsort
