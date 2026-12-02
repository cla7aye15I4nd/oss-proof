import C99.DSL.Elab

namespace C99.DSL.Smoke

open Machine

c_header_begin smokeHdr "smoke.h"

c_include "stdarg.h"

c_typedef unsigned int u32_t;
c_typedef unsigned short u16_t;
c_typedef unsigned char byte_t;

c_typedef struct smoke_node_s {
  union {
    u16_t freq;
    u16_t code;
  } fc;
  union {
    u16_t dad;
    u16_t len;
  } dl;
} smoke_node;

c_typedef struct {
  u16_t code;
} code;

c_define_field Freq := fc, freq
c_define_field Code := fc, code
c_define_field Len := dl, len

c_pp "#define SMOKE_FLAG 0x10"
c_define_const SMOKE_FLAG := 0x10
c_macro SMOKE_DOUBLE(x) := ((x) + (x))

c_struct smoke_bits {
  unsigned int lo : 3;
  int neg : 2;
  unsigned int : 0;
  unsigned int high : 1;
  unsigned char tail;
};

c_enum smoke_mode {
  MODE_INIT = 0,
  MODE_COPY,
  MODE_DONE = SMOKE_FLAG + 1
};

c_macro DOUBLE_SUM(a, b) := ((a) + (b))

c_typedef_fn int smoke_binop_fn(int, int);

c_struct smoke_aligned_s {
  int a;
  __c_aligned(16) int b;
} c_aligned(16);

c_struct smoke_packed_s {
  unsigned char tag;
  unsigned int val;
} c_packed;

c_struct smoke_bool_bits {
  _Bool flag : 1;
  unsigned char pad : 7;
  _Bool ready;
};

c_struct smoke_anon_s {
  int tag;
  union {
    int i;
    double d;
  };
  struct {
    short x;
    short y;
  };
};

c_struct smoke_pair {
  int x;
  int y;
};

c_struct smoke_nested {
  struct smoke_pair inner;
  int z;
};

c_enum smoke_aligns {
  ALIGN_LONG = (__alignof(long)),
  ALIGN_DOUBLE = (alignof(double)),
  ALIGN_STRUCT = (_Alignof(struct smoke_aligned_s))
};

c_proto extern inline int smoke_ext_inline(int x);

c_header_end smokeHdr

c_tu_begin smokeTU "smoke.c"

c_include_local "smoke.h"

c_typedef u32_t (*pair_fn)(u32_t, u32_t);

c_define STEP_MAX := 8
c_stmt_macro ACC_ONE(p, i) := { total += (p)[i]; step++; }
c_stmt_macro ACC_TWO(p, i) := { ACC_ONE(p, i); ACC_ONE(p, i + 1); }

c_global static const u16_t kTable[2][3] = { {1, 2, 3}, {4, 5, 6} };
c_global static const smoke_node kNodes[2] = { {{1}, {2}}, {{3}, {4}} };
c_global static int kTentative;
c_global static int kTentative = 42;
c_global static const struct smoke_pair kPairInit = { .y = 20, .x = 10 };
c_global static const char kRawBytes[] = __c_bytes "0102007f";

c_fn static int smoke_sub(int a, int b) {
  return a - b;
}

c_fn static u32_t helper_add(u32_t a, u32_t b) {
  return a + b;
}

c_fn static unsigned rev_bits(unsigned code, int len) {
  unsigned res = 0;
  do {
    res |= code & 1;
    code >>= 1;
    res <<= 1;
  } while (.-len > 0);
  return res >> 1;
}

c_fn int smoke_entry(const byte_t *in, unsigned c_arg, enum smoke_mode mode, const char *fmt, ...)
  requires ptr_or_null(in) && fmt == fmt && vaArgs == vaArgs;
  requires c_arg >= 0 && mode >= 0;
  modifies nothing;
  ensures  ret == ret && view' == view;
{
  const byte_t *from = in;
  const byte_t *end = in + 4;
  unsigned char const *words = (unsigned char const *)from;
  u32_t total = 0;
  int step = 0;
  int have = 3;
  int n = 2;
  int ret = 0;
  smoke_node node;
  va_list ap;
  pair_fn fn = helper_add;

  node.Freq = (u16_t)((c_arg) + 1);
  node.Len = (u16_t)kTable[1][2] + (u16_t)rev_bits(c_arg, 4);
  total = DOUBLE_SUM(node.Freq, fn(1U, (u32_t)SMOKE_FLAG));
  total += (u32_t)sizeof(*from) + (u32_t)sizeof(smoke_node);

  while (have.-) {
    if (words < end) {
      ACC_TWO(words, 0);
      total = (c_arg) - 1;
    }
  }

  do {
    .-n;
    if (n == 1) goto back_step;
    break;
  back_step:
    total++;
  } while (n > 0);

  switch (mode) {
    case MODE_INIT:
    case MODE_COPY:
      ret = (int)total;
      break;
    case MODE_DONE:
      ret = 1;
      goto leave;
    default:
      ret = -1;
      break;
  }

  va_start(ap, fmt);
  va_end(ap);

leave:
  return ret + (int)step;
}

c_fn int smoke_unified_features(int * restrict dst, const int * restrict src, int n, ...) {
  _Bool ok = (_Bool)n;
  float f = __c_flt "1.5f";
  double d = __c_flt "2.5";
  long double ld = __c_flt "3.5L";
  __int128 big = 1;
  unsigned __int128 ubig = 2U;
  _Atomic(int) atom = 0;
  __c_vector(16) int vec = { 1, 2, 3, 4 };
  __c_aligned(16) int aligned_local = 7;
  smoke_binop_fn *op = smoke_sub;
  int compat = __builtin_types_compatible_p(__c_fn_type(int (*)(int, int)), smoke_binop_fn);
  int se = __c_stmt_expr({
    int tmp = n;
    if (tmp > 0) {
      __asm__("" : "+r"(tmp) : : "cc");
      tmp = tmp + 1;
    } else {
      tmp = 0;
    }
    tmp;
  });
  struct smoke_pair p1 = (struct smoke_pair){ 1, 2 };
  struct smoke_pair p2 = (struct smoke_pair){ .y = 4, .x = 3 };
  struct smoke_pair p3 = { .x = 5, .y = 6 };
  struct smoke_anon_s an = { 1, { 2 }, { 3, 4 } };
  unsigned long off1 = __builtin_offsetof(struct smoke_pair, y);
  unsigned long off2 = __builtin_offsetof(struct smoke_nested, inner.y);
  unsigned long al1 = alignof(struct smoke_aligned_s);
  va_list ap2;
  int va_v = 0;

  __asm__("" : "+r"(se) : "r"(n) : "memory");
  va_start(ap2, n);
  va_v = va_arg(ap2, int);
  va_end(ap2);

  switch (n) {
    case 0:
      se++;
      __c_fallthrough;
    case 1:
      se += 2;
      break;
    default:
      break;
  }

  *dst = *src + op(p1.x + p2.y + p3.x, (int)off1 + (int)off2 + (int)al1) + an.i + (int)an.x +
    aligned_local + compat + se + va_v + (int)ok + (int)f + (int)d + (int)ld +
    (int)big + (int)ubig + (int)atom + vec[0] + kTentative + kPairInit.x + (int)kRawBytes[0];
  return *dst;
}

c_tu_end smokeTU

example : List (C99.FnContract Unit) := smokeTUContracts

private def bitTags := collectTagEnv smokeHdr.items

example : fieldLayout? bitTags (.structTy "smoke_bits") "neg" = some (0, .bitField (.int .i32) 2 3) := by cbv
example : fieldLayout? bitTags (.structTy "smoke_bits") "high" = some (4, .bitField (.int .u32) 1 0) := by cbv
example : fieldLayout? bitTags (.structTy "smoke_bits") "tail" = some (5, .int .u8) := by cbv
example : sizeofTy bitTags (.structTy "smoke_bits") = 8 := by cbv

example : alignofTy bitTags (.structTy "smoke_aligned_s") = 16 := by cbv
example : sizeofTy bitTags (.structTy "smoke_aligned_s") = 32 := by cbv
example : alignofTy bitTags (.structTy "smoke_packed_s") = 1 := by cbv
example : sizeofTy bitTags (.structTy "smoke_packed_s") = 5 := by cbv
example : fieldLayout? bitTags (.structTy "smoke_bool_bits") "flag" = some (0, .bitField .bool 1 0) := by cbv
example : fieldLayout? bitTags (.structTy "smoke_bool_bits") "ready" = some (1, .bool) := by cbv
example : memberPath? bitTags (.structTy "smoke_nested") ["inner", "y"] = some (4, .int .i32) := by cbv
example : sizeofTy bitTags .bool = 1 := by cbv
example : sizeofTy bitTags (.flt .f32) = 4 := by cbv
example : sizeofTy bitTags (.flt .f64) = 8 := by cbv
example : sizeofTy bitTags (.flt .f80) = 16 := by cbv
example : sizeofTy bitTags (.int128 true) = 16 := by cbv
example : sizeofTy bitTags (.vector (.int .i32) 16) = 16 := by cbv
example (m : Mem) : Sem.castVal m .bool (.int .i32 42) = some (.int .u8 1) := by cbv
example (m : Mem) : Sem.castVal m .bool (.int .i32 0) = some (.int .u8 0) := by cbv
example : Sem.bitFieldBits .bool 1 42 = 1 := by cbv
example : Sem.bitFieldVal .bool 1 1 = some (Sem.ofIntCast .i32 1) := by cbv
example : ((Sem.tuOwnGlobals smokeTU.items).filter (fun (_, d) => d.name == "kTentative")).length = 1 := by cbv

/-- Updating a one-bit flag preserves every higher bit for every prior byte. -/
example (old value : Nat) :
    replaceFieldBits old 1 0 value / 2 = old / 2 ∧
    fieldBits (replaceFieldBits old 1 0 value) 1 0 = value % 2 := by
  simp [replaceFieldBits, fieldBits]
  omega

-- Regression tests for `replaceFieldBits` at `shift > 0` and multi-byte widths.
example : replaceFieldBits 0 4 4 3 = 48 := by decide
example : replaceFieldBits 0xA5 4 4 3 = 0x35 := by decide
example : replaceFieldBits 0xA5 4 4 0x13 = 0x35 := by decide
example : replaceFieldBits 0xDEBC3A 12 4 0x567 = 0xDE567A := by decide
example : fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 12 4 = 0x567 := by decide
example : fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 4 0 = 0xA := by decide
example : fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 8 16 = 0xDE := by decide

private theorem replaceFieldBits_decomp (raw w sh v : Nat) :
    replaceFieldBits raw w sh v =
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
  unfold replaceFieldBits fieldBits
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hdiv1 : raw = raw % 2 ^ sh + (raw / 2 ^ sh) * 2 ^ sh := by
    have := Nat.div_add_mod raw (2 ^ sh); rw [Nat.mul_comm] at this; omega
  have hdiv2 : raw / 2 ^ sh = (raw / 2 ^ sh) % 2 ^ w + ((raw / 2 ^ sh) / 2 ^ w) * 2 ^ w := by
    have := Nat.div_add_mod (raw / 2 ^ sh) (2 ^ w); rw [Nat.mul_comm] at this; omega
  have hdiv3 : (raw / 2 ^ sh) / 2 ^ w = raw / 2 ^ (sh + w) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hmul : (raw / 2 ^ sh) * 2 ^ sh =
      ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
    calc (raw / 2 ^ sh) * 2 ^ sh
        = ((raw / 2 ^ sh) % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
            rw [← hdiv3, ← hdiv2]
      _ = ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * (2 ^ w * 2 ^ sh) := by
            rw [Nat.add_mul, Nat.mul_assoc]
      _ = ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
            rw [Nat.mul_comm (2 ^ w) (2 ^ sh), ← Nat.pow_add]
  have hraw : raw = raw % 2 ^ sh + ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh +
      (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by omega
  omega

/-- General bit-field round-trip for all `raw`, width `w`, shift `sh`, and value `v`. -/
theorem fieldBits_replaceFieldBits (raw w sh v : Nat) :
    fieldBits (replaceFieldBits raw w sh v) w sh = v % 2 ^ w := by
  rw [replaceFieldBits_decomp]
  unfold fieldBits
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) = ((raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ w), ← Nat.mul_assoc]
  have hgroup :
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) =
        raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) := by
    rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ sh)]
  rw [hgroup, Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh),
      Nat.div_eq_of_lt (Nat.mod_lt raw (Nat.two_pow_pos sh)), Nat.zero_add,
      Nat.mul_comm (raw / 2 ^ (sh + w)) (2 ^ w), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.mod_lt v (Nat.two_pow_pos w))]

/-- Replacing bits `[sh, sh + w)` preserves any lower adjacent/disjoint field `[sh', sh' + w')`. -/
theorem fieldBits_replaceFieldBits_lo {raw w sh v w' sh' : Nat}
    (hdisj : sh' + w' ≤ sh) :
    fieldBits (replaceFieldBits raw w sh v) w' sh' = fieldBits raw w' sh' := by
  have hmod : ∀ x k : Nat, fieldBits (x + 2 ^ sh * k) w' sh' = fieldBits x w' sh' := by
    intro x k
    unfold fieldBits
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hsh : 2 ^ sh = 2 ^ sh' * (2 ^ w' * 2 ^ (sh - (sh' + w'))) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc, Nat.add_sub_cancel' hdisj]
    have hmul : 2 ^ sh * k = 2 ^ sh' * (2 ^ w' * (2 ^ (sh - (sh' + w')) * k)) := by
      rw [hsh, Nat.mul_assoc, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh'), Nat.add_mul_mod_self_left]
  have hpow : (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) = ((raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ w), ← Nat.mul_assoc]
  have hgroup :
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) =
        raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) := by
    rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ sh)]
  have hraw : raw = raw % 2 ^ sh + 2 ^ sh * (raw / 2 ^ sh) := by
    have := Nat.div_add_mod raw (2 ^ sh); omega
  calc fieldBits (replaceFieldBits raw w sh v) w' sh'
      = fieldBits (raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w)) w' sh' := by
          rw [replaceFieldBits_decomp, hgroup]
    _ = fieldBits (raw % 2 ^ sh) w' sh' := hmod _ _
    _ = fieldBits (raw % 2 ^ sh + 2 ^ sh * (raw / 2 ^ sh)) w' sh' := (hmod _ _).symm
    _ = fieldBits raw w' sh' := by rw [← hraw]

/-- Replacing bits `[sh, sh + w)` preserves any upper adjacent/disjoint field `[sh', sh' + w')`. -/
theorem fieldBits_replaceFieldBits_hi {raw w sh v w' sh' : Nat}
    (hdisj : sh + w ≤ sh') :
    fieldBits (replaceFieldBits raw w sh v) w' sh' = fieldBits raw w' sh' := by
  rw [replaceFieldBits_decomp]
  unfold fieldBits
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hlm : raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh < 2 ^ (sh + w) := by
    have h1 : raw % 2 ^ sh < 2 ^ sh := Nat.mod_lt raw (Nat.two_pow_pos sh)
    have h2 : v % 2 ^ w + 1 ≤ 2 ^ w := Nat.mod_lt v (Nat.two_pow_pos w)
    have h3 : (v % 2 ^ w + 1) * 2 ^ sh ≤ 2 ^ w * 2 ^ sh := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ w), ← Nat.pow_add] at h3
    omega
  have hdiv_step :
      (raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w)) / 2 ^ (sh + w) =
        raw / 2 ^ (sh + w) := by
    rw [Nat.mul_comm (raw / 2 ^ (sh + w)) (2 ^ (sh + w)),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos (sh + w)),
        Nat.div_eq_of_lt hlm, Nat.zero_add]
  have hpow : 2 ^ sh' = 2 ^ (sh + w) * 2 ^ (sh' - (sh + w)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hdisj]
  rw [hpow, ← Nat.div_div_eq_div_mul, hdiv_step, Nat.div_div_eq_div_mul]

example : Sem.bitFieldVal (.int .i32) 2 3 = some (Sem.ofIntCast .i32 (-1)) := by cbv

end C99.DSL.Smoke
