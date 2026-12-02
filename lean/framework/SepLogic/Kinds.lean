import C99.Semantics
import SepLogic.KindAttr

/-!
# Integer Kinds, Evaluated (`SepLogic.Kinds`)

`IntKind.promote` and `IntKind.usualArith` on every concrete kind, as equations that
hold by computation. Rewriting with them by `dsimp` turns a value such as
`Val.int (usualArith .u8 .i32) (BitVec.ofInt (usualArith .u8 .i32).bits (if …))`
into `Val.int .i32 (BitVec.ofInt 32 …)`; without that, the terms the symbolic executor
carries double in size at every operator.
-/

namespace C99.Logic

open Machine C99

@[c_kind] theorem promote_i8 : IntKind.promote .i8 = .i32 := rfl
@[c_kind] theorem promote_u8 : IntKind.promote .u8 = .i32 := rfl
@[c_kind] theorem promote_i16 : IntKind.promote .i16 = .i32 := rfl
@[c_kind] theorem promote_u16 : IntKind.promote .u16 = .i32 := rfl
@[c_kind] theorem promote_i32 : IntKind.promote .i32 = .i32 := rfl
@[c_kind] theorem promote_u32 : IntKind.promote .u32 = .u32 := rfl
@[c_kind] theorem promote_i64 : IntKind.promote .i64 = .i64 := rfl
@[c_kind] theorem promote_u64 : IntKind.promote .u64 = .u64 := rfl
@[c_kind] theorem usualArith_i8_i8 : IntKind.usualArith .i8 .i8 = .i32 := rfl
@[c_kind] theorem usualArith_i8_u8 : IntKind.usualArith .i8 .u8 = .i32 := rfl
@[c_kind] theorem usualArith_i8_i16 : IntKind.usualArith .i8 .i16 = .i32 := rfl
@[c_kind] theorem usualArith_i8_u16 : IntKind.usualArith .i8 .u16 = .i32 := rfl
@[c_kind] theorem usualArith_i8_i32 : IntKind.usualArith .i8 .i32 = .i32 := rfl
@[c_kind] theorem usualArith_i8_u32 : IntKind.usualArith .i8 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_i8_i64 : IntKind.usualArith .i8 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_i8_u64 : IntKind.usualArith .i8 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_u8_i8 : IntKind.usualArith .u8 .i8 = .i32 := rfl
@[c_kind] theorem usualArith_u8_u8 : IntKind.usualArith .u8 .u8 = .i32 := rfl
@[c_kind] theorem usualArith_u8_i16 : IntKind.usualArith .u8 .i16 = .i32 := rfl
@[c_kind] theorem usualArith_u8_u16 : IntKind.usualArith .u8 .u16 = .i32 := rfl
@[c_kind] theorem usualArith_u8_i32 : IntKind.usualArith .u8 .i32 = .i32 := rfl
@[c_kind] theorem usualArith_u8_u32 : IntKind.usualArith .u8 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_u8_i64 : IntKind.usualArith .u8 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_u8_u64 : IntKind.usualArith .u8 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_i16_i8 : IntKind.usualArith .i16 .i8 = .i32 := rfl
@[c_kind] theorem usualArith_i16_u8 : IntKind.usualArith .i16 .u8 = .i32 := rfl
@[c_kind] theorem usualArith_i16_i16 : IntKind.usualArith .i16 .i16 = .i32 := rfl
@[c_kind] theorem usualArith_i16_u16 : IntKind.usualArith .i16 .u16 = .i32 := rfl
@[c_kind] theorem usualArith_i16_i32 : IntKind.usualArith .i16 .i32 = .i32 := rfl
@[c_kind] theorem usualArith_i16_u32 : IntKind.usualArith .i16 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_i16_i64 : IntKind.usualArith .i16 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_i16_u64 : IntKind.usualArith .i16 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_u16_i8 : IntKind.usualArith .u16 .i8 = .i32 := rfl
@[c_kind] theorem usualArith_u16_u8 : IntKind.usualArith .u16 .u8 = .i32 := rfl
@[c_kind] theorem usualArith_u16_i16 : IntKind.usualArith .u16 .i16 = .i32 := rfl
@[c_kind] theorem usualArith_u16_u16 : IntKind.usualArith .u16 .u16 = .i32 := rfl
@[c_kind] theorem usualArith_u16_i32 : IntKind.usualArith .u16 .i32 = .i32 := rfl
@[c_kind] theorem usualArith_u16_u32 : IntKind.usualArith .u16 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_u16_i64 : IntKind.usualArith .u16 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_u16_u64 : IntKind.usualArith .u16 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_i32_i8 : IntKind.usualArith .i32 .i8 = .i32 := rfl
@[c_kind] theorem usualArith_i32_u8 : IntKind.usualArith .i32 .u8 = .i32 := rfl
@[c_kind] theorem usualArith_i32_i16 : IntKind.usualArith .i32 .i16 = .i32 := rfl
@[c_kind] theorem usualArith_i32_u16 : IntKind.usualArith .i32 .u16 = .i32 := rfl
@[c_kind] theorem usualArith_i32_i32 : IntKind.usualArith .i32 .i32 = .i32 := rfl
@[c_kind] theorem usualArith_i32_u32 : IntKind.usualArith .i32 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_i32_i64 : IntKind.usualArith .i32 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_i32_u64 : IntKind.usualArith .i32 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_u32_i8 : IntKind.usualArith .u32 .i8 = .u32 := rfl
@[c_kind] theorem usualArith_u32_u8 : IntKind.usualArith .u32 .u8 = .u32 := rfl
@[c_kind] theorem usualArith_u32_i16 : IntKind.usualArith .u32 .i16 = .u32 := rfl
@[c_kind] theorem usualArith_u32_u16 : IntKind.usualArith .u32 .u16 = .u32 := rfl
@[c_kind] theorem usualArith_u32_i32 : IntKind.usualArith .u32 .i32 = .u32 := rfl
@[c_kind] theorem usualArith_u32_u32 : IntKind.usualArith .u32 .u32 = .u32 := rfl
@[c_kind] theorem usualArith_u32_i64 : IntKind.usualArith .u32 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_u32_u64 : IntKind.usualArith .u32 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_i64_i8 : IntKind.usualArith .i64 .i8 = .i64 := rfl
@[c_kind] theorem usualArith_i64_u8 : IntKind.usualArith .i64 .u8 = .i64 := rfl
@[c_kind] theorem usualArith_i64_i16 : IntKind.usualArith .i64 .i16 = .i64 := rfl
@[c_kind] theorem usualArith_i64_u16 : IntKind.usualArith .i64 .u16 = .i64 := rfl
@[c_kind] theorem usualArith_i64_i32 : IntKind.usualArith .i64 .i32 = .i64 := rfl
@[c_kind] theorem usualArith_i64_u32 : IntKind.usualArith .i64 .u32 = .i64 := rfl
@[c_kind] theorem usualArith_i64_i64 : IntKind.usualArith .i64 .i64 = .i64 := rfl
@[c_kind] theorem usualArith_i64_u64 : IntKind.usualArith .i64 .u64 = .u64 := rfl
@[c_kind] theorem usualArith_u64_i8 : IntKind.usualArith .u64 .i8 = .u64 := rfl
@[c_kind] theorem usualArith_u64_u8 : IntKind.usualArith .u64 .u8 = .u64 := rfl
@[c_kind] theorem usualArith_u64_i16 : IntKind.usualArith .u64 .i16 = .u64 := rfl
@[c_kind] theorem usualArith_u64_u16 : IntKind.usualArith .u64 .u16 = .u64 := rfl
@[c_kind] theorem usualArith_u64_i32 : IntKind.usualArith .u64 .i32 = .u64 := rfl
@[c_kind] theorem usualArith_u64_u32 : IntKind.usualArith .u64 .u32 = .u64 := rfl
@[c_kind] theorem usualArith_u64_i64 : IntKind.usualArith .u64 .i64 = .u64 := rfl
@[c_kind] theorem usualArith_u64_u64 : IntKind.usualArith .u64 .u64 = .u64 := rfl

@[c_kind] theorem ite_true_eq_true {α : Sort _} (a b : α) : (if true = true then a else b) = a := rfl

@[c_kind] theorem ite_false_eq_true {α : Sort _} (a b : α) : (if false = true then a else b) = b := rfl

/-! The semantics of a shift tests which of the two shifts it is. -/

@[c_kind] theorem shl_beq_shl : (BinOp.shl == BinOp.shl) = true := rfl

@[c_kind] theorem shr_beq_shl : (BinOp.shr == BinOp.shl) = false := rfl

end C99.Logic
