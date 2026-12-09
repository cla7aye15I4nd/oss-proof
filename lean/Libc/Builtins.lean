import Libc.MemStr

/-!
# C11 Atomic & Compiler Builtin Model (`Libc.Builtins`)

Executable model of `__c11_atomic_*`, `__builtin_{ctz,clz,popcount,bswap}*`,
`__builtin_{add,sub,mul}_overflow`, `__builtin_expect`, `__builtin_prefetch`, and
`__builtin_constant_p`. Atomics run sequentially: the model has one thread.
-/

namespace Libc

open Core Semantics

def atomicInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .u32 v] =>
    match m.writeTyped {} b off sub (.int .u32) (.int .u32 v) with
    | some m' => .ok .void m' os
    | none => .ub
  | _ => .ub

def atomicLoad (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 _] =>
    match m.readTyped {} b off sub (.int .u32) with
    | some (.int .u32 v) => .ok (.int .u32 v) m os
    | _ => .ub
  | _ => .ub

/-- `__c11_atomic_fetch_add` / `_sub`: store `f old dv`, return `old`. -/
def atomicFetch (f : BitVec 32 → BitVec 32 → BitVec 32) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .u32 dv, .int .i32 _] =>
    match m.readTyped {} b off sub (.int .u32) with
    | some (.int .u32 old) =>
      match m.writeTyped {} b off sub (.int .u32) (.int .u32 (f old dv)) with
      | some m' => .ok (.int .u32 old) m' os
      | none => .ub
    | _ => .ub
  | _ => .ub

/-- Count trailing (`fn` starts with `__builtin_ctz`) or leading zeros of a nonzero `k`-typed value. -/
def bitscan (fn : String) (k : IntKind) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int k' x] =>
    if k' = k ∧ x.toNat ≠ 0 then
      .ok (.int .i32 (BitVec.ofNat 32 (if fn.startsWith "__builtin_ctz" then ((List.range k'.bits).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0 else ((List.range k'.bits).find? (fun i => ((x.toNat >>> (k'.bits - 1 - i)) &&& 1) == 1)).getD 0))) m os
    else .ub
  | _ => .ub

def popcountl (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 x] => .ok (.int .i32 (BitVec.ofNat 32 (((List.range 64).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length))) m os
  | _ => .ub

def bswap64 (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 x] => .ok (.int .u64 (BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc ||| (((x.toNat >>> (8 * i)) &&& 0xFF) <<< (8 * (7 - i)))) 0))) m os
  | _ => .ub

/-- `__builtin_{add,sub,mul}_overflow`: store the wrapped result, return whether it overflowed. -/
def arithOverflow (fn : String) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int k a, .int k2 b, .ptr blk off sub] =>
    if h : k2 = k then
      match m.writeTyped {} blk off sub (.int k) (.int k (BitVec.ofInt k.bits (arithOvfRes fn k a (h ▸ b)))) with
      | some m' => .ok (.bool (!k.inRange (arithOvfRes fn k a (h ▸ b)))) m' os
      | none => .ub
    else .ub
  | _ => .ub

def expect (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i64 e, .int .i64 _] => .ok (.int .i64 e) m os
  | _ => .ub

def constantP (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [_] => .ok (.int .i32 (if o.fail then 1 else 0)) m os
  | _ => .ub

end Libc
