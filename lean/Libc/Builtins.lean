import Libc.MemStr

/-!
# C11 Atomic & Compiler Builtin Specifications (`Libc.Builtins`)

Adversarial specifications of `__c11_atomic_*`, `__builtin_{ctz,clz,popcount,bswap}*`,
`__builtin_{add,sub,mul}_overflow`, `__builtin_expect`, `__builtin_prefetch`,
`__builtin_constant_p`, and `__builtin_{memcpy,memmove,memset}`.
-/

namespace Libc

open Core Semantics

inductive BuiltinsOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | atomic_init_ok (b : BlockId) (off : Int64) (sub : SubObj) (v : BitVec 32) (m m' : Mem) (os : OSState)
      (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 v) = some m') :
      BuiltinsOk pol "__c11_atomic_init" [.ptr b off sub, .int .u32 v] m os .void m' os
  | atomic_load_ok (b : BlockId) (off : Int64) (sub : SubObj) (v mo : BitVec 32) (m : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 v)) :
      BuiltinsOk pol "__c11_atomic_load" [.ptr b off sub, .int .i32 mo] m os (.int .u32 v) m os
  | atomic_fetch_add_ok (b : BlockId) (off : Int64) (sub : SubObj) (old dv mo : BitVec 32) (m m' : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 old))
      (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 (old + dv)) = some m') :
      BuiltinsOk pol "__c11_atomic_fetch_add" [.ptr b off sub, .int .u32 dv, .int .i32 mo] m os (.int .u32 old) m' os
  | atomic_fetch_sub_ok (b : BlockId) (off : Int64) (sub : SubObj) (old dv mo : BitVec 32) (m m' : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 old))
      (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 (old - dv)) = some m') :
      BuiltinsOk pol "__c11_atomic_fetch_sub" [.ptr b off sub, .int .u32 dv, .int .i32 mo] m os (.int .u32 old) m' os
  | builtin_bitscan_ok (fn : String) (k : IntKind) (x : BitVec k.bits) (m : Mem) (os : OSState) (hnz : x.toNat ≠ 0)
      (hk : (fn ∈ ["__builtin_ctz", "__builtin_clz"] ∧ k = .u32) ∨ (fn ∈ ["__builtin_ctzl", "__builtin_ctzll", "__builtin_clzl", "__builtin_clzll"] ∧ k = .u64)) :
      BuiltinsOk pol fn [.int k x] m os (.int .i32 (BitVec.ofNat 32 (if fn.startsWith "__builtin_ctz" then ((List.range k.bits).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0 else ((List.range k.bits).find? (fun i => ((x.toNat >>> (k.bits - 1 - i)) &&& 1) == 1)).getD 0))) m os
  | builtin_popcountl_ok (x : BitVec 64) (m : Mem) (os : OSState) :
      BuiltinsOk pol "__builtin_popcountl" [.int .u64 x] m os (.int .i32 (BitVec.ofNat 32 (((List.range 64).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length))) m os
  | builtin_bswap64_ok (x : BitVec 64) (m : Mem) (os : OSState) :
      BuiltinsOk pol "__builtin_bswap64" [.int .u64 x] m os (.int .u64 (BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc ||| (((x.toNat >>> (8 * i)) &&& 0xFF) <<< (8 * (7 - i)))) 0))) m os
  | builtin_arith_overflow_ok (fn : String) (k : IntKind) (a b : BitVec k.bits) (blk : BlockId) (off : Int64) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfn : fn ∈ ["__builtin_add_overflow", "__builtin_sub_overflow", "__builtin_mul_overflow"])
      (hwr : m.writeTyped [] blk off sub (.int k) (.int k (BitVec.ofInt k.bits (arithOvfRes fn k a b))) = some m') :
      BuiltinsOk pol fn [.int k a, .int k b, .ptr blk off sub] m os (.bool (!k.inRange (arithOvfRes fn k a b))) m' os
  | builtin_expect_ok (e c : BitVec 64) (m : Mem) (os : OSState) :
      BuiltinsOk pol "__builtin_expect" [.int .i64 e, .int .i64 c] m os (.int .i64 e) m os
  | builtin_prefetch_ok (args : List Val) (m : Mem) (os : OSState) :
      BuiltinsOk pol "__builtin_prefetch" args m os .void m os
  | builtin_constant_p_ok (v : Val) (res : BitVec 32) (m : Mem) (os : OSState) (hr : res = 0 ∨ res = 1) :
      BuiltinsOk pol "__builtin_constant_p" [v] m os (.int .i32 res) m os
  | builtin_memop_ok (fn target : String) (args : List Val) (ret : Val) (m m' : Mem) (os os' : OSState)
      (hfn : (fn = "__builtin_memcpy" ∧ target = "memcpy") ∨ (fn = "__builtin_memmove" ∧ target = "memmove") ∨ (fn = "__builtin_memset" ∧ target = "memset"))
      (h : MemStrOk pol target args m os ret m' os') :
      BuiltinsOk pol fn args m os ret m' os'

end Libc
