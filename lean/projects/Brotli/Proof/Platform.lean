import Brotli.Safety
import VCGen.Call
import VCGen.AutoCore
import VCGen.LibcSpecs

namespace Brotli.Proof
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Brotli.Spec Brotli.Platform

def allocatorSpecs (prog : Prog) (hm : prog.fns "malloc" = none) (hf : prog.fns "free" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "malloc" => some (mallocSpec hm fun _ _ _ _ => Iff.rfl)
  | "free" => some (freeSpec hf fun _ _ _ _ => Iff.rfl)
  | _ => none

theorem alloc_body (prog : Prog) (hm hf) (userData : Val) (n : BitVec 64)
    (hp : prog.fnProtos "malloc" = some (.ptr .void, [.typedef "size_t" (.int .u64)], false))
    (noEnum : enumConst? prog.tags "malloc" = none)
    (symbol : (prog.fnStatics "BrotliDefaultAllocFunc" ++ prog.globalEnv).lookup "malloc" = none) :
    vcFn prog strict (allocatorSpecs prog hm hf) platformTU_fn_BrotliDefaultAllocFunc
      (annotateCStmt {} platformTU_fn_BrotliDefaultAllocFunc.body)
      (fun _ _ args => args = [userData, .int .u64 n])
      (fun m _ _ rv m' _ => Allocation m m' (UInt64.ofBitVec n) rv) := by
  intro m os args ht _ ha
  subst args
  have op := ht _ (List.Mem.head (as := [_]))
  change userData = .null ∨ ∃ b off, userData = .ptr b off at op
  have definedOpaque : userData ≠ .undef := by
    rcases op with h | ⟨b, off, h⟩ <;> subst userData <;> intro h <;> cases h
  dsimp only [platformTU_fn_BrotliDefaultAllocFunc, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero,
    List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨definedOpaque, ?_⟩
  simp only [vcCast, show vcPureCast? .void userData = some .void from rfl, symbol, noEnum, hp,
    Option.map_some, allocatorSpecs, mallocSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  refine ⟨(by intro h; cases h), ?_⟩
  have castArgs : coerceCallArgs m [.int .u64] false [(.int .u64 n, .int .u64)] =
      some [.int .u64 n] := by
    simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed,
      IntKind.bits]
  rw [castArgs]
  refine ⟨⟨n, rfl⟩, ?_⟩
  intro rv m' os' post
  rcases post.2.2 with ⟨rfl, unchanged⟩ | ⟨n', b, blk, argsEq, rfl, _, _, _, fresh, live,
    size, align, perm, heap, _, other⟩
  · exact Or.inl ⟨rfl, unchanged⟩
  · have eq : n = n' := by
      have valEq := (List.cons.inj argsEq).1
      cases valEq
      rfl
    subst n'
    exact Or.inr ⟨b, blk, rfl, fresh, live, heap, perm, size, align, other⟩

theorem free_body (prog : Prog) (hm hf) (userData addr : Val)
    (hp : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (noEnum : enumConst? prog.tags "free" = none)
    (symbol : (prog.fnStatics "BrotliDefaultFreeFunc" ++ prog.globalEnv).lookup "free" = none) :
    vcFn prog strict (allocatorSpecs prog hm hf) platformTU_fn_BrotliDefaultFreeFunc
      (annotateCStmt {} platformTU_fn_BrotliDefaultFreeFunc.body)
      (fun m _ args => args = [userData, addr] ∧ Freeable m addr)
      (fun m _ _ rv m' _ => rv = .void ∧ Released m m' addr) := by
  intro m os args ht _ ha
  obtain ⟨rfl, ready⟩ := ha
  have op := ht _ (List.Mem.head (as := [_]))
  change userData = .null ∨ ∃ b off, userData = .ptr b off at op
  have definedOpaque : userData ≠ .undef := by
    rcases op with h | ⟨b, off, h⟩ <;> subst userData <;> intro h <;> cases h
  dsimp only [platformTU_fn_BrotliDefaultFreeFunc, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero,
    List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨definedOpaque, ?_⟩
  simp only [vcCast, show vcPureCast? .void userData = some .void from rfl, symbol, noEnum, hp,
    Option.map_some, allocatorSpecs, freeSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  have addrTyped := ht _ (List.Mem.tail _ (List.Mem.head (as := [])))
  change addr = .null ∨ ∃ b off, addr = .ptr b off at addrTyped
  have castArgs : coerceCallArgs m [.ptr .void] false [(addr, .ptr .void)] = some [addr] := by
    rcases addrTyped with rfl | ⟨b, off, rfl⟩ <;> rfl
  have definedAddr : addr ≠ .undef := by
    rcases addrTyped with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  refine ⟨definedAddr, ?_⟩
  rw [castArgs]
  constructor
  · rcases ready with rfl | ⟨b, blk, rfl, live, kind⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl, blk, live, kind⟩
  · intro rv m' os' post
    exact ⟨fun h => post.2.2.2.1 (by rw [h]), fun b h => post.2.2.2.2 b (by rw [h])⟩

end Brotli.Proof
