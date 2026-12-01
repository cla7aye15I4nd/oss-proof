import Zlib.Proof.Deflate.Init.Top

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Run the closed initializer. On success, its returned state supplies the
closed end-call precondition, and that end call frees the initialized owned
heap. On initialization failure no end call is made. Both paths preserve a
caller slice disjoint from the stream object. -/
theorem deflateInit2_then_end {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {b : BlockId} {off neighbor : Int64} {len : Nat}
    {level window memLevel strategy : BitVec 32} {version : Val}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (pre : DeflateInit2Pre prog gEnv m0 os0 m os
      [.ptr b off, .int .i32 level, .int .i32 8, .int .i32 window,
       .int .i32 memLevel, .int .i32 strategy, version, .int .i32 112])
    (nonnegative : 0 ≤ neighbor.toInt)
    (apart : neighbor.toInt + len ≤ off.toInt ∨ off.toInt + 112 ≤ neighbor.toInt) :
    WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv m1 os1 => ∃ r : BitVec 32, rv = .int .i32 r ∧
        (r.toInt ≠ 0 →
          m1.readBytes b neighbor len = m.readBytes b neighbor len ∧
          NoHeapLeak m m1 (fun _ => False)) ∧
        (r.toInt = 0 → ∃ dw : DeflateWitness,
          WPTerm prog zlibPointerConfig (zlibExt userExt)
            (fun endRv m2 _ => (∃ er : BitVec 32, endRv = .int .i32 er ∧
                (er.toInt = 0 ∨ er.toInt = -3)) ∧
              m2.readBytes b neighbor len = m.readBytes b neighbor len ∧
              (∀ x ∈ dw.ownedList, m2.blocks x = none) ∧
              readField? prog.tags m2 (.ptr b off) "z_stream_s" "state" = some .null ∧
              NoHeapLeak m m2 (fun _ => False))
            (callEntryState deflateTU_fn_deflateEnd m1 os1 [.ptr b off])))
      (callEntryState deflateTU_fn_deflateInit2_ m os
        [.ptr b off, .int .i32 level, .int .i32 8, .int .i32 window,
         .int .i32 memLevel, .int .i32 strategy, version, .int .i32 112]) := by
  have cell : TypedCell prog.tags m (.ptr b off) (.structTy "z_stream_s") := by
    rcases pre with ⟨_, sp, lev, meth, w, ml, strat, sz, ver, args, _, nullOr⟩
    have eq : sp = .ptr b off := by
      have h := congrArg List.head? args
      simpa using h.symm
    subst sp
    rcases nullOr with hn | ⟨_, _, _, hcell, _⟩
    · cases hn
    · exact hcell
  have live : ∃ blk, m.blocks b = some blk := by
    obtain ⟨_, _, blk, eq, hb, _⟩ := cell
    cases eq
    exact ⟨blk, hb⟩
  obtain ⟨blk, live⟩ := live
  have versionTyped : version = .null ∨ ∃ vb vo, version = .ptr vb vo := by
    rcases pre with ⟨_, sp, lev, meth, w, ml, strat, sz, ver, hargs, hver, _⟩
    have eq : version = ver := by
      have h := congrArg (fun l : List Val => l[6]?) hargs
      simpa using h
    subst ver
    rcases hver with hnull | ⟨vb, vo, _, hv, _⟩
    · exact Or.inl hnull
    · exact Or.inr ⟨vb, vo, hv⟩
  let args : List Val := [.ptr b off, .int .i32 level, .int .i32 8, .int .i32 window,
    .int .i32 memLevel, .int .i32 strategy, version, .int .i32 112]
  let init := deflateInit2ClosedSpec lib userExt
  have initPre : init.spec.pre m os args := by rw [init.pre_eq]; exact pre
  have initRet : init.spec.retTy.isVoid = false ∧
      ∀ m0 os0 args rv m1 os1, init.spec.post m0 os0 args rv m1 os1 → ValScalarTyped init.spec.retTy rv := by
    constructor
    · rw [init.retTy_eq]; rfl
    · intro ma oa as_ rv mb ob hp
      rw [init.post_eq] at hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, rfl, _⟩ := hp.1.1
      rw [init.retTy_eq]
      exact ⟨_, rfl⟩
  have initCo : Sem.coerceCallArgs m init.spec.paramTys init.spec.variadic
      (args.map (·, .void)) = some args := by
    rw [init.paramTys_eq, init.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [args, deflateTU_fn_deflateInit2_] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact versionTyped
  have term := init.spec.callEntryState deflateTU_fn_deflateInit2_ init.sym_eq init.retTy_eq
    init.paramTys_eq init.variadic_eq (Or.inr initRet) initCo initPre
  apply WPTerm.mono _ term
  intro rv m1 os1 post
  rw [init.post_eq] at post
  rcases post.1.1 with ⟨osEq, globals, sp, lev, meth, w, ml, strat, sz, ver, r, hargs, hrv, _, result⟩
  have ptr : sp = .ptr b off := by
    have h := congrArg List.head? hargs
    simpa [args] using h.symm
  subst sp
  refine ⟨r, hrv, ?_, ?_⟩
  · intro fail
    rcases result with good | ⟨_, frame, _, noLeak⟩
    · exact False.elim (fail good.1)
    · exact ⟨(frame b off rfl).readBytes_outside live nonnegative apart, noLeak⟩
  · intro success
    rcases result with ⟨_, sb, soff, dw, eq, notSelf, _, freshLib, state, _, _, _, _, _, frame, _, noLeak⟩ | bad
    · cases eq
      have hcell : TypedCell prog.tags m1 (.ptr b off) (.structTy "z_stream_s") := frame.1.typedCell cell
      have oldBytes : m1.readBytes b neighbor len = m.readBytes b neighbor len :=
        frame.readBytes_outside live nonnegative apart
      have live1 : ∃ blk1, m1.blocks b = some blk1 := by
        obtain ⟨_, _, blk1, eq, hblk, _⟩ := hcell
        cases eq
        exact ⟨blk1, hblk⟩
      let finish := deflateEndSpec lib userExt
      have finishPre : finish.spec.pre m1 os1 [.ptr b off] := by
        rw [finish.pre_eq]
        exact ⟨globals, _, b, off, dw, rfl, rfl, hcell, state, notSelf, freshLib⟩
      have finishRet : finish.spec.retTy.isVoid = false ∧
          ∀ ma oa as_ ret mb ob, finish.spec.post ma oa as_ ret mb ob → ValScalarTyped finish.spec.retTy ret := by
        constructor
        · rw [finish.retTy_eq]; rfl
        · intro ma oa as_ ret mb ob hp
          rw [finish.post_eq] at hp
          obtain ⟨⟨_, _, _, _, _, _, er, _, _, _, rfl, _⟩, _⟩ := hp
          rw [finish.retTy_eq]
          exact ⟨_, rfl⟩
      have finishCo : Sem.coerceCallArgs m1 finish.spec.paramTys finish.spec.variadic
          ([.ptr b off].map (·, .void)) = some [.ptr b off] := by
        rw [finish.paramTys_eq, finish.variadic_eq]
        apply coerceCallArgs_of_valScalarTyped (by rfl)
        intro pv hp
        simp [deflateTU_fn_deflateEnd] at hp
        subst pv
        exact Or.inr ⟨_, _, rfl⟩
      refine ⟨dw, ?_⟩
      have endTerm := finish.spec.callEntryState deflateTU_fn_deflateEnd finish.sym_eq finish.retTy_eq
        finish.paramTys_eq finish.variadic_eq (Or.inr finishRet) finishCo finishPre
      apply WPTerm.mono _ endTerm
      intro endRv m2 os2 endPost
      rw [finish.post_eq] at endPost
      rcases endPost.1 with ⟨_, _, sp, sb, soff, dw2, er, eargs, eptr, endState, erv, erange,
        freed, stateNull, endFrame, endBlocks, _, endNoLeak⟩
      have ep : sp = .ptr b off := by
        have h := congrArg List.head? eargs
        simpa using h.symm
      subst sp
      cases ep
      have eqw := deflateStateInv_unique_de state endState
      subst dw2
      obtain ⟨blk1, live1⟩ := live1
      have finalBytes := endFrame.readBytes_outside live1 nonnegative apart
      refine ⟨⟨er, erv, erange⟩, finalBytes.trans oldBytes, freed, stateNull, ?_⟩
      intro x xb hxb heap
      by_cases target : x = b
      · subst x
        exact Or.inl (by simp [live])
      · have notFreed : x ∉ dw.ownedList := by
          intro hx
          rw [freed x hx] at hxb
          cases hxb
        have hmid := endNoLeak x xb hxb heap
        rcases hmid with hmid | bad
        · have eq := endBlocks.1 x hmid (by simp [target, notFreed])
          rw [eq] at hxb
          rcases noLeak x xb hxb heap with hold | hnew
          · exact Or.inl hold
          · exact False.elim (notFreed hnew)
        · exact False.elim bad
    · exact False.elim (bad.1 success)
end Zlib.Proof
