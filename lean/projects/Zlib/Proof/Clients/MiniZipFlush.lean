import Zlib.Proof.Clients.MiniZip
import Zlib.Proof.Deflate.FlushPendingLazy
import Zlib.Proof.Deflate.Main.RetPost

namespace Zlib.Proof.Clients.MiniZip
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

/-- Derive the private flush precondition from a complete MiniZip writer object and
an initialized deflate state. The pending output is a suffix of buffered_data. -/
theorem writerFlushPre {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0)
    {writer : BlockId} {dw : DeflateWitness} {used count : Nat}
    (object : TypedCell (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) m (.ptr writer 0)
      (.structTy "zip64_internal"))
    (hcap : used + count ≤ 65536)
    (globals : LibGlobalsOk prog gEnv m0 os0 m os)
    (state : DeflateStateInvLazy prog.tags gEnv m (.ptr writer 120) dw)
    (own : writer ∉ dw.ownedList)
    (total : ∃ t, readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "total_out" = some t)
    (next : readField? prog.tags m (.ptr writer 120) "z_stream_s" "next_out" =
      some (.ptr writer (Int64.ofNat (296 + used))))
    (avail : readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "avail_out" = some count)
    (sym : ∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    FlushPendingPreLazy prog gEnv m0 os0 m os [.ptr writer 120] := by
  obtain ⟨_, _, blk, hp, live, perm, fits, aligned⟩ := object
  cases hp
  have sz0 : sizeofTy (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) (.structTy "zip64_internal") = 66232 := by cbv
  have al0 : alignofTy (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) (.structTy "zip64_internal") = 8 := by cbv
  rw [sz0] at fits
  rw [al0] at aligned
  have cell : TypedCell prog.tags m (.ptr writer 120) (.structTy "z_stream_s") := by
    refine ⟨_, _, blk, rfl, live, perm, ?_, ?_⟩
    · have sz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init lib).sizeEq
      rw [sz]
      exact inBounds_add (k := 120) fits (by decide)
    · have al : alignofTy prog.tags (.structTy "z_stream_s") = 8 := (zStreamLayoutOK_of_init lib).alignEq
      rw [al]
      exact isAligned_add (k := 120) aligned (by decide) (by decide)
  have hb : Writable m (.ptr writer (Int64.ofNat (296 + used))) count := by
    refine ⟨writer, _, blk, rfl, live, perm, ?_⟩
    have h := inBounds_add (k := 296 + used) (len' := count) fits (by omega)
    have heq : Int64.ofInt ((0 : Int64).toInt + ((296 + used : Nat) : Int)) = Int64.ofNat (296 + used) := by
      have : (0 : Int64).toInt = 0 := rfl
      rw [this, Int.zero_add]; rfl
    rw [heq] at h
    exact h
  have hoff : (Int64.ofNat (296 + used)).toInt.toNat = 296 + used := by
    have h := int64_ofNat_toInt_dw (n := 296 + used) (by omega)
    rw [h, Int.toNat_natCast]
  refine ⟨globals, _, writer, 120, dw, _, count, rfl, rfl, cell, state, total, own, next, avail, ?_, sym⟩
  right
  refine ⟨hb, ?_, ?_⟩
  · intro b hb hown; cases hb; exact own hown
  · intro ob off heq
    injection heq with hb ho
    subst ob; subst off
    right; right
    change (120 : Nat) + zStreamSchema.size ≤ (Int64.ofNat (296 + used)).toInt.toNat
    rw [hoff]
    have : zStreamSchema.size = 112 := by decide
    omega
/-- Bytes in the writer outside its stream and output buffer survive the flush. -/
theorem writerFlushFrame {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {writer : BlockId} {used count : Nat} {rv : Val} {blk : Block}
    (hcap : used + count ≤ 65536)
    (live : m.blocks writer = some blk)
    (next : readField? prog.tags m (.ptr writer 120) "z_stream_s" "next_out" =
      some (.ptr writer (Int64.ofNat (296 + used))))
    (avail : readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "avail_out" = some count)
    (post : FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr writer 120] rv m' os') :
    ∃ blk', m'.blocks writer = some blk' ∧ ∀ i : Nat,
      (i < 120 ∨ (232 ≤ i ∧ i < 296) ∨ 65832 ≤ i) → blk'.bytes i = blk.bytes i := by
  rcases post.1 with ⟨_, _, _, strmPtr, sb, soff, dw, no, no', ao, ao', pd, pd', bv, bv',
    harg, hptr, _, _, _, _, _, rno, rao, _, _, _, _, _, _, _, _, tail⟩
  subst strmPtr
  have eqp : (.ptr sb soff : Val) = .ptr writer 120 := by
    exact (List.cons.inj harg).1.symm
  injection eqp with hb ho
  subst sb; subst soff
  have eno : no = .ptr writer (Int64.ofNat (296 + used)) := Option.some.inj (rno.symm.trans next)
  have eao : ao = count := Option.some.inj (rao.symm.trans avail)
  subst no; subst ao
  rcases tail with ⟨_, _, _, _, _, hstream, hunion, _, _, _⟩
  have hoff : (Int64.ofNat (296 + used)).toInt = (296 + used : Nat) :=
    int64_ofNat_toInt_dw (by omega)
  by_cases hz : min (pd + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) count = 0
  · obtain ⟨b', hb', hbytes⟩ := (hstream (Or.inl hz)).2 blk live
    refine ⟨b', hb', fun i hi => hbytes i ?_⟩
    have hs : (120 : Int64).toInt = 120 := by decide
    rw [hs]
    omega
  · have hl : 0 < min (pd + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) count := by omega
    obtain ⟨b', hb', hbytes⟩ := (hunion writer (Int64.ofNat (296 + used)) rfl hl rfl).2 blk live
    refine ⟨b', hb', fun i hi => hbytes i ?_ ?_⟩
    · have hs : (120 : Int64).toInt = 120 := by decide
      rw [hs]; omega
    · rw [hoff]; omega

/-- Execute zlib's real internal flush from the writer's embedded stream. -/
theorem writerFlushTerminates {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {writer : BlockId} {dw : DeflateWitness} {used count : Nat}
    (object : TypedCell (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) m (.ptr writer 0)
      (.structTy "zip64_internal"))
    (hcap : used + count ≤ 65536)
    (globals : LibGlobalsOk prog gEnv m0 os0 m os)
    (state : DeflateStateInvLazy prog.tags gEnv m (.ptr writer 120) dw)
    (own : writer ∉ dw.ownedList)
    (total : ∃ t, readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "total_out" = some t)
    (next : readField? prog.tags m (.ptr writer 120) "z_stream_s" "next_out" =
      some (.ptr writer (Int64.ofNat (296 + used))))
    (avail : readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "avail_out" = some count)
    (sym : ∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr writer 120] rv m' os')
      (callEntryState deflateTU_fn_flush_pending m os [.ptr writer 120]) := by
  let c := flushPendingSpecLz lib userExt
  have pre : c.spec.pre m os [.ptr writer 120] := by
    rw [c.pre_eq]
    exact writerFlushPre lib object hcap globals state own total next avail sym
  have hco : Sem.coerceCallArgs m c.spec.paramTys c.spec.variadic
      (([Val.ptr writer 120] : List Val).map (fun v => (v, CTy.void))) = some [Val.ptr writer 120] := by
    rw [c.paramTys_eq, c.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [deflateTU_fn_flush_pending] at hp
    subst pv
    exact Or.inr ⟨_, _, rfl⟩
  have hr : (c.spec.retTy = .void ∧ ∀ m0 os0 args rv m1 os1,
      c.spec.post m0 os0 args rv m1 os1 → rv = .void) ∨
      (c.spec.retTy.isVoid = false ∧ ∀ m0 os0 args rv m1 os1,
      c.spec.post m0 os0 args rv m1 os1 → ValScalarTyped c.spec.retTy rv) := by
    left
    refine ⟨by rw [c.retTy_eq]; rfl, ?_⟩
    intro _ _ _ _ _ _ hp
    rw [c.post_eq] at hp
    exact hp.1.1
  have ht := c.spec.callEntryState deflateTU_fn_flush_pending c.sym_eq c.retTy_eq
    c.paramTys_eq c.variadic_eq hr hco pre
  simpa only [c.post_eq] using ht

theorem restSlack_biValid_nat {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strm : Val} {dw : DeflateWitness}
    (lib : InitLibzAllProps prog gEnv m0 os0)
    (inv : DeflateStateInv prog.tags gEnv m strm dw)
    (slack : DeflateRestSlack prog.tags m dw) :
    ∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8 := by
  intro bv hbv
  obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := inv.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := inv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
  obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
    inv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := (dm_slack_st6 inv slack sn se _ _ _ bvI r7 r8 q5 q1 r4 r13).2.2.2
  have hrf := dm_rf_i32 (internalStateLayoutOK_of_init lib) rfl (by deflate_schema_field_tac) rfl r13
  have hnat : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
    unfold readNatField?; rw [hrf]
    obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
    simp [IntKind.signed, dm_toInt_small' k (by omega)]
  rw [hnat] at hbv
  injection hbv with hbv
  omega

/-- Recover the real flush precondition from a successful init post when MiniZip
set its output fields before initialization, as in zipOpenNewFileInZip4_64. -/
theorem writerInitPostFlushPre {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0)
    {writer vb : BlockId} {versionOff : Int64}
    {level window memLevel strategy r : BitVec 32}
    {used count : Nat}
    (object : TypedCell (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) m (.ptr writer 0)
      (.structTy "zip64_internal"))
    (hcap : used + count ≤ 65536)
    (next : readField? prog.tags m (.ptr writer 120) "z_stream_s" "next_out" =
      some (.ptr writer (Int64.ofNat (296 + used))))
    (avail : readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "avail_out" = some count)
    (post : FrozenDeflateInit2Post prog gEnv m0 os0 m os
      [.ptr writer 120, .int .i32 level, .int .i32 8, .int .i32 window,
       .int .i32 memLevel, .int .i32 strategy, .ptr vb versionOff, .int .i32 112]
      (.int .i32 r) m' os')
    (success : r.toInt = 0)
 :
    FlushPendingPreLazy prog gEnv m0 os0 m' os' [.ptr writer 120] := by
  have more := post.2 (.ptr writer 120) r rfl rfl
  rcases post.1.1 with ⟨_, hglobals, strm, lev, meth, w, mem, st, sz, vp, rv, hargs, hret, _, hresult⟩
  have hp : strm = .ptr writer 120 := by
    have h := congrArg List.head? hargs
    simpa using h.symm
  subst strm
  have hr : rv = r := by cases hret; rfl
  subst rv
  rcases hresult with ⟨_, sb, soff, dw, heq, hnot, hfresh, hlibfresh, hinv, hacc, hhead, hwrap, hfields, hmsg, hframe, hfp, hleak⟩ | hfail
  · cases heq
    have object' := hframe.1.typedCell object
    have next' := (hfields "next_out" (by simp)).trans next
    have avail' : readNatField? prog.tags m' (.ptr writer 120) "z_stream_s" "avail_out" = some count := by
      unfold readNatField? at avail ⊢
      rw [hfields "avail_out" (by simp)]
      exact avail
    rcases more with ⟨_, sb', soff', dw', heq', _, _, hinv', _, slack⟩ | bad
    · cases heq'
      have e := deflateStateInv_unique_de hinv hinv'
      subst dw'
      have hsym : ∀ bv, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
          8 ≤ bv → readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
        intro bv hbv h8
        have hlt := restSlack_biValid_nat lib hinv slack bv hbv
        omega
      exact writerFlushPre lib object' hcap hglobals hinv.toLazy hnot hacc.2.1 next' avail' hsym
    · exact False.elim (bad.1 success)
  · exact False.elim (hfail.1 success)
/-- On the successful initialization branch, the subsequent direct internal flush
terminates with its actual postcondition. This is a postcondition bridge between
entry states, not a proof of the enclosing MiniZip call path. -/
theorem writerFlushAfterInitSuccess {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {writer vb : BlockId} {versionOff : Int64}
    {level window memLevel strategy r : BitVec 32} {used count : Nat}
    (object : TypedCell (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) m (.ptr writer 0)
      (.structTy "zip64_internal"))
    (hcap : used + count ≤ 65536)
    (next : readField? prog.tags m (.ptr writer 120) "z_stream_s" "next_out" =
      some (.ptr writer (Int64.ofNat (296 + used))))
    (avail : readNatField? prog.tags m (.ptr writer 120) "z_stream_s" "avail_out" = some count)
    (post : FrozenDeflateInit2Post prog gEnv m0 os0 m os
      [.ptr writer 120, .int .i32 level, .int .i32 8, .int .i32 window,
       .int .i32 memLevel, .int .i32 strategy, .ptr vb versionOff, .int .i32 112]
      (.int .i32 r) m' os')
    (success : r.toInt = 0) :
    WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv mF osF => FlushPendingPostLazyC prog gEnv m0 os0 m' os' [.ptr writer 120] rv mF osF)
      (callEntryState deflateTU_fn_flush_pending m' os' [.ptr writer 120]) := by
  let c := flushPendingSpecLz lib userExt
  have pre : c.spec.pre m' os' [.ptr writer 120] := by
    rw [c.pre_eq]
    exact writerInitPostFlushPre lib object hcap next avail post success
  have hco : Sem.coerceCallArgs m' c.spec.paramTys c.spec.variadic
      (([Val.ptr writer 120] : List Val).map (fun v => (v, CTy.void))) = some [Val.ptr writer 120] := by
    rw [c.paramTys_eq, c.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [deflateTU_fn_flush_pending] at hp
    subst pv
    exact Or.inr ⟨_, _, rfl⟩
  have hr : (c.spec.retTy = .void ∧ ∀ m0 os0 args rv m1 os1,
      c.spec.post m0 os0 args rv m1 os1 → rv = .void) ∨
      (c.spec.retTy.isVoid = false ∧ ∀ m0 os0 args rv m1 os1,
      c.spec.post m0 os0 args rv m1 os1 → ValScalarTyped c.spec.retTy rv) := by
    left
    refine ⟨by rw [c.retTy_eq]; rfl, ?_⟩
    intro _ _ _ _ _ _ hp
    rw [c.post_eq] at hp
    exact hp.1.1
  have ht := c.spec.callEntryState deflateTU_fn_flush_pending c.sym_eq c.retTy_eq
    c.paramTys_eq c.variadic_eq hr hco pre
  simpa only [c.post_eq] using ht

end Zlib.Proof.Clients.MiniZip
