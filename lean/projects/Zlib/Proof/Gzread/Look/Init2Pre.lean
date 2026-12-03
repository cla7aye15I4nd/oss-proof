import Zlib.Proof.Gzread.Look.StoresM
import Zlib.Proof.Gzread.Look.OomPre

/-! # `gz_look`, `size = 0`: the internal `inflateInit2` precondition at the post-store state
(`Zlib.Proof.GzreadLookInit2Pre`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_verStr_alloc {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨gzLookVerStr.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
  have hstr : m'.strlenAt bid 0 = some gzLookVerStr.utf8ByteSize := by
    let p := m.alloc (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some gzLookVerStr.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, Or.inr ⟨bid, 0, _, rfl, hstr⟩⟩

theorem gzL_libGlobalsOk_keep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {gz : BlockId}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hkeep : ∀ b, b ≠ gz → (m.blocks b).isSome = true → m'.blocks b = m.blocks b)
    (hgz : (m0.blocks gz).isNone = true) (hgze : gz ≠ os.errnoBlk) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0b hne0
    have heq := hbase.roGlobals b hm0b hne0
    rcases Option.isSome_iff_exists.mp hm0b with ⟨blk0, hblk0⟩
    have hmb : m.blocks b = some blk0 := heq.trans hblk0
    have hbg : b ≠ gz := fun he => by subst he; rw [hblk0] at hgz; cases hgz
    exact (hkeep b hbg (by rw [hmb]; rfl)).trans heq
  · exact ⟨eblk, (hkeep _ (Ne.symm hgze) (by rw [heblk]; rfl)).trans heblk, hszE, halE, hpermE, hkindE⟩

theorem gzL_structAt_readField? {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzL_structAt_typedCell_zStream {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {vals : FieldVals} (hs : StructAt tags m b off zStreamSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "z_stream_s") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · have hsz : sizeofTy tags (.structTy "z_stream_s") = zStreamSchema.size := hs.layoutOK.sizeEq
    rw [hsz]; exact hin
  · have hal_eq : alignofTy tags (.structTy "z_stream_s") = zStreamSchema.align := hs.layoutOK.alignEq
    rw [hal_eq]; exact hal

/-- Every block of the entry memory other than `gz` is unchanged at the post-store state. -/
theorem gzLook_afterStores_keep {tags : TypeEnv} {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals}
    {w : BitVec 32} {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState} {m5 : Mem}
    (hA : GzLookAfterAlloc tags m os gz vals w rv1 rv2 m4 os4)
    (hS : GzLookAfterStores tags m4 gz ((vals.set "in" rv1).set "out" rv2) w m5) :
    ∀ b, b ≠ gz → (m.blocks b).isSome = true → m5.blocks b = m.blocks b := by
  obtain ⟨m', _, h1, h2, _⟩ := hS
  intro b hb hs
  rw [h2.2.1 b hb, h1.2.1 b hb]; exact hA.2.2.2.1 b hb hs

/-- The internal `inflateInit2_` precondition (`InflateInit2Pre`) at the post-store state with the
version literal allocated. -/
theorem gzLook_init2Pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {vals : FieldVals} {w : BitVec 32} {rv1 rv2 : Val}
    {m4 : Mem} {os4 : OSState} {m5 : Mem}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hA : GzLookAfterAlloc prog.tags m os gw.gzBid vals w rv1 rv2 m4 os4)
    (hS : GzLookAfterStores prog.tags m4 gw.gzBid ((vals.set "in" rv1).set "out" rv2) w m5)
    (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64) :
    InflateInit2Pre prog gEnv m0 os0 (allocAt m5 vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os4
      [.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
        .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
          (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))] := by
  obtain ⟨hro, hcs⟩ := gzL_verStr_alloc (base := base) hle hsz
  have hkeep5 := gzLook_afterStores_keep hA hS
  obtain ⟨_, _, _, _, hz5⟩ := hS
  have hos4 : os4 = os := hA.1
  subst hos4
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have hgz0 := hstep.2.2.2.1 gw'.gzBid (by simp [GzWitness.ownedList])
  rw [← hargs] at hgz0
  have hgze : gw.gzBid ≠ os4.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact hgz0.2
  have hkeepV : ∀ b, b ≠ gw.gzBid → (m.blocks b).isSome = true →
      (allocAt m5 vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).blocks b = m.blocks b := by
    intro b hb hs
    have e5 := hkeep5 b hb hs
    rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
    exact (hro.2.1 b (lt_nextBlock_of_some (e5.trans hblk))).trans e5
  have hoff : (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  have hzV := hz5.of_roExt hro
  rw [hoff]
  refine ⟨gzL_libGlobalsOk_keep hstep.1 hkeepV hgz0.1 hgze, _, _, _, _, rfl, hcs,
    Or.inr ⟨gw.gzBid, 136, rfl, gzL_structAt_typedCell_zStream hzV, hgz0.1, hgz0.2,
      ⟨.null, gzL_structAt_readField? hzV rfl (by gz_schema_field_tac) (by simp [FieldVals.set]), Or.inl rfl⟩,
      ⟨.null, gzL_structAt_readField? hzV rfl (by gz_schema_field_tac) (by simp [FieldVals.set]), Or.inl rfl⟩⟩⟩

end Zlib.Proof
