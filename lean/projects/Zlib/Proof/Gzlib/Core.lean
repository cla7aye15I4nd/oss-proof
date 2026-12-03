import Zlib.Code.«gzlib.c»
import Zlib.Proof.Core.SymHeapBridge
import Zlib.Proof.Math.Gz

/-! # Core Internal Safety & Termination Proofs for `gzlib.c` (`Zlib.Proof.GzlibCore`)
Proves `FrozenCallSpec`s for `gz_intmax`, `gz_error`, and `gz_reset`, plus shared `gz_state` / `gzFile_s`
`StructSchemaComplete` certificates, `gzlibLibcSpecEnv`, `OSLocalEffect` / `StackSlotExt` combinators, and VCGen helpers. -/

namespace Zlib.Proof.GzlibCore

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof

set_option maxRecDepth 200000

abbrev BV32 := BitVec IntKind.i32.bits
abbrev BVU32 := BitVec IntKind.u32.bits
abbrev BV64 := BitVec IntKind.i64.bits
abbrev BVU64 := BitVec IntKind.u64.bits

/-! ## 1. `gzStateSchema` / `gzFileSchema` Completeness & `StructAt` Bridges -/

theorem gzStateSchemaComplete : StructSchemaComplete (progOfTUs Zlib.allFiles).tags gzStateSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ gzStateSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    rw [gzStateLayoutOK.fieldLayoutSome fd hmem] at hfl; injection hfl with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [gzStateSchema] at hfl hmem_nm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm; rw [fieldLayout_gz_state_eq] at hfl
    rcases hmem_nm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, ↓reduceIte] at hfl; cases hfl

theorem gzStateSchemaComplete_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags gzStateSchema := h.base.prog_tags_eq ▸ gzStateSchemaComplete

theorem gzFileSchemaComplete : StructSchemaComplete (progOfTUs Zlib.allFiles).tags gzFileSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ gzFileSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    rw [gzFileLayoutOK.fieldLayoutSome fd hmem] at hfl; injection hfl with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [gzFileSchema] at hfl hmem_nm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm; rw [fieldLayout_gzFile_s_eq] at hfl
    rcases hmem_nm with ⟨h1, h2, h3⟩; simp only [h1, h2, h3, ↓reduceIte] at hfl; cases hfl

macro "gz_schema_field_tac" : tactic => `(tactic| (try dsimp only [gzStateSchema, gzFileSchema, zStreamSchema]; vc_schema_field_tac))

theorem isAligned_8_of_readField?_gz_path {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState} {gzBid : BlockId} {blk : Block} {v : Val}
    (h : InitLibzAllProps prog gEnv m0 os0) (hb : m.blocks gzBid = some blk)
    (hr : readField? prog.tags m (.ptr gzBid 0) "gz_state" "path" = some v) : Mem.isAligned blk 0 8 = true := by
  unfold readField? at hr; rw [h.base.prog_tags_eq, fieldLayout_gz_state_path, ← h.base.prog_tags_eq] at hr
  simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hr; change Sem.readVal prog.tags m gzBid 32 (.ptr (.int .i8)) = some v at hr
  unfold Sem.readVal at hr; simp only [CTy.unqual, hb, bind, Option.bind] at hr
  cases hal : Mem.isAligned blk 32 8 with
  | false => simp [hal, guard] at hr
  | true =>
    unfold Mem.isAligned at hal ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    have h0 : (0 : Int64).toInt.toNat = 0 := rfl; have h32n : (32 : Int64).toInt.toNat = 32 := rfl; rw [h32n] at hal; rw [h0]; exact ⟨⟨by decide, by decide⟩, by omega⟩

theorem gzState_to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState} {gzBid : BlockId} {v : Val}
    (h : InitLibzAllProps prog gEnv m0 os0) (hh : HeapRwBlock m gzBid 248 8) (hpath : readField? prog.tags m (.ptr gzBid 0) "gz_state" "path" = some v) :
    StructAt prog.tags m gzBid 0 gzStateSchema true FieldVals.empty :=
  HeapRwBlock.to_structAt_of_aligned (gzStateLayoutOK_of_init h) hh (fun _ hb => isAligned_8_of_readField?_gz_path h hb hpath)

theorem readVal_i64_of_readIntField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .i64)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    -2 ^ 63 ≤ z ∧ z < 2 ^ 63 ∧ Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some (.int .i64 (BitVec.ofInt IntKind.i64.bits z)) := by
  unfold readIntField? at hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hri
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    have hint : ∃ bv : BitVec IntKind.i64.bits, val = .int .i64 bv := by
      unfold Sem.readVal at hrd; rw [hfty] at hrd; dsimp only [CTy.intKind?, CTy.unqual, bind, Option.bind] at hrd
      cases hb : m.blocks b with | none => rw [hb] at hrd; cases hrd | some blk =>
        rw [hb] at hrd; dsimp only [bind, Option.bind] at hrd
        cases hal : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) IntKind.i64.align with
        | false => rw [hal] at hrd; simp [guard] at hrd
        | true =>
          rw [hal] at hrd; simp only [guard_true] at hrd
          cases hrb : m.readBytes b (Int64.ofInt (off.toInt + fd.off)) IntKind.i64.bytes with
          | none => rw [hrb] at hrd; cases hrd
          | some bs =>
            rw [hrb] at hrd; dsimp only [bind, Option.bind] at hrd
            cases hdec : Mem.decodeInt .i64 bs with | none => rw [hdec] at hrd; cases hrd | some bv => rw [hdec] at hrd; simp only [pure, Pure.pure, Option.some.injEq] at hrd; exact ⟨bv, hrd.symm⟩
    obtain ⟨bv, rfl⟩ := hint; simp only [hrf, bind, Option.bind, Option.some.injEq] at hri; subst hri
    exact ⟨by simpa [IntKind.bits] using BitVec.le_toInt (x := bv), by simpa [IntKind.bits] using BitVec.toInt_lt (x := bv), by simpa using hrd⟩

theorem _root_.VCGen.StructAt.readIntField?_i64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec 64} {z : Int} (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl) (hf : schema.field? fld = some fd := by gz_schema_field_tac)
    (hv : vals fld = some (.int .i64 bv) := by vc_field_vals_tac) (hz : bv.toInt = z := by zlib_bv_val_tac) :
    readIntField? tags m (.ptr b off) stTag fld = some z := by subst hz; unfold readIntField?; rw [hs.readField?_eq hty hf hv]; rfl

theorem _root_.VCGen.StructAt.sub_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {v1 v2 : FieldVals}
    (hs : StructAt tags m b off schema reqRW v1) (hsub : ∀ k v, v2 k = some v → v1 k = some v) : StructAt tags m b off schema reqRW v2 :=
  ⟨hs.layoutOK, hs.cell, fun f v hmem hv => hs.fields f v hmem (hsub f.name v hv)⟩

/-! ## 2. `gzlibLibcSpecEnv`, `OSLocalEffect`, & `StackSlotExt` Combinators -/

/-- Unconditionally terminating `SpecEnv` for all libc/POSIX callees used by `gzlib.c`. -/
def gzlibLibcSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "malloc"   => some (mallocSpec h.prog_fns_malloc fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "free"     => some (freeSpec h.prog_fns_free fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "strlen"   => some (strlenSpec h.prog_fns_strlen fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "snprintf" => some (snprintfSpec h.prog_fns_snprintf fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "open"     => some (openSpec h.prog_fns_open fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "fcntl"    => some (fcntlSpec h.prog_fns_fcntl fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "LSEEK"    => some (zlibLseekSpec h.base userExt)
  | _          => none

theorem _root_.Zlib.Proof.LibGlobalsOk.validErrno {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) : ValidErrno m os := by
  obtain ⟨eblk, he, hsz, _, hp, hk⟩ := hlib.2.2.errnoValid
  exact ⟨eblk, he, hp, by rw [hk]; decide, by omega⟩

theorem allocAt_strLit_roExt {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (base : UInt64) (str : String) (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) :
    ROExt m (allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) := by
  refine ⟨Nat.le_trans hle (Nat.le_succ bid), ?_, ?_⟩
  · intro b hlt
    exact allocAt_blocks_ne m bid hle _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle))
  · intro b blk hge hs
    by_cases hbb : b = bid
    · subst hbb; rw [allocAt_blocks_eq] at hs; cases hs; exact ⟨rfl, rfl⟩
    · rw [allocAt_blocks_ne m bid hle _ _ _ _ _ _ _ _ _ hbb, m.fresh b hge] at hs; cases hs

private theorem strlenAt_allocAt_strLit {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (base : UInt64) (str : String) (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    m'.strlenAt bid 0 = some str.utf8ByteSize := by
  intro m'
  let blk0 : Block := ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((str.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk0 := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  unfold Mem.strlenAt; rw [hblk]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hg : (0 ≤ (0 : Int64).toInt && (0 : Int64).toInt.toNat ≤ blk0.size) = true := by simp [h0]
  dsimp only [bind, Option.bind, pure, Pure.pure, guard]
  have hrec : ∀ rem pos, pos + rem = blk0.size → pos ≤ str.utf8ByteSize →
      Mem.strlenAt.go blk0 0 pos = some str.utf8ByteSize := by
    intro rem
    induction rem with
    | zero => intro pos hsum hpos; have : blk0.size = str.utf8ByteSize + 1 := rfl; omega
    | succ r ih =>
      intro pos hsum hpos; unfold Mem.strlenAt.go
      have hlt : pos < blk0.size := by have : blk0.size = str.utf8ByteSize + 1 := rfl; omega
      simp only [hlt, ↓reduceDIte]
      by_cases heq : pos = str.utf8ByteSize
      · subst heq; simp [blk0]
      · have hne0 := hnz pos (by omega)
        change (match MemByte.byte ((str.toUTF8[pos]?).getD 0) with
          | .byte 0 => some (pos - 0)
          | .byte _ => Mem.strlenAt.go blk0 0 (pos + 1)
          | _ => none) = some str.utf8ByteSize
        cases hu : (str.toUTF8[pos]?).getD 0 with
        | ofBitVec bv =>
          have hnz_b : UInt8.ofBitVec bv ≠ 0 := by rwa [← hu]
          split
          · rename_i heq0; exact False.elim (hnz_b (by cases heq0; rfl))
          · exact ih (pos + 1) (by omega) (by omega)
          · rename_i _ hne2; exact False.elim (hne2 (UInt8.ofBitVec bv) rfl)
  simpa [h0, hg] using hrec blk0.size 0 (by omega) (Nat.zero_le _)

private theorem allConcreteBytes_map_byte (bs : List UInt8) :
    Libc.allConcreteBytes (bs.map MemByte.byte) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Libc.allConcreteBytes, ih, bind, Option.bind, pure, Pure.pure]

theorem allocAt_strLit_printfFmtOk {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (base : UInt64) (str : String) (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (hnp : Libc.hasPctN ((List.range str.utf8ByteSize).map fun i => (str.toUTF8[i]?).getD 0) = false) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    Libc.printfFmtOk m' bid 0 := by
  intro m'
  let bs : List UInt8 := (List.range str.utf8ByteSize).map fun i => (str.toUTF8[i]?).getD 0
  have hblk := allocAt_blocks_eq m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  have hin : Mem.inBounds ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
      fun i => .byte ((str.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩ 0 str.utf8ByteSize = true :=
    inBounds_iff.mpr ⟨by decide, by change 0 + str.utf8ByteSize ≤ str.utf8ByteSize + 1; omega⟩
  have hrb : m'.readBytes bid 0 str.utf8ByteSize = some (bs.map MemByte.byte) := by
    rw [readBytes_of_bounds hblk hin]; simp [bs, List.map_map, Function.comp_def]
  exact ⟨str.utf8ByteSize, bs.map MemByte.byte, bs,
    strlenAt_allocAt_strLit hle base str hsz hnz, hrb, allConcreteBytes_map_byte bs, hnp⟩

theorem _root_.VCGen.OSLocalEffect.blocks_eq_of_isSome {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} (hs : (m.blocks b).isSome = true)
    (hnt : ¬ TouchesBlock mr b) (hnm : ¬ mb b) (hnf : ¬ f b)
    (hne : b ≠ os.errnoBlk) (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    m'.blocks b = m.blocks b :=
  heff.2.2.2.2.1 b hs hnt hnm hnf hne hse

theorem encodeInt_i32_getD_byte (v : BitVec 32) {i : Nat} (hi : i < 4) :
    ∃ u : UInt8, (Mem.encodeInt .i32 v)[i]?.getD .undef = .byte u := by
  simp [Mem.encodeInt, List.getElem?_map, List.getElem?_range (show i < IntKind.i32.bytes from hi)]

/-- A block written at offset 0 with an encoded `int` has its first 4 bytes concrete. -/
theorem _root_.VCGen.BlockWrittenAt.concrete_i32 {blk blk' : Block} {v : BitVec 32}
    (h : BlockWrittenAt blk blk' 0 (Mem.encodeInt .i32 v)) : BytesConcrete blk' 4 := by
  intro i hi
  rw [h.2 i]
  have hl : (Mem.encodeInt .i32 v).length = 4 := encodeInt_length _ _
  have h0 : (0 : Int64).toInt.toNat = 0 := rfl
  rw [h0, hl]
  simp only [Nat.zero_le, true_and, hi, ↓reduceIte, Nat.sub_zero]
  exact encodeInt_i32_getD_byte v hi

theorem _root_.VCGen.OSLocalEffect.of_malloc_ok {m m' : Mem} {os : OSState} {bid : BlockId} {blk : Block}
    (hle : m.nextBlock ≤ m'.nextBlock) (hge : m.nextBlock ≤ bid) (hlt : bid < m'.nextBlock)
    (hnone : m.blocks bid = none) (hsome : m'.blocks bid = some blk) (hperm : blk.perm = .rw) (hkind : blk.kind = .heap)
    (hother : ∀ b, b ≠ bid → m'.blocks b = m.blocks b) :
    OSLocalEffect m m' os os [] (fun _ => False) (fun b => b = bid) (fun _ => False) :=
  ⟨hle, rfl, id, Or.inl rfl,
   fun b hs _ _ _ _ _ => hother b (fun heq => by rw [heq, hnone] at hs; cases hs),
   fun _ _ _ _ htm _ _ => htm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) False.elim,
   fun eblk he _ _ => ⟨eblk, (hother os.errnoBlk (fun heq => by rw [heq, hnone] at he; cases he)).trans he, BlockMetaEq.refl eblk, fun hc _ _ => hc⟩,
   fun _ hf => False.elim hf,
   fun b _ hb hm'n => False.elim (by rw [hother b (fun heq => by rw [heq, hnone] at hb; cases hb), hb] at hm'n; cases hm'n),
   fun b _ hbn hbs => by
     by_cases hbb : b = bid
     · subst hbb; rw [hsome] at hbs; cases hbs; exact ⟨hge, hlt, Or.inr ⟨rfl, hkind, hperm⟩⟩
     · rw [hother b hbb, hbn] at hbs; cases hbs⟩

theorem _root_.VCGen.OSLocalEffect.of_free_heap {m m' : Mem} {os : OSState} {bid : BlockId} {blk : Block}
    (hle : m.nextBlock ≤ m'.nextBlock) (hb : m.blocks bid = some blk) (hk : blk.kind = .heap)
    (hnone : m'.blocks bid = none) (hother : ∀ x, x ≠ bid → m'.blocks x = m.blocks x) :
    OSLocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun x => x = bid) :=
  ⟨hle, rfl, id, Or.inl rfl, fun b _ _ _ hnf _ _ => hother b hnf,
   fun _ _ _ _ htm _ _ => htm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) False.elim,
   fun eblk he hnf _ => ⟨eblk, (hother os.errnoBlk hnf).trans he, BlockMetaEq.refl eblk, fun hc _ _ => hc⟩,
   fun b h => h ▸ ⟨blk, hb, hk, hnone⟩,
   (fun b _ hb0 hm'n => if hbb : b = bid then Or.inl hbb else by rw [hother b hbb, hb0] at hm'n; cases hm'n),
   (fun b _ hbn hbs => if hbb : b = bid then by subst hbb; rw [hnone] at hbs; cases hbs else by rw [hother b hbb, hbn] at hbs; cases hbs)⟩

theorem _root_.VCGen.OSLocalEffect.of_errnoOnly_valid {m m' : Mem} {os os' : OSState}
    (herr_pre : ValidErrno m os) (heo : ErrnoOnlyPost m os m' os') :
    OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  rcases heo with ⟨hos_eq, hle, hother, herr⟩; subst os'; obtain ⟨eblk0, he0, _⟩ := herr_pre
  exact ⟨hle, rfl, id, Or.inl rfl, fun b _ _ _ _ hne _ => hother b hne,
    fun _ _ _ _ htm _ _ => htm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) False.elim,
    fun eblk he _ _ => let ⟨eblk', _, he', hwa⟩ := herr eblk he; ⟨eblk', he', hwa.metaEq, fun _ _ _ => hwa.concrete_i32⟩,
    fun _ hf => False.elim hf,
    (fun b blk hb hnone => if hbe : b = os.errnoBlk then by subst hbe; obtain ⟨_, _, he', _⟩ := herr blk hb; rw [hnone] at he'; cases he'
      else by rw [hother b hbe, hb] at hnone; cases hnone),
    (fun b _ hnone hsome => if hbe : b = os.errnoBlk then by subst hbe; rw [hnone] at he0; cases he0
      else by rw [hother b hbe, hnone] at hsome; cases hsome)⟩

theorem _root_.VCGen.OSLocalEffect.ranges_to_block1 {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {b : BlockId} {a f : BlockId → Prop}
    (honly : ∀ r ∈ mr, r.1 = b) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f) :
    OSLocalEffect m m' os os' [] (fun x => x = b) a f := by
  rcases heff with ⟨hnext, herr, hbud, hstr, hpres, hmut, herrw, hfr, hdrop, hall⟩
  exact ⟨hnext, herr, hbud, hstr,
    fun x hs _ hnm hnf hne hse => hpres x hs (fun ⟨r, hr, hrx⟩ => hnm (hrx.symm.trans (honly r hr))) id hnf hne hse,
    fun x blk hb hne htm hnf hse => htm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) fun hxb => by
      subst hxb
      by_cases htb : TouchesBlock mr x
      · obtain ⟨blk', hb', hmeta, _⟩ := hmut x blk hb hne (Or.inl htb) hnf hse; exact ⟨blk', hb', hmeta, fun h => False.elim (h rfl)⟩
      · exact ⟨blk, (hpres x (by simp [hb]) htb id hnf hne hse).trans hb, BlockMetaEq.refl blk, fun h => False.elim (h rfl)⟩,
    fun eblk he hnf hse => let ⟨e, h1, h2, h3⟩ := herrw eblk he hnf hse
      ⟨e, h1, h2, fun hc _ hm => h3 hc (fun ⟨r, hr, hrx⟩ => hm (hrx.symm.trans (honly r hr))) id⟩,
    hfr, hdrop, hall⟩

theorem _root_.VCGen.OSLocalEffect.trans_clean {mInit m m' : Mem} {osInit os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb mb2 a a2 a' f : BlockId → Prop}
    (heff : OSLocalEffect mInit m osInit os mr mb a f) (hstep : OSLocalEffect m m' os os' [] mb2 a2 (fun _ => False))
    (hmb2 : ∀ x, (mInit.blocks x).isSome = true → mb2 x → False) (ha' : ∀ x, (a x ∨ a2 x) → a' x) :
    OSLocalEffect mInit m' osInit os' mr mb a' f := by
  have hcomp := heff.trans hstep
  rcases hcomp with ⟨hn, he, hb, hstr, hpres, hmut, herrw, hfr, hdrop, hall⟩; rw [List.append_nil] at hpres hmut
  exact ⟨hn, he, hb, hstr,
    fun x hx hnt hnm hnf hne hse => hpres x hx hnt
      (fun h => h.elim hnm fun h2 => h2.elim (hmb2 x hx) fun ⟨hn0, _⟩ => by cases hm : mInit.blocks x <;> simp [hm] at hx hn0)
      (fun h => h.elim hnf fun h2 => False.elim h2.1) hne hse,
    fun x blk hxb hne htm hnf hse =>
      let ⟨blk', hb', hmeta, hbytes⟩ := hmut x blk hxb hne (htm.imp id Or.inl) (fun h => h.elim hnf fun h2 => False.elim h2.1) hse
      ⟨blk', hb', hmeta, fun hnm i hni => hbytes
        (fun h => h.elim hnm fun h2 => h2.elim (hmb2 x (by simp [hxb])) fun ⟨hn0, _⟩ => by simp [hxb] at hn0) i hni⟩,
    fun eblk he hnf hse => let ⟨e, h1, h2, h3⟩ := herrw eblk he (fun h => h.elim hnf fun h2 => False.elim h2.1) hse
      ⟨e, h1, h2, fun hc ht hm => h3 hc (by rw [List.append_nil]; exact ht)
        (fun h => h.elim hm fun h2 => h2.elim (hmb2 _ (by simp [he])) fun ⟨hn0, _⟩ => by simp [he] at hn0)⟩,
    fun x hf => hfr x (Or.inl hf),
    fun x blk hx hnone => (hdrop x blk hx hnone).elim (fun h => h.elim Or.inl fun h2 => False.elim h2.1) Or.inr,
    fun x blk hnone hsome => let ⟨h1, h2, hd⟩ := hall x blk hnone hsome; ⟨h1, h2, hd.imp id fun ⟨ha, hk, hp⟩ => ⟨ha' x (ha.imp And.left id), hk, hp⟩⟩⟩

theorem _root_.VCGen.OSLocalEffect.step_free_fresh {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a a' f : BlockId → Prop} {bid : BlockId}
    (heff : OSLocalEffect mInit m osInit os mr mb a f) (hnone : mInit.blocks bid = none)
    (hfree : OSLocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun x => x = bid))
    (ha' : ∀ x, a x ∧ x ≠ bid → a' x) :
    OSLocalEffect mInit m' osInit os mr mb a' f := by
  have hcomp := heff.trans hfree
  rcases hcomp with ⟨hn, he, hb, hstr, hpres, hmut, herrw, hfr, hdrop, hall⟩; rw [List.append_nil] at hpres hmut
  have hnf_eq : ∀ x, (f x ∨ (x = bid ∧ (mInit.blocks x).isSome = true)) ↔ f x := fun x =>
    ⟨fun h => h.elim id fun ⟨h1, h2⟩ => by subst h1; simp [hnone] at h2, Or.inl⟩
  exact ⟨hn, he, hb, hstr,
    fun x hx hnt hnm hnf hne hse => hpres x hx hnt
      (fun h => h.elim hnm fun h2 => h2.elim False.elim fun ⟨hn0, _⟩ => by cases hm : mInit.blocks x <;> simp [hm] at hx hn0)
      (fun h => hnf ((hnf_eq x).mp h)) hne hse,
    fun x blk hxb hne htm hnf hse =>
      let ⟨blk', hb', hmeta, hbytes⟩ := hmut x blk hxb hne (htm.imp id Or.inl) (fun h => hnf ((hnf_eq x).mp h)) hse
      ⟨blk', hb', hmeta, fun hnm => hbytes (fun h => h.elim hnm fun h2 => h2.elim False.elim fun ⟨hn0, _⟩ => by simp [hxb] at hn0)⟩,
    fun eblk he hnf hse => let ⟨e, h1, h2, h3⟩ := herrw eblk he (fun h => hnf ((hnf_eq _).mp h)) hse
      ⟨e, h1, h2, fun hc ht hm => h3 hc (by rw [List.append_nil]; exact ht)
        (fun h => h.elim hm fun h2 => h2.elim False.elim fun ⟨hn0, _⟩ => by simp [he] at hn0)⟩,
    fun x hf => hfr x ((hnf_eq x).mpr hf),
    fun x blk hx hnone' => (hdrop x blk hx hnone').imp (hnf_eq x).mp id,
    fun x blk hnone' hsome => let ⟨h1, h2, hd⟩ := hall x blk hnone' hsome
      ⟨h1, h2, hd.imp id fun ⟨ha, hk, hp⟩ => ⟨ha' x (ha.elim id False.elim), hk, hp⟩⟩⟩

theorem _root_.VCGen.OSLocalEffect.step_roExt_same {mInit m m' : Mem} {osInit os : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect mInit m osInit os mr mb a f) (hro : ROExt m m') : OSLocalEffect mInit m' osInit os mr mb a f :=
  OSLocalEffect.trans_clean heff (OSLocalEffect.of_roExt (os := os) hro) (fun _ _ hf => hf) (fun _ h => h.elim id False.elim)

theorem _root_.VCGen.OSLocalEffect.step_errnoOnly_valid {mInit m m' : Mem} {osInit os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect mInit m osInit os mr mb a f) (herr_pre : ValidErrno m os) (heo : ErrnoOnlyPost m os m' os') :
    OSLocalEffect mInit m' osInit os' mr mb a f :=
  OSLocalEffect.trans_clean heff (OSLocalEffect.of_errnoOnly_valid herr_pre heo) (fun _ _ hf => hf) (fun _ h => h.elim id False.elim)

theorem _root_.VCGen.OSLocalEffect.step_fresh_block_mut {mInit m m' : Mem} {osInit os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop} {bb : BlockId}
    (heff : OSLocalEffect mInit m osInit os mr mb a f) (hbb_none : mInit.blocks bb = none)
    (hstep : OSLocalEffect m m' os os' [] (fun x => x = bb) (fun _ => False) (fun _ => False)) :
    OSLocalEffect mInit m' osInit os' mr mb a f :=
  OSLocalEffect.trans_clean heff hstep (fun x hx hxb => by subst hxb; simp [hbb_none] at hx) (fun _ h => h.elim id False.elim)

theorem _root_.VCGen.OSLocalEffect.of_memMutRange_block {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hmut : MemMutRange m m' b lo hi) (hblk : (m.blocks b).isSome = true) :
    OSLocalEffect m m' os os [] (fun x => x = b) (fun _ => False) (fun _ => False) :=
  OSLocalEffect.ranges_to_block1 (fun r hr => by rw [List.mem_singleton.mp hr]) (LocalEffect.of_memMutRange (os := os) hmut hblk).to_osLocalEffect

theorem _root_.VCGen.OSLocalEffect.refl_mr (m : Mem) (os : OSState) (mr : List (BlockId × Nat × Nat)) :
    OSLocalEffect m m os os mr (fun _ => False) (fun _ => False) (fun _ => False) :=
  (OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)

theorem _root_.VCGen.OSLocalEffect.post_drop_no_stack_freed {m_clean m m_after : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : OSLocalEffect m m_after os os' mr mb a f) :
    OSLocalEffect m_clean (dropBlks m_after bs) os os' mr mb a f :=
  h.post_drop hslot fun x hx hfrx => by
    obtain ⟨_, hsblk, hsk⟩ := hslot.is_stack x hx
    obtain ⟨_, hfblk, hfk, _⟩ := h.2.2.2.2.2.2.2.1 x hfrx
    rw [hsblk] at hfblk; cases hfblk; rw [hsk] at hfk; cases hfk

theorem _root_.VCGen.OSLocalEffect.to_stackPostPreserved_lib {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (heff : OSLocalEffect m m' os os' mr mb a f) (hstr : os'.strerrorBlk = os.strerrorBlk)
    (hno_stk : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → ¬ TouchesBlock mr b ∧ ¬ mb b) :
    StackPostPreserved m m' (fun _ => False) :=
  ⟨heff.1, fun b blk hb hk => by
    obtain ⟨hnt, hnm⟩ := hno_stk b blk hb hk
    have hnf : ¬ f b := fun hf => by obtain ⟨fblk, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hb] at hfb; cases hfb; rw [hk] at hfk; cases hfk
    have hne : b ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _, _, _, hek⟩ := hlib.2.2.errnoValid; rw [heb] at hb; cases hb; rw [hek] at hk; cases hk
    have heq := heff.2.2.2.2.1 b (by simp [hb]) hnt hnm hnf hne (fun _ => hstr)
    exact ⟨fun _ => heq.trans hb, blk, heq.trans hb, hk⟩⟩

theorem _root_.VCGen.OSLocalEffect.step_malloc_ok {mInit m m' : Mem} {osInit os : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bid : BlockId} {blk : Block} (heff : OSLocalEffect mInit m osInit os mr mb a f)
    (hle : m.nextBlock ≤ m'.nextBlock) (hge : m.nextBlock ≤ bid) (hlt : bid < m'.nextBlock)
    (hnone : m.blocks bid = none) (hsome : m'.blocks bid = some blk) (hperm : blk.perm = .rw) (hkind : blk.kind = .heap)
    (hother : ∀ b, b ≠ bid → m'.blocks b = m.blocks b) :
    OSLocalEffect mInit m' osInit os mr mb (fun x => a x ∨ x = bid) f :=
  OSLocalEffect.trans_clean heff (OSLocalEffect.of_malloc_ok hle hge hlt hnone hsome hperm hkind hother) (fun _ _ hf => hf) (fun _ h => h)

theorem _root_.VCGen.OSLocalEffect.step_range_mem {mInit m m' : Mem} {osInit os : OSState} {mr : List (BlockId × Nat × Nat)} {b : BlockId} {lo hi slo shi : Nat}
    {a f : BlockId → Prop} (heff : OSLocalEffect mInit m osInit os mr (fun _ => False) a f)
    (hmut : MemMutRange m m' b slo shi) (hsome : (m.blocks b).isSome = true) (hmem : (b, lo, hi) ∈ mr) (hlo : lo ≤ slo) (hhi : shi ≤ hi) :
    OSLocalEffect mInit m' osInit os mr (fun _ => False) a f :=
  heff.step_memMutRange_gen hmut hsome
    (Or.inr (Or.inr ⟨⟨(b, lo, hi), hmem, rfl⟩, fun i h1 h2 => ⟨(b, lo, hi), hmem, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩))

theorem _root_.VCGen.OSLocalEffect.step_range_in {mInit m m' : Mem} {osInit os : OSState} {b : BlockId} {lo hi slo shi : Nat} {a f : BlockId → Prop}
    (heff : OSLocalEffect mInit m osInit os [(b, lo, hi)] (fun _ => False) a f) (hmut : MemMutRange m m' b slo shi)
    (hsome : (m.blocks b).isSome = true) (hlo : lo ≤ slo) (hhi : shi ≤ hi) :
    OSLocalEffect mInit m' osInit os [(b, lo, hi)] (fun _ => False) a f :=
  OSLocalEffect.step_range_mem heff hmut hsome (.head _) hlo hhi

theorem _root_.VCGen.OSLocalEffect.trans_subrange_free {mInit m m' : Mem} {osInit os : OSState} {mr1 mr2 mr' : List (BlockId × Nat × Nat)} {f2 : BlockId → Prop}
    (heff1 : OSLocalEffect mInit m osInit os mr1 (fun _ => False) (fun _ => False) (fun _ => False))
    (heff2 : OSLocalEffect m m' os os mr2 (fun _ => False) (fun _ => False) f2)
    (hsub1 : ∀ r ∈ mr1, ∃ r' ∈ mr', r'.1 = r.1 ∧ r'.2.1 ≤ r.2.1 ∧ r.2.2 ≤ r'.2.2)
    (hsub2 : ∀ r ∈ mr2, ∃ r' ∈ mr', r'.1 = r.1 ∧ r'.2.1 ≤ r.2.1 ∧ r.2.2 ≤ r'.2.2)
    (hf2_init : ∀ x, f2 x → (mInit.blocks x).isSome = true ∧ ¬ TouchesBlock mr1 x ∧ x ≠ osInit.errnoBlk) :
    OSLocalEffect mInit m' osInit os mr' (fun _ => False) (fun _ => False) f2 := by
  have hcomp := heff1.trans heff2
  rcases hcomp with ⟨hn, he, hb, hstr, hpres, hmut, herrw, hfr, hdrop, hall⟩
  have htb : ∀ x, TouchesBlock (mr1 ++ mr2) x → TouchesBlock mr' x := fun x ⟨r, hr, hrx⟩ =>
    (List.mem_append.mp hr).elim (fun h1 => let ⟨r', hr', heq, _⟩ := hsub1 r h1; ⟨r', hr', heq.trans hrx⟩)
      (fun h2 => let ⟨r', hr', heq, _⟩ := hsub2 r h2; ⟨r', hr', heq.trans hrx⟩)
  have hin : ∀ x i, InMutRanges (mr1 ++ mr2) x i → InMutRanges mr' x i := fun x i ⟨r, hr, hrx, hlo, hhi⟩ =>
    (List.mem_append.mp hr).elim (fun h1 => let ⟨r', hr', heq, h1', h2'⟩ := hsub1 r h1; ⟨r', hr', heq.trans hrx, by omega, by omega⟩)
      (fun h2 => let ⟨r', hr', heq, h1', h2'⟩ := hsub2 r h2; ⟨r', hr', heq.trans hrx, by omega, by omega⟩)
  have hmb0 : ∀ x, ¬ (False ∨ False ∨ ((mInit.blocks x).isNone = true ∧ False)) := fun _ h => h.elim id fun h2 => h2.elim id And.right
  have hf_iff : ∀ x, (False ∨ (f2 x ∧ (mInit.blocks x).isSome = true)) ↔ f2 x := fun x =>
    ⟨fun h => h.elim False.elim And.left, fun h => Or.inr ⟨h, (hf2_init x h).1⟩⟩
  exact ⟨hn, he, hb, hstr,
    fun x hx hnt _ hnf hne hse => hpres x hx (fun ht => hnt (htb x ht)) (hmb0 x) (mt (hf_iff x).mp hnf) hne hse,
    fun x blk hxb hne htm hnf hse => by
      by_cases h12 : TouchesBlock (mr1 ++ mr2) x
      · obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut x blk hxb hne (Or.inl h12) (mt (hf_iff x).mp hnf) hse
        exact ⟨blk', hb', hmeta, fun _ i hni => hbytes (hmb0 x) i (fun h => hni (hin x i h))⟩
      · exact ⟨blk, (hpres x (by simp [hxb]) h12 (hmb0 x) (mt (hf_iff x).mp hnf) hne hse).trans hxb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
    fun eblk he hnf hse => let ⟨e, h1, h2, h3⟩ := herrw eblk he (mt (hf_iff _).mp hnf) hse
      ⟨e, h1, h2, fun hc ht _ => h3 hc (fun t => ht (htb _ t)) (hmb0 _)⟩,
    fun x hf => hfr x ((hf_iff x).mpr hf),
    fun x blk hx hnone => (hdrop x blk hx hnone).imp (hf_iff x).mp id,
    fun x blk hnone hsome => let ⟨h1, h2, hd⟩ := hall x blk hnone hsome; ⟨h1, h2, hd.imp id fun ⟨ha, _, _⟩ => False.elim (ha.elim And.left id)⟩⟩

theorem _root_.VCGen.OSLocalEffect.to_stackPostPreserved_empty {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f) (hstr : os'.strerrorBlk = os.strerrorBlk)
    (herr_nonstk : ∀ blk, m.blocks os.errnoBlk = some blk → blk.kind ≠ .stack)
    (hno_stk : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → ¬ TouchesBlock mr b ∧ ¬ mb b) :
    StackPostPreserved m m' (fun _ => False) :=
  ⟨heff.1, fun b blk hb hk => by
    obtain ⟨hnt, hnm⟩ := hno_stk b blk hb hk
    have hnf : ¬ f b := fun hf => by obtain ⟨fblk, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hb] at hfb; cases hfb; rw [hk] at hfk; cases hfk
    have heq := heff.2.2.2.2.1 b (by simp [hb]) hnt hnm hnf (fun heq => herr_nonstk blk (heq ▸ hb) hk) (fun _ => hstr)
    exact ⟨fun _ => heq.trans hb, blk, heq.trans hb, hk⟩⟩

theorem _root_.VCGen.OSLocalEffect.to_framePreserved_no_errno {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {allowed : BlockSet} (heff : OSLocalEffect m m' os os' mr mb a f) (herr_eq : m'.blocks os.errnoBlk = m.blocks os.errnoBlk)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hpre : ∀ b, (m.blocks b).isSome = true → ¬ allowed b → ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b)
    (hall : ∀ b, (m.blocks b).isNone = true → ¬ allowed b → ¬ a b) :
    FramePreserved m m' allowed :=
  ⟨fun b hs hna => if hbe : b = os.errnoBlk then hbe ▸ herr_eq
    else let ⟨h1, h2, h3⟩ := hpre b hs hna; heff.2.2.2.2.1 b hs h1 h2 h3 hbe (fun _ => hstr_eq),
   fun b blk hnone hsome hna => (heff.2.2.2.2.2.2.2.2.2 b blk hnone hsome).2.2.elim id fun ⟨ha, _⟩ => False.elim (hall b (by simp [hnone]) hna ha)⟩

theorem _root_.VCGen.OSLocalEffect.congr_freed {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f1 f2 : BlockId → Prop}
    (hiff : ∀ x, f1 x ↔ f2 x) (heff : OSLocalEffect m m' os os' mr mb a f1) : OSLocalEffect m m' os os' mr mb a f2 := by
  rcases heff with ⟨hn, he, hb, hs, hp, hm, hew, hfr, hdr, hal⟩
  exact ⟨hn, he, hb, hs, fun b h1 h2 h3 h4 => hp b h1 h2 h3 (mt (hiff b).mp h4),
    fun b blk h1 h2 h3 h4 => hm b blk h1 h2 h3 (mt (hiff b).mp h4),
    fun eblk h1 h2 => hew eblk h1 (mt (hiff _).mp h2), fun b h2 => hfr b ((hiff b).mpr h2),
    fun b blk h1 h2 => (hdr b blk h1 h2).imp (hiff b).mp id, hal⟩

theorem _root_.VCGen.OSLocalEffect.of_snprintf_ok {m m' : Mem} {os : OSState} {bb : BlockId} {ob : Int64} {sz : BitVec 64} {outBytes : List UInt8}
    (herr_pre : ValidErrno m os) (hbb_some : (m.blocks bb).isSome = true) (hbb_ne_err : bb ≠ os.errnoBlk)
    (hle : m.nextBlock ≤ m'.nextBlock) (hother : ∀ x, x ≠ bb → x ≠ os.errnoBlk → m'.blocks x = m.blocks x)
    (herr_m : ∀ eblk, m.blocks os.errnoBlk = some eblk →
      ∃ (eblk' : Block) (e : Int32), m'.blocks os.errnoBlk = some eblk' ∧ BlockMetaEq eblk eblk' ∧
        (∀ i < 4, eblk'.bytes i = (Mem.encodeInt .i32 (BitVec.ofInt 32 e.toInt))[i]?.getD .undef))
    (hbb_wr : bb ≠ os.errnoBlk → ∀ blk, m.blocks bb = some blk →
      ∃ blk', m'.blocks bb = some blk' ∧ BlockWrittenAt blk blk' ob (outBytes.map MemByte.byte) ∧
        (Mem.inBounds blk ob sz.toNat = true → ∃ slen < sz.toNat, m'.strlenAt bb ob = some slen)) :
    OSLocalEffect m m' os os [] (fun x => x = bb) (fun _ => False) (fun _ => False) := by
  obtain ⟨eblk0, he0, _⟩ := herr_pre
  exact ⟨hle, rfl, id, Or.inl rfl, fun b _ _ hnm _ hne _ => hother b hnm hne,
    fun b blk hb _ htm _ _ => htm.elim (fun ht => False.elim (touchesBlock_nil _ ht)) fun h => by
      subst h; obtain ⟨blk', hb', hwa, _⟩ := hbb_wr hbb_ne_err blk hb; exact ⟨blk', hb', hwa.metaEq, fun hne' => False.elim (hne' rfl)⟩,
    fun eblk he _ _ => let ⟨eblk', e, he', hmeta, hby⟩ := herr_m eblk he
      ⟨eblk', he', hmeta, fun _ _ _ i hi => by rw [hby i hi]; exact encodeInt_i32_getD_byte _ hi⟩,
    fun _ hf => False.elim hf,
    (fun b blk hb hnone => if hbe : b = os.errnoBlk then by subst hbe; obtain ⟨_, _, he', _⟩ := herr_m blk hb; rw [hnone] at he'; cases he'
      else if hbb : b = bb then by subst hbb; obtain ⟨_, hb', _⟩ := hbb_wr hbb_ne_err blk hb; rw [hnone] at hb'; cases hb'
      else by rw [hother b hbb hbe, hb] at hnone; cases hnone),
    (fun b _ hnone hsome => if hbe : b = os.errnoBlk then by subst hbe; rw [hnone] at he0; cases he0
      else if hbb : b = bb then by subst hbb; rw [hnone] at hbb_some; cases hbb_some
      else by rw [hother b hbb hbe, hnone] at hsome; cases hsome)⟩

theorem _root_.VCGen.StackSlotExt.drop_stackPostPreserved {m_clean m m_after : Mem} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hstk' : StackPostPreserved m m_after (fun _ => False)) :
    StackPostPreserved m_clean (dropBlks m_after bs) (fun _ => False) :=
  ⟨Nat.le_trans hslot.next_le hstk'.1, fun b blk hb hk =>
    let hb_not := hslot.not_mem_of_some hb
    let hb_a := (hstk'.2 b blk ((hslot.agree b hb_not).trans hb) hk).1 id
    ⟨fun _ => (dropBlks_blocks_not_mem _ _ hb_not).trans hb_a, blk, (dropBlks_blocks_not_mem _ _ hb_not).trans hb_a, hk⟩⟩

theorem _root_.VCGen.StackSlotExt.drop_framePreserved {m_clean m m_after : Mem} {bs : List BlockId} {allowed : BlockSet}
    (hslot : StackSlotExt bs m_clean m) (hfp : FramePreserved m m_after allowed) :
    FramePreserved m_clean (dropBlks m_after bs) allowed :=
  ⟨fun b hs hna => let hb_not := hslot.not_mem_of_some (Option.isSome_iff_exists.mp hs).choose_spec
    (dropBlks_blocks_not_mem _ _ hb_not).trans ((hfp.1 b (by rw [hslot.agree b hb_not]; exact hs) hna).trans (hslot.agree b hb_not)),
   fun b blk hnone_c hsome_d hna => if hbs : b ∈ bs then by rw [dropBlks_blocks_mem _ _ hbs] at hsome_d; cases hsome_d
    else by rw [dropBlks_blocks_not_mem _ _ hbs] at hsome_d; exact hfp.2 b blk ((hslot.agree b hbs).trans hnone_c) hsome_d hna⟩

theorem _root_.VCGen.StackSlotExt.mono_gzStateInv {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem} {bs : List BlockId} {gw : GzWitness}
    (hslot : StackSlotExt bs m_clean m) (hi : GzStateInv tags gEnv m_clean gw) : GzStateInv tags gEnv m gw :=
  GzStateInv.congr_blocks (fun b hb => hslot.agree b (hslot.not_mem_of_some (hi.owned_heap b hb).choose_spec.1))
    (fun b _ hbm _ _ => hslot.agree b (hslot.not_mem_of_some hbm)) hi

theorem _root_.VCGen.StackSlotExt.drop_gzStateInv {tags : TypeEnv} {gEnv : Env} {m_clean m m_after : Mem} {bs : List BlockId} {gw : GzWitness}
    (hslot : StackSlotExt bs m_clean m) (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hi : GzStateInv tags gEnv m_after gw) : GzStateInv tags gEnv (dropBlks m_after bs) gw :=
  GzStateInv.congr_blocks
    (fun b hb => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk (hi.owned_heap b hb).choose_spec.1 (by rw [(hi.owned_heap b hb).choose_spec.2.1]; decide)).1)
    (fun b _ hba hgk _ => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk hba (by rw [hgk]; decide)).1) hi

theorem _root_.Zlib.Spec.FramePreserved.congr_blocks_right {m m1 m2 : Mem} {allowed : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hfp : FramePreserved m m1 allowed) : FramePreserved m m2 allowed :=
  ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna), fun b blk hn hs hna => hfp.2 b blk hn ((hblks b).symm.trans hs) hna⟩

/-- The same lemma under the name dot notation looks for (`hfp.congr_blocks_right hblks`), now that
`FramePreserved` is defined in `C99.Spec`. -/
theorem _root_.C99.Spec.FramePreserved.congr_blocks_right {m m1 m2 : Mem} {allowed : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hfp : FramePreserved m m1 allowed) : FramePreserved m m2 allowed :=
  Zlib.Spec.FramePreserved.congr_blocks_right hblks hfp

noncomputable def _root_.Zlib.Proof.FrozenCallSpec.of_vcFn_osLocalEffect {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop) (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn) (herase : annBody.erase = fn.body) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨ (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpre_lib : ∀ {m : Mem} {os : OSState} {args : List Val}, pre m os args → LibGlobalsOk prog gEnv m0 os0 m os)
    (heff_of_post : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hpost_ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) → post m0' os0' args rv m1 os' → post m0' os0' args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}, StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      pre m_clean os args → post m os args rv m_after os' → post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFn prog cfg specs fn annBody pre post) : FrozenCallSpec prog cfg ext fn pre post :=
  have hstk_lem : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧ (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
    intro m_clean m m' os os' args rv bs hslot hp hpo
    obtain ⟨mr, mb, a, f, ⟨hnext, _, _, _, hpres, hmut, _, hfr, _, _⟩, hstr_eq, hdisj⟩ := heff_of_post hslot hp hpo
    obtain ⟨eblk, heblk, _, _, _, hek⟩ := (hpre_lib hp).2.2.errnoValid
    have herr_not : os.errnoBlk ∉ bs := hslot.not_mem_of_some heblk
    have hm_err : m.blocks os.errnoBlk = some eblk := (hslot.agree os.errnoBlk herr_not).trans heblk
    have hnf_stk : ∀ x blk, m.blocks x = some blk → blk.kind = .stack → ¬ f x := fun x blk hbm hstk hf => by
      obtain ⟨fblk, hfblk, hfk, _⟩ := hfr x hf; rw [hbm] at hfblk; cases hfblk; rw [hstk] at hfk; cases hfk
    exact ⟨hnext,
      fun x hx blk hbm hstk => let ⟨hnt, hnm⟩ := hdisj x hx
        (hpres x (by simp [hbm]) hnt hnm (hnf_stk x blk hbm hstk) (fun heq => herr_not (heq ▸ hx)) (fun _ => hstr_eq)).trans hbm,
      fun x blk hbm hstk => by
        have hne : x ≠ os.errnoBlk := fun heq => by subst heq; rw [hm_err] at hbm; cases hbm; rw [hek] at hstk; cases hstk
        by_cases htm : TouchesBlock mr x ∨ mb x
        · obtain ⟨blk', hb', hmeta, _⟩ := hmut x blk hbm hne htm (hnf_stk x blk hbm hstk) (fun _ => hstr_eq)
          exact ⟨blk', hb', hmeta.2.2.2.1.trans hstk⟩
        · have hnot := not_or.mp htm
          exact ⟨blk, (hpres x (by simp [hbm]) hnot.1 hnot.2 (hnf_stk x blk hbm hstk) hne (fun _ => hstr_eq)).trans hbm, hstk⟩⟩
  FrozenCallSpec.of_vcFn_local specs fn annBody pre post hfn herase hsc hret_ty hpost_ext hpre_mono hstk_lem
    (fun hslot hp hpo => hpost_drop hslot (hstk_lem hslot hp hpo).2.1 hp hpo) hvc

/-! ## 3. Shared `gz_state` / `gzFile_s` / `z_stream` VCGen Helpers -/

theorem vcVarCont_none_fnProto {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hstk : stk.lookup x = none)
    (hng : x ∉ allGlobalVarNames) (hne : x ∉ allEnumConstNames)
    (hproto : prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcVarCont prog gEnv r stk m os mv mh x K none := by
  unfold vcVarCont; dsimp only
  rw [hstk, h.base.gEnv_lookup_none x hng, h.base.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

theorem vcVarCont_fnProto {prog : Prog} {gEnv baseEnv : Env} {m0 : Mem} {os0 : OSState}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {P1 : BlockId → CTy → Prop} {P2 : Int → Prop} {P3 : CTy → List CTy → Bool → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hng : x ∉ allGlobalVarNames)
    (hne : x ∉ allEnumConstNames) (hproto : prog.fnProtos x = some (rt, ptys, va))
    (hk : P3 rt ptys va) (henv : baseEnv = gEnv := by first | rfl | exact h.base.globalEnv_eq) :
    match baseEnv.lookup x with
    | some (b, ty) => P1 b ty
    | none => match enumConst? prog.tags x with
      | some ev => P2 ev
      | none => match prog.fnProtos x with
        | some (ret, ps, va) => P3 ret ps va
        | none => False := by
  rw [henv, h.base.gEnv_lookup_none x hng, h.base.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

/-- The exact typedef/anonStruct target type of `gz_statep` in `Zlib/Code/gzlib.c.lean`. -/
abbrev gzStateAnonTy : CTy :=
  .typedef "gz_state"
    (.anonStruct
      [("x", .structTy "gzFile_s"), ("mode", .int .i32), ("fd", .int .i32),
       ("path", .ptr (.int .i8)), ("size", .int .u32), ("want", .int .u32),
       ("in", .ptr (.int .u8)), ("out", .ptr (.int .u8)), ("direct", .int .i32),
       ("junk", .int .i32), ("how", .int .i32), ("again", .int .i32),
       ("start", .typedef "z_off64_t" (.int .i64)), ("eof", .int .i32),
       ("past", .int .i32), ("level", .int .i32), ("strategy", .int .i32),
       ("reset", .int .i32), ("skip", .typedef "z_off64_t" (.int .i64)),
       ("err", .int .i32), ("msg", .ptr (.int .i8)),
       ("strm", .typedef "z_stream" (.structTy "z_stream_s"))])

theorem sizeofTy_gzStateAnon {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    sizeofTy prog.tags gzStateAnonTy = 248 := by
  rw [h.base.prog_tags_eq]
  have hga : alignofAux (progOfTUs Zlib.allFiles).tags 15 (.structTy "gzFile_s") = 8 := by
    have := alignofTy_gzFile_s; unfold alignofTy at this; rwa [prog_tags_len] at this
  have hgs : sizeofAux (progOfTUs Zlib.allFiles).tags 15 (.structTy "gzFile_s") = 24 := by
    have := sizeofTy_gzFile_s; unfold sizeofTy at this; rwa [prog_tags_len] at this
  have hza : alignofAux (progOfTUs Zlib.allFiles).tags 15 (.typedef "z_stream" (.structTy "z_stream_s")) = 8 := by
    have := alignofTy_z_stream_s; unfold alignofTy at this; rw [alignofAux_typedef]; rwa [prog_tags_len] at this
  have hzs : sizeofAux (progOfTUs Zlib.allFiles).tags 15 (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
    have := sizeofTy_z_stream_s; unfold sizeofTy at this; rw [sizeofAux_typedef]; rwa [prog_tags_len] at this
  unfold sizeofTy gzStateAnonTy; rw [prog_tags_len, sizeofAux_typedef, sizeofAux]
  simp only [sizeofStructFields, hga, hgs, hza, hzs, alignofAux_int, alignofAux_ptr, alignofAux_typedef,
    sizeofAux_int, sizeofAux_ptr, sizeofAux_typedef, IntKind.align, IntKind.bytes]
  rfl

theorem fieldLayout?_gzStateAnon_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (fld : String) :
    fieldLayout? prog.tags gzStateAnonTy fld =
      fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "gz_state") fld := by
  rw [h.base.prog_tags_eq]; unfold fieldLayout? gzStateAnonTy; rfl

theorem fieldLayout?_gzStateAnon_of_field {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc}
    (hf : gzStateSchema.field? fld = some fd) :
    fieldLayout? prog.tags gzStateAnonTy fld = some (fd.off, fd.ty) := by
  rw [fieldLayout?_gzStateAnon_eq h]
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  rw [← hname]; exact gzStateLayoutOK.fieldLayoutSome fd hmem

theorem fieldLayout?_gzFile_of_field {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc}
    (hf : gzFileSchema.field? fld = some fd) :
    fieldLayout? prog.tags (.structTy "gzFile_s") fld = some (fd.off, fd.ty) := by
  rw [h.base.prog_tags_eq]
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  rw [← hname]; exact gzFileLayoutOK.fieldLayoutSome fd hmem

theorem fieldLayout?_zStream_typedef_avail_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) := by
  rw [← fieldLayout?_unqual, h.base.prog_tags_eq]; exact fieldLayout_z_stream_s_avail_in

theorem gzState_vc_write {prog : Prog} {cfg : PointerConfig} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {addr : Int64} {vals : FieldVals}
    {fd : FieldDesc} {fty : CTy} {rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags m b 0 gzStateSchema true vals) (hmem : fd ∈ gzStateSchema.fields)
    (htyeq : fd.ty = fty) (haddr : addr = Int64.ofInt (Int64.toInt 0 + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt ∨
      (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcCast m fd.ty rval fun cv _ => ValScalarTyped fd.ty cv ∧
      ∀ m', Sem.writeVal m b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty cv = some m' →
        StructAt prog.tags m' b 0 gzStateSchema true (vals.set fd.name cv) →
        MemMutRange m m' b ((0 : Int64).toInt.toNat + fd.off) ((0 : Int64).toInt.toNat + fd.off + fd.sz) →
        K cv fd.ty { regs := r, stack := stk, mem := m', os := os } mv ((b, Int64.ofInt (Int64.toInt 0 + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq { regs := r, stack := stk, mem := m, os := os } mv mh b addr fty rval rty K :=
  StructAt.vc_write_match_by_mem (s := { regs := r, stack := stk, mem := m, os := os }) hs hmem htyeq haddr hnc hmh hcast

theorem vcExprR_arrow_gzState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId} {vals : FieldVals}
    {fd : FieldDesc} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hnmv : x ∉ mv) (hs : StructAt prog.tags m b 0 gzStateSchema true vals) (hf : gzStateSchema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt ∨
      (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v) (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.arrow (.var x) fld) K := by
  unfold vcExprR; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]; rw [fieldLayout?_gzStateAnon_of_field h hf]
  exact StructAt.vc_read_match (s := { regs := r, stack := stk, mem := m, os := os }) hs hf hnonAgg hmh hv hk

theorem vcExprDiscard_assign_arrow_gzState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {rhs : CExpr} {b : BlockId} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hf : gzStateSchema.field? fld = some fd) (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.assign op (.arrow (.var x) fld) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]; rw [fieldLayout?_gzStateAnon_of_field h hf]
  simp only [hnotAgg, Bool.false_eq_true, ↓reduceIte]; exact hrhs

theorem vcExprR_member_arrow_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId} {vals : FieldVals}
    {fd : FieldDesc} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hnmv : x ∉ mv) (hs : StructAt prog.tags m b 0 gzFileSchema true vals) (hf : gzFileSchema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt ∨
      (Int64.ofInt (Int64.toInt 0 + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v) (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.member (.arrow (.var x) "x") fld) K := by
  unfold vcExprR; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
  dsimp only; rw [fieldLayout?_gzFile_of_field h hf]
  exact StructAt.vc_read_match (s := { regs := r, stack := stk, mem := m, os := os }) hs hf hnonAgg hmh hv hk

theorem vcExprDiscard_assign_member_arrow_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {rhs : CExpr} {b : BlockId} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hf : gzFileSchema.field? fld = some fd) (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.assign op (.member (.arrow (.var x) "x") fld) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
  dsimp only; rw [fieldLayout?_gzFile_of_field h hf]; simp only [hnotAgg, Bool.false_eq_true, ↓reduceIte]; exact hrhs

theorem vcExprR_member_arrow_strm_avail_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {b : BlockId} {vals : FieldVals} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hs : StructAt prog.tags m b 136 zStreamSchema true vals)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (Int64.toInt 136 + (8 : Nat))).toInt ∨
      (Int64.ofInt (Int64.toInt 136 + (8 : Nat))).toInt + (4 : Int) ≤ p.2.1.toInt)
    (hv : vals "avail_in" = some v) (hk : K v (CTy.typedef "uInt" (.int .u32)).decay { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.member (.arrow (.var x) "strm") "avail_in") K := by
  unfold vcExprR; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only; rw [fieldLayout?_zStream_typedef_avail_in h]
  have h136 : Int64.ofInt (Int64.toInt 0 + (136 : Nat)) = (136 : Int64) := rfl; rw [h136]
  exact StructAt.vc_read_match (s := { regs := r, stack := stk, mem := m, os := os })
    (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩) hs rfl rfl hmh hv hk

theorem vcExprDiscard_assign_member_arrow_strm_avail_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {rhs : CExpr} {b : BlockId}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (Int64.toInt 136 + (8 : Nat)))
        (.typedef "uInt" (.int .u32)) rval rty (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.assign op (.member (.arrow (.var x) "strm") "avail_in") rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only; rw [fieldLayout?_zStream_typedef_avail_in h]
  have h136 : Int64.ofInt (Int64.toInt 0 + (136 : Nat)) = (136 : Int64) := rfl; rw [h136]; exact hrhs

theorem bv32_one_eq_zero : ((1 : BitVec IntKind.i32.bits) = 0) = False := by change ((1 : BitVec 32) = 0) = False; decide
theorem bv32_zero_eq_zero : ((0 : BitVec IntKind.i32.bits) = 0) = True := eq_self _
theorem bv32_neg1_eq : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = BitVec.ofInt 32 (-1) := by
  change BitVec.ofInt 32 (-(BitVec.ofInt 32 1).toInt) = BitVec.ofInt 32 (-1); decide
theorem bv32_neg1_inRange :
    decide (IntKind.i32.minVal ≤ -(BitVec.ofInt IntKind.i32.bits 1).toInt) = true ∧
    decide (-(BitVec.ofInt IntKind.i32.bits 1).toInt ≤ IntKind.i32.maxVal) = true := by decide
theorem bv32_neg4_eq : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 4).toInt) = BitVec.ofInt 32 (-4) := by
  change BitVec.ofInt 32 (-(BitVec.ofInt 32 4).toInt) = BitVec.ofInt 32 (-4); decide
theorem bv32_neg4_inRange :
    decide (IntKind.i32.minVal ≤ -(BitVec.ofInt IntKind.i32.bits 4).toInt) = true ∧
    decide (-(BitVec.ofInt IntKind.i32.bits 4).toInt ≤ IntKind.i32.maxVal) = true := by decide
theorem ofIntCast_i32_self (v : BitVec 32) : Sem.ofIntCast .i32 (valIntNum .i32 v) = .int .i32 v := by
  simp [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits]

class IsPtrTy (ty : CTy) : Prop where
  eq : ty.isPtr = true
instance {inner : CTy} : IsPtrTy (.ptr inner) := ⟨rfl⟩
instance {inner : CTy} [h : IsPtrTy inner] : IsPtrTy (.const_ inner) := ⟨h.eq⟩
instance {nm : String} {inner : CTy} [h : IsPtrTy inner] : IsPtrTy (.typedef nm inner) := ⟨h.eq⟩

class UnqualEq (ty : CTy) (u : CTy) : Prop where
  eq : ty.unqual = u
instance {k : IntKind} : UnqualEq (.int k) (.int k) := ⟨rfl⟩
instance {inner u : CTy} [h : UnqualEq inner u] : UnqualEq (.const_ inner) u := ⟨h.eq⟩
instance {nm : String} {inner u : CTy} [h : UnqualEq inner u] : UnqualEq (.typedef nm inner) u := ⟨h.eq⟩

theorem vcCast_ptr_null {m : Mem} {ty : CTy} [hptr : IsPtrTy ty] {K : Val → CTy → Prop}
    (hk : K .null ty) : vcCast m ty .null K := by
  have hp := hptr.eq; unfold vcCast vcPureCast?; cases hu : ty.unqual <;> simp [CTy.isPtr, CTy.isVoid, CTy.intKind?, hu] at hp ⊢; exact hk

theorem vcCast_ptr_ptr {m : Mem} {ty : CTy} [hptr : IsPtrTy ty] {b : BlockId} {off : Int64}
    {K : Val → CTy → Prop} (hk : K (.ptr b off) ty) : vcCast m ty (.ptr b off) K := by
  have hp := hptr.eq; unfold vcCast vcPureCast?; cases hu : ty.unqual <;> simp [CTy.isPtr, CTy.isVoid, CTy.intKind?, hu] at hp ⊢; exact hk

theorem vcCast_int {m : Mem} {ty : CTy} {k k1 : IntKind} {v : BitVec k1.bits}
    (hty : ty.unqual = .int k := by rfl) {K : Val → CTy → Prop}
    (hk : K (Sem.ofIntCast k (valIntNum k1 v)) ty) : vcCast m ty (.int k1 v) K := by
  unfold vcCast vcPureCast?; rw [hty]; exact hk

theorem vcCast_zero_ptr {m : Mem} {ty : CTy} (hptr : ty.isPtr = true) {K : Val → CTy → Prop} (hk : K .null ty) :
    vcCast m ty (.int .i32 0) K := by
  unfold vcCast vcPureCast? CTy.isPtr at *
  cases hu : ty.unqual <;> simp [hu, CTy.isVoid, CTy.intKind?] at hptr ⊢
  exact hk

theorem vcReturn_int {m : Mem} {ty : CTy} {k k1 : IntKind} {v : BitVec k1.bits}
    (hty : ty.unqual = .int k := by rfl) {onVoid : Prop} {K : Val → CTy → Prop}
    (hk : K (Sem.ofIntCast k (valIntNum k1 v)) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int k1 v) K) := by
  have hnv : ty.isVoid = false := by cases ty <;> simp_all [CTy.unqual, CTy.isVoid]
  rw [hnv]; simp only [Bool.false_eq_true, ↓reduceIte]; exact vcCast_int hty hk

theorem vcReturn_i32 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .i32)] {v : BitVec 32}
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K (.int .i32 v) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .i32 v) K) :=
  vcReturn_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] using hk)

theorem vcReturn_i64 {m : Mem} {ty : CTy} {v : BitVec 64} (hty : ty.unqual = .int .i64 := by rfl)
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K (.int .i64 v) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .i64 v) K) :=
  vcReturn_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] using hk)

theorem vcReturn_zero_ptr {m : Mem} {ty : CTy} (hptr : ty.isPtr = true)
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K .null ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .i32 0) K) := by
  have hnv : ty.isVoid = false := by unfold CTy.isPtr CTy.isVoid at *; cases hu : ty.unqual <;> simp [hu] at hptr ⊢
  rw [hnv]; simp only [Bool.false_eq_true, ↓reduceIte]; exact vcCast_zero_ptr hptr hk

theorem vcReturn_ptr_null {m : Mem} {ty : CTy} [hptr : IsPtrTy ty]
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K .null ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty .null K) := by
  have hp := hptr.eq; have hnv : ty.isVoid = false := by unfold CTy.isPtr CTy.isVoid at *; cases hu : ty.unqual <;> simp [hu] at hp ⊢
  rw [hnv]; simp only [Bool.false_eq_true, ↓reduceIte]; exact vcCast_ptr_null hk

theorem vcReturn_ptr_ptr {m : Mem} {ty : CTy} [hptr : IsPtrTy ty] {b : BlockId} {off : Int64}
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K (.ptr b off) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.ptr b off) K) := by
  have hp := hptr.eq; have hnv : ty.isVoid = false := by unfold CTy.isPtr CTy.isVoid at *; cases hu : ty.unqual <;> simp [hu] at hp ⊢
  rw [hnv]; simp only [Bool.false_eq_true, ↓reduceIte]; exact vcCast_ptr_ptr hk

theorem vcCast_i32 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .i32)] {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .i32 v) ty) : vcCast m ty (.int .i32 v) K :=
  vcCast_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] using hk)

theorem vcCast_u32 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .u32)] {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .u32 v) ty) : vcCast m ty (.int .u32 v) K :=
  vcCast_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hk)

theorem vcCast_i64 {m : Mem} {ty : CTy} {v : BitVec 64} (hty : ty.unqual = .int .i64 := by rfl)
    {K : Val → CTy → Prop} (hk : K (.int .i64 v) ty) : vcCast m ty (.int .i64 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] using hk)

theorem vcCast_u64 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .u64)] {v : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u64 v) ty) : vcCast m ty (.int .u64 v) K :=
  vcCast_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hk)

theorem vcCast_i32_to_u32 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .u32)] {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .u32 v) ty) : vcCast m ty (.int .i32 v) K :=
  vcCast_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] using hk)

theorem vcCast_i32_to_i64 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .i64)] {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .i64 (BitVec.ofInt 64 v.toInt)) ty) : vcCast m ty (.int .i32 v) K :=
  vcCast_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte] using hk)

theorem vst_int {ty : CTy} {k : IntKind} [hty : UnqualEq ty (.int k)] (v : BitVec k.bits) :
    ValScalarTyped ty (.int k v) := by unfold ValScalarTyped; rw [hty.eq]; exact ⟨v, rfl⟩
theorem vst_null {ty : CTy} [hptr : IsPtrTy ty] :
    ValScalarTyped ty .null := by have hp := hptr.eq; unfold ValScalarTyped; cases hu : ty.unqual <;> simp [CTy.isPtr, hu] at hp ⊢
theorem vst_ptr {ty : CTy} [hptr : IsPtrTy ty] (b : BlockId) (o : Int64) :
    ValScalarTyped ty (.ptr b o) := by have hp := hptr.eq; unfold ValScalarTyped; cases hu : ty.unqual <;> simp [CTy.isPtr, hu] at hp ⊢

theorem vcExprR_neg_lit {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {n : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlo : -2 ^ 31 ≤ -n) (hhi : -n < 2 ^ 31) (_hlo0 : -2 ^ 31 ≤ n) (_hhi0 : n < 2 ^ 31)
    (hk : K (.int .i32 (BitVec.ofInt 32 (-n))) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.unary .neg (.lit n)) K := by
  have hp : IntKind.i32.promote = .i32 := rfl
  have hni : (BitVec.ofInt IntKind.i32.bits n).toInt = n := by
    change (BitVec.ofInt 32 n).toInt = n; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcExprR; unfold vcExprR; unfold vcUnary; dsimp only [CTy.intKind?, CTy.unqual, vcIntUnOp, valIntNum, Sem.ofIntCast]
  rw [hp]; simp only [IntKind.signed, ↓reduceIte, hni]
  refine ⟨fun _ => ?_, hk⟩
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem vcExprR_neg_lit_paren {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {n : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlo : -2 ^ 31 ≤ -n) (hhi : -n < 2 ^ 31) (hlo0 : -2 ^ 31 ≤ n) (hhi0 : n < 2 ^ 31)
    (hk : K (.int .i32 (BitVec.ofInt 32 (-n))) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.paren (.unary .neg (.lit n))) K := by
  unfold vcExprR; exact vcExprR_neg_lit hlo hhi hlo0 hhi0 hk

class NormBV32 (b : BitVec IntKind.i32.bits) (b' : outParam (BitVec 32)) : Prop where
  eq : b = b'
instance (priority := 100) (n : Int) : NormBV32 (BitVec.ofInt IntKind.i32.bits n) (BitVec.ofInt 32 n) := ⟨rfl⟩
instance (priority := 50) (b : BitVec 32) : NormBV32 b b := ⟨rfl⟩

theorem vcBinary_i32_eq {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec IntKind.i32.bits} {a' b' : BitVec 32} [ha : NormBV32 a a'] [hb : NormBV32 b b']
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if decide (a'.toInt = b'.toInt) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rw [ha.eq, hb.eq]
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, cmpOrd, Sem.ofIntCast]; rw [hua]
  simpa only [IntKind.signed, IntKind.bits, ↓reduceDIte, ↓reduceIte, true_and, BitVec.ofInt_toInt, beq_iff_eq] using hk

theorem vcBinary_i32_ne {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec IntKind.i32.bits} {a' b' : BitVec 32} [ha : NormBV32 a a'] [hb : NormBV32 b b']
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if decide (a'.toInt ≠ b'.toInt) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rw [ha.eq, hb.eq]
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, cmpOrd, Sem.ofIntCast]; rw [hua]
  simpa only [IntKind.signed, IntKind.bits, ↓reduceDIte, ↓reduceIte, true_and, BitVec.ofInt_toInt, bne_iff_ne] using hk

theorem vcBinary_u64_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 64} {K : Val → CTy → Prop}
    (hk : K (.int .u64 (a + b)) (.int .u64)) : vcBinary cfg tags m .add (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 64 (↑a.toNat) + BitVec.ofInt 64 (↑b.toNat) = a + b by simp) ▸ hk

theorem vcBinary_u64_add_lit {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {n : Int} {K : Val → CTy → Prop}
    (hn : -2 ^ 31 ≤ n ∧ n < 2 ^ 31) (hk : K (.int .u64 (a + BitVec.ofInt 64 n)) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 a) (.int .u64) (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) (.int .i32) K := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  have hni : (BitVec.ofInt IntKind.i32.bits n).toInt = n := by
    change (BitVec.ofInt 32 n).toInt = n; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua, hni]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 64 (↑a.toNat) + BitVec.ofInt 64 n = a + BitVec.ofInt 64 n by simp) ▸ hk

theorem promote_i8 : IntKind.i8.promote = .i32 := rfl
theorem promote_u8 : IntKind.u8.promote = .i32 := rfl
theorem promote_i16 : IntKind.i16.promote = .i32 := rfl
theorem promote_u16 : IntKind.u16.promote = .i32 := rfl
theorem promote_i32 : IntKind.i32.promote = .i32 := rfl
theorem promote_u32 : IntKind.u32.promote = .u32 := rfl
theorem promote_i64 : IntKind.i64.promote = .i64 := rfl
theorem promote_u64 : IntKind.u64.promote = .u64 := rfl
theorem usualArith_i8_i32 : IntKind.i8.usualArith .i32 = .i32 := rfl
theorem usualArith_i32_i8 : IntKind.i32.usualArith .i8 = .i32 := rfl
theorem usualArith_u8_i32 : IntKind.u8.usualArith .i32 = .i32 := rfl
theorem usualArith_i32_u8 : IntKind.i32.usualArith .u8 = .i32 := rfl
theorem usualArith_i32_i32 : IntKind.i32.usualArith .i32 = .i32 := rfl
theorem usualArith_u32_u32 : IntKind.u32.usualArith .u32 = .u32 := rfl
theorem usualArith_i32_u32 : IntKind.i32.usualArith .u32 = .u32 := rfl
theorem usualArith_u32_i32 : IntKind.u32.usualArith .i32 = .u32 := rfl
theorem usualArith_i64_i32 : IntKind.i64.usualArith .i32 = .i64 := rfl
theorem usualArith_i32_i64 : IntKind.i32.usualArith .i64 = .i64 := rfl
theorem usualArith_i64_u32 : IntKind.i64.usualArith .u32 = .i64 := rfl
theorem usualArith_u32_i64 : IntKind.u32.usualArith .i64 = .i64 := rfl
theorem usualArith_i64_i64 : IntKind.i64.usualArith .i64 = .i64 := rfl
theorem usualArith_i64_u64 : IntKind.i64.usualArith .u64 = .u64 := rfl
theorem usualArith_u64_i64 : IntKind.u64.usualArith .i64 = .u64 := rfl
theorem usualArith_u64_i32 : IntKind.u64.usualArith .i32 = .u64 := rfl
theorem usualArith_i32_u64 : IntKind.i32.usualArith .u64 = .u64 := rfl
theorem usualArith_u64_u32 : IntKind.u64.usualArith .u32 = .u64 := rfl
theorem usualArith_u32_u64 : IntKind.u32.usualArith .u64 = .u64 := rfl
theorem usualArith_u64_u64 : IntKind.u64.usualArith .u64 = .u64 := rfl
theorem valIntNum_i8 (v : BitVec 8) : @valIntNum .i8 v = v.toInt := rfl
theorem valIntNum_u8 (v : BitVec 8) : @valIntNum .u8 v = (v.toNat : Int) := rfl
theorem valIntNum_i16 (v : BitVec 16) : @valIntNum .i16 v = v.toInt := rfl
theorem valIntNum_u16 (v : BitVec 16) : @valIntNum .u16 v = (v.toNat : Int) := rfl
theorem valIntNum_i32 (v : BitVec 32) : @valIntNum .i32 v = v.toInt := rfl
theorem valIntNum_u32 (v : BitVec 32) : @valIntNum .u32 v = (v.toNat : Int) := rfl
theorem valIntNum_i64 (v : BitVec 64) : @valIntNum .i64 v = v.toInt := rfl
theorem valIntNum_u64 (v : BitVec 64) : @valIntNum .u64 v = (v.toNat : Int) := rfl
theorem signed_i8 : IntKind.i8.signed = true := rfl
theorem signed_u8 : IntKind.u8.signed = false := rfl
theorem signed_i16 : IntKind.i16.signed = true := rfl
theorem signed_u16 : IntKind.u16.signed = false := rfl
theorem signed_i32 : IntKind.i32.signed = true := rfl
theorem signed_u32 : IntKind.u32.signed = false := rfl
theorem signed_i64 : IntKind.i64.signed = true := rfl
theorem signed_u64 : IntKind.u64.signed = false := rfl
theorem ite_bool_true {α : Sort _} (a b : α) : (if true = true then a else b) = a := rfl
theorem ite_bool_false {α : Sort _} (a b : α) : (if false = true then a else b) = b := rfl

theorem readNatField?_u32_lt {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) : n < 2 ^ 32 :=
  (readVal_u32_of_readNatField?_schema hok hty hf hfty hrn).1

macro "gz_int_dsimp" : tactic => `(tactic| (
  try dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte,
    promote_i8, promote_u8, promote_i16, promote_u16,
    promote_i32, promote_u32, promote_i64, promote_u64,
    usualArith_i8_i32, usualArith_i32_i8, usualArith_u8_i32, usualArith_i32_u8,
    usualArith_i32_i32, usualArith_u32_u32, usualArith_i32_u32, usualArith_u32_i32,
    usualArith_i64_i32, usualArith_i32_i64, usualArith_i64_u32, usualArith_u32_i64,
    usualArith_i64_i64, usualArith_i64_u64, usualArith_u64_i64,
    usualArith_u64_i32, usualArith_i32_u64, usualArith_u64_u32, usualArith_u32_u64, usualArith_u64_u64,
    vcIntUnOp, Sem.ofIntCast, IntKind.bits]
  try dsimp only [valIntNum_i8, valIntNum_u8, valIntNum_i16, valIntNum_u16,
    valIntNum_i32, valIntNum_u32, valIntNum_i64, valIntNum_u64,
    signed_i8, signed_u8, signed_i16, signed_u16,
    signed_i32, signed_u32, signed_i64, signed_u64]
  try dsimp only [ite_bool_true, ite_bool_false]))

theorem decl_sz_ptr (tags : TypeEnv) (inner : CTy) : (max 1 (sizeofTy tags (.ptr inner)) < ptrDiffLimit) = True :=
  eq_true (by rw [sizeofTy_ptr, ptrDiffLimit_val]; decide)
theorem decl_al_ptr (tags : TypeEnv) (inner : CTy) : (0 < max 1 (alignofTy tags (.ptr inner))) = True :=
  eq_true (by rw [alignofTy_ptr]; decide)
theorem decl_sz_int (tags : TypeEnv) (k : IntKind) : (max 1 (sizeofTy tags (.int k)) < ptrDiffLimit) = True :=
  eq_true (by rw [sizeofTy_int, ptrDiffLimit_val]; cases k <;> decide)
theorem decl_al_int (tags : TypeEnv) (k : IntKind) : (0 < max 1 (alignofTy tags (.int k))) = True :=
  eq_true (by rw [alignofTy_int]; cases k <;> decide)
theorem valScalarTyped_int {k : IntKind} (v : BitVec k.bits) : ValScalarTyped (.int k) (.int k v) = True :=
  eq_true ⟨v, rfl⟩

macro "gz_decls" : tactic => `(tactic|
  simp only [sizeofTy_typedef, alignofTy_typedef,
    decl_sz_ptr, decl_al_ptr, decl_sz_int, decl_al_int, valScalarTyped_int, true_and])

macro "gz_sub_vals_tac" : tactic => `(tactic| (
  intro k val hv
  simp only [FieldVals.set, FieldVals.empty, string_beq_eq_decide] at hv ⊢
  repeat (
    split at hv
    · rename_i hdec
      have heq := of_decide_eq_true hdec
      subst heq
      injection hv with hv
      subst hv
      simp only [String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  )
  cases hv))

theorem _root_.Zlib.Proof.FrozenCallSpec.insert_lookup {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (base : SpecEnv prog cfg ext) (f : FrozenCallSpec prog cfg ext fn Pre Post) {nm : String} (hnm : fn.name = nm := by rfl) :
    SpecEnv.insert base f.spec nm = some f.spec := by
  have hsym : f.spec.sym = nm := f.sym_eq.trans hnm
  rw [← hsym]; exact SpecEnv.insert_self _ _

macro "gz_steps " _h:ident : tactic => `(tactic| (
  try dsimp only [List.contains, List.elem, List.any, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  vc_unfold_to_loop
  try simp only [ne_eq, reduceCtorEq, bv32_one_eq_zero, bv32_zero_eq_zero, bv32_neg1_eq, bv32_neg4_eq,
    bv32_neg1_inRange.1, bv32_neg1_inRange.2, bv32_neg4_inRange.1, bv32_neg4_inRange.2,
    not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true, forall_eq, eq_self]
  try dsimp only [List.contains, List.elem, List.any, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  vc_unfold_to_loop
  try simp only [ne_eq, reduceCtorEq, bv32_one_eq_zero, bv32_zero_eq_zero, bv32_neg1_eq, bv32_neg4_eq,
    bv32_neg1_inRange.1, bv32_neg1_inRange.2, bv32_neg4_inRange.1, bv32_neg4_inRange.2,
    not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true, forall_eq, eq_self]))

theorem vcStmtListGen_assign_state_ptr {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {gb : BlockId}
    {hd : AnnStmt} {tl : List AnnStmt}
    (hf : r.lookup "file" = some (.ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))))
    (hs : r.lookup "state" = some (.undef, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hk : vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { regs := r.set "state" (.ptr gb 0) (.typedef "gz_statep" (.ptr gzStateAnonTy)), stack := [], mem := m, os := os }
      (hd :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { regs := r, stack := [], mem := m, os := os }
      (.expr (.assign .eq (.var "state") (.cast (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.var "file"))) :: hd :: tl) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hs, vcDiscardAssignVarCont_some]
  rw [vcExprR_cast_mk, vcExprR_var_mk, hf, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, vcCast_ptr_ptr ⟨List.not_mem_nil, rfl, ?_⟩⟩
  rw [hs, vcDiscardAssignStepCont_some]
  exact ⟨rfl, vcCast_ptr_ptr ⟨vst_ptr _ _, fun o ho => by subst ho; exact hk⟩⟩

theorem k_congr_i64 {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {a b : BitVec 64} (heq : a = b) (hk : K (.int .i64 b) (.int .i64) s mv mh) :
    K (.int .i64 a) (.int .i64) s mv mh := heq ▸ hk

macro "gz_entry " h:ident : tactic => `(tactic| (
  gz_steps $h; gz_steps $h; gz_decls))

macro "gz_only_decls" : tactic => `(tactic| (
  try simp only [List.contains, List.elem, List.any, String.reduceBEq, BEq.beq, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  repeat (
    rw [vcStmtListGen_cons_mk]
    first | rw [vcStmtGen_decl_mk] | rw [vcStmtGen_decls_mk]
    simp only [List.map_cons, List.map_nil, vcDeclList_reg_none_mk, vcDeclList_reg_expr_mk, vcDeclList_nil_mk,
      vcExprR_lit_mk, Sem.ofIntCast, CTy.stripConst, CTy.unqual, CTy.isVoid, CTy.intKind?, vcCast, vcPureCast?, valIntNum,
      IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true, BitVec.ofInt_toInt,
      isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_const, isScalarPlaceTy_ptr,
      list_lookup_nil, list_lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, eq_self, vcBindVal_int, valScalarTyped_int,
      symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk,
      contPost_normal_mk, and_true, true_and, exists_eq', forall_eq]
    gz_decls)))

macro "gz_file_entry " hne:ident : tactic => `(tactic| (
  gz_only_decls
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨$hne, ?_⟩
  rw [vcExprR_lit_mk]))

macro "gz_step_ret_call" : tactic => `(tactic| (
  gz_only_decls
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [contPost_normal_mk, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcDiscardAssignVarCont_some, CTy.isConst, eq_self, true_and]
  rw [vcExprR_call_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq,
    decide_false, Bool.false_eq_true, ↓reduceIte]))

macro "gz_assign_state" : tactic => `(tactic| (
  refine vcStmtListGen_assign_state_ptr rfl rfl ?_
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]))

macro "gz_read " h:ident " , " hsat:ident " , " fld:term : tactic => `(tactic| (
  refine vcExprR_arrow_gzState $h rfl (by decide) $hsat
    (by gz_schema_field_tac : gzStateSchema.field? $fld = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_))

macro "gz_write_discard " h:ident " , " hsat:ident " , " fld:term : tactic => `(tactic| (
  refine vcExprDiscard_assign_arrow_gzState $h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? $fld = some _) (by decide) ?_
  gz_steps $h
  refine gzState_vc_write $hsat
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? $fld = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_))

macro "gz_write_direct " hsat:ident " , " fld:term : tactic => `(tactic| (
  refine gzState_vc_write $hsat
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? $fld = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_))

theorem vcStmtListGen_return_none {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {k : ContPost} {s : SymState}
    (hstk : s.stack = []) (hk : k.onReturn .void s.mem s.os) :
    vcStmtListGen strict prog cfg contracts baseEnv .void k s [.returnStmt none] := by
  rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen
  have hex : s.exitFn = s.mem := by
    cases s with | mk _ stack mem _ => dsimp only at hstk; subst hstk; cases mem; simp [SymState.exitFn, Mem.freeStack]
  exact ⟨rfl, hex.symm ▸ hk⟩

theorem vcStmtListGen_split1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {k : ContPost} {s : SymState} {hd hd2 : AnnStmt} {tl : List AnnStmt}
    (J : SymState → Prop)
    (hnl1 : ∀ lbl, AnnStmt.annHasLabelList lbl [hd] = false := by intro _; rfl)
    (hnl2 : ∀ lbl, AnnStmt.annHasLabelList lbl (hd2 :: tl) = false := by intro _; rfl)
    (h1 : vcStmtGen strict prog cfg contracts baseEnv retTy { k with normal := J } s hd)
    (h2 : ∀ s', J s' → vcStmtListGen strict prog cfg contracts baseEnv retTy k s' (hd2 :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: hd2 :: tl) :=
  vcStmtListGen_append (ss1 := [hd]) (ss2 := hd2 :: tl) hnl1 hnl2
    (by rw [vcStmtListGen_singleton_mk]; exact h1) h2

theorem readVal_eq_of_osLocalEffect_ranges {tags : TypeEnv} {m m' : Mem}
    {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {b : BlockId} {a f : BlockId → Prop}
    {off : Int64} {ty : CTy} {blk : Block}
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks b = some blk) (hne_err : b ≠ os.errnoBlk) (hnf : ¬ f b)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)
    (_h0 : 0 ≤ off.toInt)
    (hdisj : ∀ r ∈ mr, r.1 = b → r.2.2 ≤ off.toInt.toNat ∨ off.toInt.toNat + sizeofTy tags ty ≤ r.2.1) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  by_cases htb : TouchesBlock mr b
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.2.2.1 b blk hb hne_err (Or.inl htb) hnf hse
    have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes b off len = m.readBytes b off len := by
      intro len hlen
      by_cases hin : Mem.inBounds blk off len = true
      · have hin' : Mem.inBounds blk' off len = true := by simpa [Mem.inBounds, hmeta.1] using hin
        rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
        refine congrArg some (List.map_congr_left fun i hi_mem => ?_)
        have hlt := List.mem_range.mp hi_mem
        refine hbytes id (off.toInt.toNat + i) ?_
        rintro ⟨r, hr, hrb, h1, h2⟩
        have := hdisj r hr hrb; omega
      · have hin_f := Bool.eq_false_iff.mpr hin
        have hin'_f : Mem.inBounds blk' off len = false := by simpa [Mem.inBounds, hmeta.1] using hin_f
        unfold Mem.readBytes; simp [hb, hb', hin_f, hin'_f, guard, failure, Option.bind]
    have hal_eq : ∀ al, Mem.isAligned blk' off al = Mem.isAligned blk off al := fun al => by
      simp [Mem.isAligned, hmeta.2.2.2.2]
    unfold Sem.readVal
    cases hu : ty.unqual with
    | «int» k =>
      have hsz : k.bytes ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
      simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb k.bytes hsz]
    | ptr _ =>
      have hsz : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
      simp only [hb, hb', hal_eq, bind, Option.bind]; congr 2; funext _; rw [hrb 8 hsz]
    | enumTy _ isU =>
      let k := if isU then IntKind.u32 else IntKind.i32
      have hsz : k.bytes ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; cases isU <;> unfold sizeofTy sizeofAux <;> decide
      simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]; congr 2; funext _; rw [hrb k.bytes hsz]
    | fnPtr _ _ _ =>
      have hsz : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      simp only [hb, hb', hal_eq, bind, Option.bind]; congr 2; funext _; rw [hrb 8 hsz]
    | bitField base w sh =>
      have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
      simp only [CTy.intKind?, bind, Option.bind]
      simp only [hrb _ hsz]
    | vaList =>
      have hsz : 24 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
      simp only [hsz24, bind, Option.bind]; rw [hrb 24 hsz]
    | bool =>
      have hsz : 1 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
      simp only [bind, Option.bind]; rw [hrb 1 hsz]
    | flt fk =>
      dsimp only
      cases hik : Sem.fltIntKind? fk with
      | none => rfl
      | some ik =>
        have hsz : ik.bytes ≤ sizeofTy tags ty := by
          rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
        simp only [hb, hb', hal_eq, bind, Option.bind]; congr 2; funext _; rw [hrb ik.bytes hsz]
    | array _ _ | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
    | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl
  · have hbeq := heff.2.2.2.2.1 b (by simp [hb]) htb id hnf hne_err hse
    unfold Sem.readVal Mem.readBytes; simp only [hbeq]

theorem readField?_eq_of_osLocalEffect_ranges {tags : TypeEnv} {m m' : Mem}
    {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {b : BlockId} {a f : BlockId → Prop}
    {off : Int64} {st fld : String} {foff : Nat} {fty : CTy} {blk : Block}
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks b = some blk) (hne_err : b ≠ os.errnoBlk) (hnf : ¬ f b)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (h0 : 0 ≤ (Int64.ofInt (off.toInt + foff)).toInt)
    (hdisj : ∀ r ∈ mr, r.1 = b →
      r.2.2 ≤ (Int64.ofInt (off.toInt + foff)).toInt.toNat ∨
      (Int64.ofInt (off.toInt + foff)).toInt.toNat + sizeofTy tags fty ≤ r.2.1) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  unfold readField?; rw [hfl]; dsimp only [bind, Option.bind]
  exact readVal_eq_of_osLocalEffect_ranges heff hb hne_err hnf hse h0 hdisj

theorem readVal_eq_of_memMutRange {tags : TypeEnv} {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    {off : Int64} {ty : CTy} {blk : Block}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk)
    (h0 : 0 ≤ off.toInt) (hdisj : hi ≤ off.toInt.toNat ∨ off.toInt.toNat + sizeofTy tags ty ≤ lo) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty :=
  readVal_eq_of_osLocalEffect_ranges
    (OSLocalEffect.step_range_in ((OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)) hmut (by simp [hb]) (Nat.le_refl _) (Nat.le_refl _))
    hb hne id (fun _ => rfl) h0 (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hdisj)

theorem readField?_gz_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hse : os.strerrorBlk = some gzBid → os'.strerrorBlk = os.strerrorBlk)
    {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) :
    readField? prog.tags m' (.ptr gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gzBid 0) "gz_state" fld := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.structTy "gz_state") fld = some (fd.off, fd.ty) := by rw [← hnm]; exact (gzStateLayoutOK_of_init h).fieldLayoutSome fd hmem
  have hsz := ((gzStateLayoutOK_of_init h).fieldSizesAligns fd hmem).1
  have hlt := ((gzStateLayoutOK_of_init h).fieldMeta hmem).2.1
  have hoff : (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt = fd.off := by
    simp only [Int64.toInt_zero, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by dsimp only [gzStateSchema] at hlt; omega)
  refine readField?_eq_of_osLocalEffect_ranges heff hb hne hnf hse hfl (by omega) fun r hr hrb => ?_
  rw [hoff, Int.toNat_natCast, hsz]; exact hdisj r hr hrb

theorem readField?_gz_of_memMutRange {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {gzBid : BlockId} {blk : Block} {lo hi : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hmut : MemMutRange m m' gzBid lo hi)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk)
    {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hdisj : hi ≤ fd.off ∨ fd.off + fd.sz ≤ lo) :
    readField? prog.tags m' (.ptr gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gzBid 0) "gz_state" fld :=
  readField?_gz_of_osLocalEffect h
    (OSLocalEffect.step_range_in ((OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)) hmut (by simp [hb]) (Nat.le_refl _) (Nat.le_refl _))
    hb hne id (fun _ => rfl) hf (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hdisj)

theorem readField?_strm_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hse : os.strerrorBlk = some gzBid → os'.strerrorBlk = os.strerrorBlk)
    {fld : String} {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → r.2.2 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ r.2.1) :
    readField? prog.tags m' (.ptr gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gzBid 136) "z_stream_s" fld := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) := by rw [← hnm]; exact (zStreamLayoutOK_of_init h).fieldLayoutSome fd hmem
  have hsz := ((zStreamLayoutOK_of_init h).fieldSizesAligns fd hmem).1
  have hlt := ((zStreamLayoutOK_of_init h).fieldMeta hmem).2.1
  have h136 : (136 : Int64).toInt = 136 := rfl
  have hoff : (Int64.ofInt ((136 : Int64).toInt + fd.off)).toInt = 136 + fd.off := by
    rw [h136]; exact int64_ofInt_toInt (by omega) (by dsimp only [zStreamSchema] at hlt; omega)
  refine readField?_eq_of_osLocalEffect_ranges heff hb hne hnf hse hfl (by omega) fun r hr hrb => ?_
  have hn : (Int64.ofInt ((136 : Int64).toInt + fd.off)).toInt.toNat = 136 + fd.off := by omega
  rw [hn, hsz]; exact hdisj r hr hrb


/-- `GzStrmMsgSafe` survives an `OSLocalEffect` whose byte ranges on the `gz_state` block avoid
`mode`/`size` (`[24, 44)`) and `strm.msg` (`[184, 192)`), with `os.strerrorBlk` unchanged. -/
theorem gzStrmMsgSafe_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 184 ∨ 192 ≤ r.2.1))
    (hs : GzStrmMsgSafe prog.tags m os gzBid) : GzStrmMsgSafe prog.tags m' os' gzBid := by
  intro size hsz hpos hmd old ho mb hmb
  have hS := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hM := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hG := readField?_strm_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : zStreamSchema.field? "msg" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2; dsimp only; omega)
  refine hs size ?_ hpos ?_ old (by rw [← hstr_eq]; exact ho) mb (by rw [← hG]; exact hmb)
  · unfold readNatField? at hsz ⊢; rw [← hS]; exact hsz
  · unfold readIntField? at hmd ⊢; rw [← hM]; exact hmd

/-- `GzWriteRest` survives an `OSLocalEffect` whose byte ranges on the `gz_state` block avoid `mode`/`size`
(`[24, 44)`), `in` (`[48, 56)`) and `strm.next_in`/`strm.avail_in` (`[136, 148)`). -/
theorem gzWriteRest_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 56 ≤ r.2.1) ∧
      (r.2.2 ≤ 136 ∨ 148 ≤ r.2.1))
    (hs : GzWriteRest prog.tags m gzBid) : GzWriteRest prog.tags m' gzBid := by
  have hS := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hM := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hI := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2.1; dsimp only; omega)
  have hN := readField?_strm_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2.2; dsimp only; omega)
  have hA := readField?_strm_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2.2; dsimp only; omega)
  exact hs.of_reads (by unfold readNatField?; rw [hS]) (by unfold readIntField?; rw [hM]) hI hN
    (by unfold readNatField?; rw [hA])

/-- `strm.avail_in` of a live handle is readable. -/
theorem _root_.Zlib.Proof.GzStateInvBase.availIn_some {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX true tags gEnv m gw) :
    ∃ a, readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, b1, _, _, _, _, _, _, _, _, _, _, _, hsz0, hread, hwrite⟩
  rcases Nat.eq_zero_or_pos size with h0 | hpos
  · exact ⟨0, (hsz0 h0).2.2.2.2.2.1⟩
  · rcases b1 with hr | hw
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnin, _⟩ := hread ⟨hpos, hr⟩
      obtain ⟨_, a, _, ha, _⟩ := hnin
      exact ⟨a, ha⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwin, _⟩ := hwrite ⟨hpos, hw⟩
      obtain ⟨_, a, _, ha, _⟩ := hwin rfl
      exact ⟨a, ha⟩

/-- `GzWriteRest` when `avail_in` is set to 0 and `size`/`mode`/`in`/`next_in` are unchanged (`gz_reset`). -/
theorem _root_.Zlib.Proof.GzWriteRest.of_avail_zero {tags : TypeEnv} {m m' : Mem} {gz : BlockId}
    (h : GzWriteRest tags m gz)
    (hs : readNatField? tags m' (.ptr gz 0) "gz_state" "size" = readNatField? tags m (.ptr gz 0) "gz_state" "size")
    (hm : readIntField? tags m' (.ptr gz 0) "gz_state" "mode" = readIntField? tags m (.ptr gz 0) "gz_state" "mode")
    (hi : readField? tags m' (.ptr gz 0) "gz_state" "in" = readField? tags m (.ptr gz 0) "gz_state" "in")
    (hn : readField? tags m' (.ptr gz 136) "z_stream_s" "next_in" = readField? tags m (.ptr gz 136) "z_stream_s" "next_in")
    (ha' : readNatField? tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some 0)
    (ha : ∀ size, readNatField? tags m (.ptr gz 0) "gz_state" "size" = some size → 0 < size →
      ∃ a, readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a) :
    GzWriteRest tags m' gz := by
  intro size hsz hpos hmd inBid hin nextIn availIn hni hav
  rw [ha'] at hav; cases hav
  rw [hs] at hsz; rw [hm] at hmd; rw [hi] at hin; rw [hn] at hni
  obtain ⟨a, hav0⟩ := ha size hsz hpos
  rcases h size hsz hpos hmd inBid hin nextIn a hni hav0 with ⟨_, hl⟩ | ⟨o, hno, hle⟩
  · exact Or.inl ⟨rfl, hl⟩
  · exact Or.inl ⟨rfl, Or.inr ⟨o, by omega, hno⟩⟩

/-- `GzWriteRest` across an `OSLocalEffect` avoiding `mode`/`size`, `in`, `strm.next_in`, that leaves
`avail_in = 0` (`gz_reset`). -/
theorem gzWriteRest_of_osLocalEffect_availZero {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 56 ≤ r.2.1) ∧
      (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1))
    (ha' : readNatField? prog.tags m' (.ptr gzBid 136) "z_stream_s" "avail_in" = some 0)
    (ha : ∀ size, readNatField? prog.tags m (.ptr gzBid 0) "gz_state" "size" = some size → 0 < size →
      ∃ a, readNatField? prog.tags m (.ptr gzBid 136) "z_stream_s" "avail_in" = some a)
    (hs : GzWriteRest prog.tags m gzBid) : GzWriteRest prog.tags m' gzBid := by
  have hS := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hM := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).1; dsimp only; omega)
  have hI := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2.1; dsimp only; omega)
  have hN := readField?_strm_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2.2; dsimp only; omega)
  exact hs.of_avail_zero (by unfold readNatField?; rw [hS]) (by unfold readIntField?; rw [hM]) hI hN ha' ha

/-- `GzReadRest` survives an `OSLocalEffect` whose byte ranges on the `gz_state` block avoid `x.have`
(`[0, 4)`) and `skip` (`[112, 120)`). -/
theorem gzReadRest_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 0 ∨ 4 ≤ r.2.1) ∧ (r.2.2 ≤ 112 ∨ 120 ≤ r.2.1))
    (hs : GzReadRest prog.tags m gzBid) : GzReadRest prog.tags m' gzBid := by
  have hK := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (fun r hr hr1 => by have := (hdisj r hr hr1).2; dsimp only; omega)
  have hx0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have hH := readField?_eq_of_osLocalEffect_ranges (off := 0) heff hb hne hnf (fun _ => hstr_eq)
    (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide)
    (fun r hr hr1 => by rw [hx0, sizeofTy_int]; exact (hdisj r hr hr1).1)
  exact hs.of_reads (by unfold readIntField?; rw [hK]) (by unfold readNatField?; rw [hH])

/-- Both rest points across an `OSLocalEffect` avoiding all their fields. -/
theorem gzRest_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 56 ≤ r.2.1) ∧
      (r.2.2 ≤ 136 ∨ 148 ≤ r.2.1) ∧ (r.2.2 ≤ 0 ∨ 4 ≤ r.2.1) ∧ (r.2.2 ≤ 112 ∨ 120 ≤ r.2.1))
    (hs : GzRest prog.tags m gzBid) : GzRest prog.tags m' gzBid :=
  ⟨gzWriteRest_of_osLocalEffect h heff hb hne hnf hstr_eq
      (fun r hr hr1 => ⟨(hdisj r hr hr1).1, (hdisj r hr hr1).2.1, (hdisj r hr hr1).2.2.1⟩) hs.1,
   gzReadRest_of_osLocalEffect h heff hb hne hnf hstr_eq
      (fun r hr hr1 => ⟨(hdisj r hr hr1).2.2.2.1, (hdisj r hr hr1).2.2.2.2⟩) hs.2⟩

/-- `GzWriteRest` after an `OSLocalEffect` avoiding `mode` (`[24, 28)`) on a `GZ_READ` handle (vacuous). -/
theorem gzWriteRest_of_osLocalEffect_read {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gzBid : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gzBid = some blk) (hne : gzBid ≠ os.errnoBlk) (hnf : ¬ f gzBid)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hdisj : ∀ r ∈ mr, r.1 = gzBid → (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1))
    (hmd : readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "mode" = some 7247) :
    GzWriteRest prog.tags m' gzBid := by
  have hM := readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => hstr_eq)
    (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (fun r hr hr1 => by have := hdisj r hr hr1; dsimp only; omega)
  exact GzWriteRest.of_mode_read (by unfold readIntField? at hmd ⊢; rw [hM]; exact hmd)

theorem readVal_congr_block_gz (tags : TypeEnv) {m1 m2 : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} (heq : m1.blocks b = m2.blocks b) :
    Sem.readVal tags m1 b off ty = Sem.readVal tags m2 b off ty := by
  unfold Sem.readVal Mem.readBytes; simp only [heq]

theorem val_int_u64_inj {a b : BitVec 64} (h : Val.int .u64 a = Val.int .u64 b) : a = b := by cases h; rfl

/-! ## 4. `gz_intmax` (`vcFn` + `FrozenCallSpec`) -/

private def gzIntmaxAnn : AnnStmt := annotateCStmt {} gzlibTU_fn_gz_intmax.body

theorem gz_intmax_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      gzlibTU_fn_gz_intmax gzIntmaxAnn GzIntmaxPre GzIntmaxPost := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ rfl
  dsimp only [gzlibTU_fn_gz_intmax, gzIntmaxAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h; vc_unfold
  exact ⟨MemUnchanged.refl m, rfl, BitVec.ofInt 32 2147483647, rfl, by decide⟩

noncomputable def gz_intmaxSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      gzlibTU_fn_gz_intmax GzIntmaxPre GzIntmaxPost :=
  FrozenCallSpec.of_vcFn_ro (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    gzlibTU_fn_gz_intmax gzIntmaxAnn GzIntmaxPre
    (fun _ ret => ∃ u : BitVec 32, ret = .int .u32 u ∧ u.toNat > 0)
    h.prog_fns_gz_intmax (erase_annotateCStmt {} _) (fun _ hp => by cases hp) (Or.inl rfl) (fun _ h => h)
    (gz_intmax_vcFn h userExt)

/-! ## 5. `gz_error` (`GzErrorCorePost`, `vcFn`, `gz_errorCoreSpec`, `gz_errorSpec`) -/

/-- Weakened precondition for internal `gz_errorCoreSpec`: when `msgBid? = none ∧ curErr = -4`,
`gz_error` only compares `state->msg != NULL` and never dereferences it. -/
def GzErrorCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (statePtr : Val) (errVal : BitVec 32) (msgArg : Val)
    (gzBid pathBid : BlockId) (msgBid? : Option BlockId),
    args = [statePtr, .int .i32 errVal, msgArg] ∧
    statePtr = .ptr gzBid 0 ∧
    HeapRwBlock m gzBid 248 8 ∧
    HeapBlocksFreshFromLib m0 os0 (gzBid :: pathBid :: msgBid?.toList) ∧
    readField? prog.tags m statePtr "gz_state" "path" = some (.ptr pathBid 0) ∧
    (∃ pblk, m.blocks pathBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      ∃ plen, m.strlenAt pathBid 0 = some plen) ∧
    (∃ curErr : Int, readIntField? prog.tags m statePtr "gz_state" "err" = some curErr ∧
      match msgBid? with
      | none => readField? prog.tags m statePtr "gz_state" "msg" = some .null ∨
          (curErr = -4 ∧ ∃ mpb mpo, readField? prog.tags m statePtr "gz_state" "msg" = some (.ptr mpb mpo))
      | some mb => curErr ≠ -4 ∧ readField? prog.tags m statePtr "gz_state" "msg" = some (.ptr mb 0) ∧
          ∃ mblk, m.blocks mb = some mblk ∧ mblk.kind = .heap ∧ mblk.perm = .rw ∧
            ∃ mlen, m.strlenAt mb 0 = some mlen) ∧
    pathBid ≠ gzBid ∧
    (∀ mb, msgBid? = some mb → mb ≠ gzBid ∧ mb ≠ pathBid) ∧
    OptCString m msgArg ∧
    DisjointFrom msgArg (fun b => b = gzBid ∨ b = pathBid ∨ msgBid? = some b ∨ b = os.errnoBlk)

theorem GzErrorPre.toCore {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hpre : GzErrorPre prog gEnv m0 os0 m os args) :
    GzErrorCorePre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, st, ev, ma, gzB, pB, mb?, hargs, hst, hgz, hfr, hpf, hpb, ⟨ce, hce, hmsg⟩, h1, h2, h3, h4⟩
  refine ⟨hlib, st, ev, ma, gzB, pB, mb?, hargs, hst, hgz, hfr, hpf, hpb, ⟨ce, hce, ?_⟩, h1, h2, h3,
    fun b hb hbad => h4 b hb (hbad.imp id (Or.imp id (Or.imp id Or.inl)))⟩
  cases mb? with
  | none =>
    exact hmsg.imp id fun ⟨hm4, mp, hmp, ⟨mpb, mpo, _, hmp_eq, _⟩⟩ => ⟨hm4, mpb, mpo, hmp_eq ▸ hmp⟩
  | some _ => exact hmsg

/-- Tight byte-range postcondition for `gz_error` carrying `OSLocalEffect` on `[(gzBid, 120, 136)]`
plus exact `msgBid?` identification and pure-OS (`errnoBlk`-preserving) guarantees when `msgArg = .null`. -/
def GzErrorCorePost (prog : Prog) (_gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧
  ∃ (statePtr : Val) (errVal : BitVec 32) (msgArg : Val) (gzBid pathBid : BlockId)
    (msgBid? msgBid'? : Option BlockId),
    args = [statePtr, .int .i32 errVal, msgArg] ∧
    statePtr = .ptr gzBid 0 ∧
    readField? prog.tags m statePtr "gz_state" "path" = some (.ptr pathBid 0) ∧
    OSLocalEffect m m' os os [(gzBid, 120, 136)] (fun _ => False)
      (fun b => msgBid'? = some b) (fun b => msgBid? = some b) ∧
    (msgArg = .null → msgBid'? = none ∧ m'.blocks os.errnoBlk = m.blocks os.errnoBlk) ∧
    (msgBid? = none →
      readField? prog.tags m (.ptr gzBid 0) "gz_state" "msg" = some .null ∨
      readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "err" = some (-4)) ∧
    (∀ mb, msgBid? = some mb →
      readField? prog.tags m (.ptr gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧
      (∃ e : Int, readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "err" = some e ∧ e ≠ -4) ∧
      m'.blocks mb = none) ∧
    (match msgBid'? with
     | none => True
     | some mb' =>
       (m.blocks mb').isNone = true ∧ (m0.blocks mb').isNone = true ∧
       mb' ≠ os0.errnoBlk ∧ mb' ≠ gzBid ∧ mb' ≠ pathBid ∧
       (∀ mb, msgBid? = some mb → mb' ≠ mb) ∧
       ∃ mblk', m'.blocks mb' = some mblk' ∧ mblk'.kind = .heap ∧ mblk'.perm = .rw ∧
         ∃ mlen', m'.strlenAt mb' 0 = some mlen') ∧
    (∃ e' : Int, readIntField? prog.tags m' statePtr "gz_state" "err" = some e' ∧
      (msgBid'?.isSome = true → e' = errVal.toInt ∧ e' ≠ -4) ∧
      (msgBid'? = none → e' = errVal.toInt ∨ e' = -4) ∧
      (msgArg = .null → e' = errVal.toInt) ∧
      match msgBid'? with
      | none => readField? prog.tags m' statePtr "gz_state" "msg" = some .null
      | some mb' => readField? prog.tags m' statePtr "gz_state" "msg" = some (.ptr mb' 0))

private def gzErrorAnn : AnnStmt := annotateCStmt {} gzlibTU_fn_gz_error.body

private theorem gz_error_strLit_fmt_ok {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid) (base : UInt64) :
    let m' := allocAt m bid hle ("%s%s%s".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("%s%s%s".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
    Libc.printfFmtOk m' bid 0 := by
  refine allocAt_strLit_printfFmtOk hle base "%s%s%s" (by decide) ?_ (by decide)
  intro i hi; have hi6 : i < 6 := hi
  match i, hi6 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide | _ + 6, hlt => omega

private theorem gz_error_len_add3 {plen mlen : Nat}
    (hplen : plen + 1 < ptrDiffLimit) (hmlen : mlen + 1 < ptrDiffLimit) :
    ((BitVec.ofNat 64 plen) + (BitVec.ofNat 64 mlen) + (BitVec.ofInt 64 3)).toNat = plen + mlen + 3 ∧
    3 ≤ plen + mlen + 3 := by
  rw [ptrDiffLimit_val] at hplen hmlen
  have hlt : plen + mlen + 3 < 2 ^ 64 := by omega
  have h1 : (BitVec.ofNat 64 plen + BitVec.ofNat 64 mlen + BitVec.ofInt 64 3) = BitVec.ofNat 64 (plen + mlen + 3) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  exact ⟨by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], by omega⟩

private theorem gz_err_sub_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {pathBid : BlockId}
    {v : FieldVals} (hs : StructAt tags m b 0 gzStateSchema true v)
    (hp : v "path" = some (.ptr pathBid 0)) (hm : v "msg" = some .null) :
    StructAt tags m b 0 gzStateSchema true
      ((FieldVals.empty.set "path" (.ptr pathBid 0)).set "msg" .null) :=
  hs.sub_vals fun k val hv => by
    dsimp only [FieldVals.set, FieldVals.empty] at hv
    by_cases h1 : k = "msg"
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hv; exact hv ▸ hm
    · by_cases h2 : k = "path"
      · subst h2; simp only [beq_iff_eq, h1, ↓reduceIte, beq_self_eq_true] at hv; exact hv ▸ hp
      · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at hv; cases hv

set_option maxHeartbeats 600000 in
theorem gz_error_core_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gzlibLibcSpecEnv h userExt) gzlibTU_fn_gz_error gzErrorAnn
      (GzErrorCorePre prog gEnv m0 os0) (GzErrorCorePost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, _, errVal, msgArg, gzBid, pathBid, msgBid?, rfl, rfl, hgz_blk, hfresh, hpath_f,
    ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨curErr, hcurErr_f, hmsg_match⟩, hpath_ne_gz, hmb_ne, hopt_msg, hmsg_disj⟩
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨gzBlk0, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ := hgz_blk
  have hgz_ne_err : gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gzBid (by simp)).2
  have hpath_ne_err : pathBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh pathBid (by simp)).2
  have hmb_ne_err : ∀ mb, msgBid? = some mb → mb ≠ os.errnoBlk := fun mb hmb => by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [hmb])).2
  obtain ⟨hle31, hlt31, hcurErr_rv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hcurErr_f
  have hcur_toInt : (BitVec.ofInt 32 curErr).toInt = curErr := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsat0 : StructAt prog.tags m gzBid 0 gzStateSchema true ((FieldVals.empty.set "path" (.ptr pathBid 0)).set "err" (.int .i32 (BitVec.ofInt 32 curErr))) :=
    ((gzState_to_structAt_empty h ⟨gzBlk0, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩ hpath_f).withField (by gz_schema_field_tac : gzStateSchema.field? "path" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hpath_f)).withField (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) hcurErr_rv
  have hmb_none_info : msgBid? = none → readField? prog.tags m (.ptr gzBid 0) "gz_state" "msg" = some .null ∨ readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "err" = some (-4) := fun hn => by
    rw [hn] at hmsg_match; exact hmsg_match.imp id fun ⟨heq, _⟩ => heq ▸ hcurErr_f
  have hmb_pre_info : ∀ mb, msgBid? = some mb → readField? prog.tags m (.ptr gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧ ∃ e : Int, readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "err" = some e ∧ e ≠ -4 := fun mb hmb => by
    rw [hmb] at hmsg_match; exact ⟨hmsg_match.2.1, curErr, hcurErr_f, hmsg_match.1⟩
  have hplen_lt : plen + 1 < ptrDiffLimit := by obtain ⟨_, hpb0, _, _, hlt⟩ := strlenAt_spec hplen_m; rw [hpb_m] at hpb0; cases hpb0; have := pblk.sizeLt; omega
  dsimp only [gzlibTU_fn_gz_error, gzErrorAnn, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h; rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  let regs0 : RegEnv := [("msg", msgArg, .ptr (.const_ (.int .i8))), ("err", .int .i32 errVal, .int .i32), ("state", .ptr gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy))]
  let J1 : SymState → Prop := fun s1 => s1.regs = regs0 ∧ s1.stack = [] ∧ s1.os = os ∧
    OSLocalEffect m s1.mem os os [(gzBid, 120, 136)] (fun _ => False) (fun _ => False) (fun b => msgBid? = some b) ∧
    s1.mem.blocks os.errnoBlk = m.blocks os.errnoBlk ∧ (∀ mb, msgBid? = some mb → s1.mem.blocks mb = none) ∧
    StructAt prog.tags s1.mem gzBid 0 gzStateSchema true ((FieldVals.empty.set "path" (.ptr pathBid 0)).set "msg" .null)
  apply vcStmtListGen_split1 J1
  · cases hmb_eq : msgBid? with
    | none =>
      rw [hmb_eq] at hmsg_match
      rcases hmsg_match with hnull_f | ⟨hcur_m4, mpb, mpo, hmp_f⟩
      · have hsat_a := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "msg" = some _) (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hnull_f)
        gz_steps h; gz_read h, hsat_a, "msg"; gz_steps h
        exact ⟨rfl, rfl, rfl, OSLocalEffect.congr_freed (fun _ => by simp [hmb_eq]) ((OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)),
          rfl, (fun _ hm => by rw [hmb_eq] at hm; cases hm), gz_err_sub_vals hsat_a (by vc_field_vals_tac) (by vc_field_vals_tac)⟩
      · have hsat_b := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "msg" = some _) (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hmp_f)
        gz_steps h; gz_read h, hsat_b, "msg"; gz_steps h; gz_read h, hsat_b, "err"; gz_steps h; refine vcBinary_i32_ne ?_
        have hne4_f : decide ((BitVec.ofInt 32 curErr).toInt ≠ (BitVec.ofInt 32 (-4)).toInt) = false := by
          have h2 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
          rw [hcur_toInt, h2, hcur_m4]; decide
        simp only [hne4_f, Bool.false_eq_true, ↓reduceIte]; gz_steps h; gz_write_discard h, hsat_b, "msg"; gz_steps h
        refine ⟨Or.inl rfl, fun m1 _ hsat1 hmut1 => ?_⟩; gz_steps h
        exact ⟨rfl, rfl, rfl, OSLocalEffect.congr_freed (fun _ => by simp [hmb_eq])
          (OSLocalEffect.step_range_in ((OSLocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)) hmut1 (by simp [hgz_m]) (by change 120 ≤ 0 + 128; omega) (by change 0 + 128 + 8 ≤ 136; omega)),
          hmut1.2.1 os.errnoBlk hgz_ne_err.symm, (fun _ hm => by rw [hmb_eq] at hm; cases hm), gz_err_sub_vals hsat1 (by vc_field_vals_tac) (by vc_field_vals_tac)⟩
    | some mb =>
      rw [hmb_eq] at hmsg_match; obtain ⟨hcur_ne4, hmsg_f, mblk, hmb_m, hmb_k, _, _, _⟩ := hmsg_match
      have hmb_ne_gz : mb ≠ gzBid := (hmb_ne mb hmb_eq).1; have hmb_ne_e : mb ≠ os.errnoBlk := hmb_ne_err mb hmb_eq
      have hsat_c := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "msg" = some _) (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hmsg_f)
      gz_steps h; gz_read h, hsat_c, "msg"; gz_steps h; gz_read h, hsat_c, "err"; gz_steps h; refine vcBinary_i32_ne ?_
      have hne4_t : decide ((BitVec.ofInt 32 curErr).toInt ≠ (BitVec.ofInt 32 (-4)).toInt) = true := by
        have h2 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
        rw [hcur_toInt, h2, decide_eq_true_eq]; exact hcur_ne4
      simp only [hne4_t, ↓reduceIte]; gz_steps h
      rw [h.base.gEnv_lookup_none "free" (by decide), h.base.prog_tags_eq, enumConst_none_of_not_mem (by decide), h.prog_fnProtos_free]
      dsimp only [gzlibLibcSpecEnv, Option.map_some, freeSpec, CallSpec.toCallContract]; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      gz_read h, hsat_c, "msg"; gz_steps h; refine ⟨Or.inr ⟨mb, rfl, mblk, hmb_m, hmb_k⟩, ?_⟩
      rintro rv m1 os1 ⟨rfl, hos1, hle1, _, hptr1⟩; subst os1; obtain ⟨hmb_none1, hother1⟩ := hptr1 mb rfl
      have heff_fr : OSLocalEffect m m1 os os [(gzBid, 120, 136)] (fun _ => False) (fun _ => False) (fun b => some mb = some b) :=
        (OSLocalEffect.congr_freed (fun x => by simp [eq_comm]) (OSLocalEffect.of_free_heap hle1 hmb_m hmb_k hmb_none1 hother1)).mono
          (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)
      have hsat_c1 := hsat_c.of_blocks_eq (hother1 gzBid hmb_ne_gz.symm)
      gz_steps h; gz_write_discard h, hsat_c1, "msg"; gz_steps h
      refine ⟨Or.inl rfl, fun m2 _ hsat2 hmut2 => ?_⟩; gz_steps h
      exact ⟨rfl, rfl, rfl, OSLocalEffect.congr_freed (fun _ => by simp [hmb_eq])
        (OSLocalEffect.step_range_in heff_fr hmut2 (by rw [hother1 gzBid hmb_ne_gz.symm, hgz_m]; rfl) (by change 120 ≤ 0 + 128; omega) (by change 0 + 128 + 8 ≤ 136; omega)),
        (hmut2.2.1 os.errnoBlk hgz_ne_err.symm).trans (hother1 os.errnoBlk hmb_ne_e.symm),
        (fun mb0 hmb0 => by rw [hmb_eq] at hmb0; cases hmb0; exact (hmut2.2.1 mb hmb_ne_gz).trans hmb_none1),
        gz_err_sub_vals hsat2 (by vc_field_vals_tac) (by vc_field_vals_tac)⟩
  · rintro ⟨r1, stk1, m1, os1⟩ ⟨hregs1, hstk1, hos1, heff1, herr_eq1, hfreed1, hsat1⟩
    dsimp only at hregs1 hstk1 hos1 heff1 herr_eq1 hfreed1 hsat1; subst r1 stk1 os1; dsimp only [regs0]
    gz_steps h; gz_write_discard h, hsat1, "err"; gz_steps h
    refine ⟨⟨errVal, ofIntCast_i32_self errVal⟩, fun m2 _ hsat2 hmut2 => ?_⟩; rw [ofIntCast_i32_self] at hsat2
    have heff2 := OSLocalEffect.step_range_in heff1 hmut2 (Option.isSome_iff_exists.mpr hsat1.blk_some) (by change 120 ≤ 0 + 120; omega) (by change 0 + 120 + 4 ≤ 136; omega)
    have herr_eq2 : m2.blocks os.errnoBlk = m.blocks os.errnoBlk := (hmut2.2.1 os.errnoBlk hgz_ne_err.symm).trans herr_eq1
    have hfreed2 : ∀ mb, msgBid? = some mb → m2.blocks mb = none := fun mb hmb => (hmut2.2.1 mb (hmb_ne mb hmb).1).trans (hfreed1 mb hmb)
    gz_steps h
    rcases hopt_msg with rfl | ⟨msgB, msgOff, mlen, rfl, hmlen_m⟩
    · gz_steps h
      exact ⟨rfl, rfl, .ptr gzBid 0, errVal, .null, gzBid, pathBid, msgBid?, none, rfl, rfl, hpath_f,
        heff2.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => False.elim h), (fun _ => ⟨rfl, herr_eq2⟩), hmb_none_info,
        (fun mb hmb => ⟨(hmb_pre_info mb hmb).1, (hmb_pre_info mb hmb).2, hfreed2 mb hmb⟩), trivial,
        ⟨errVal.toInt, hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, (fun h => by cases h), (fun _ => Or.inl rfl), (fun _ => rfl), hsat2.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac)⟩⟩
    · gz_steps h; refine vcBinary_i32_eq ?_
      by_cases herr_m4 : errVal.toInt = -4
      · have heq4_t : decide (errVal.toInt = (BitVec.ofInt 32 (-4)).toInt) = true := by
          have h2 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
          rw [h2, decide_eq_true_eq]; exact herr_m4
        simp only [heq4_t, ↓reduceIte]; gz_steps h
        exact ⟨rfl, rfl, .ptr gzBid 0, errVal, .ptr msgB msgOff, gzBid, pathBid, msgBid?, none, rfl, rfl, hpath_f,
          heff2.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => False.elim h), (fun h => by cases h), hmb_none_info,
          (fun mb hmb => ⟨(hmb_pre_info mb hmb).1, (hmb_pre_info mb hmb).2, hfreed2 mb hmb⟩), trivial,
          ⟨errVal.toInt, hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, (fun h => by cases h), (fun _ => Or.inl rfl), (fun h => by cases h), hsat2.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac)⟩⟩
      · have herr_cond : decide (errVal.toInt = (BitVec.ofInt 32 (-4)).toInt) = false := by
          have h2 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
          rw [h2, decide_eq_false_iff_not]; exact herr_m4
        simp only [herr_cond, Bool.false_eq_true, ↓reduceIte]; gz_steps h
        have hpb_eq2 : m2.blocks pathBid = m.blocks pathBid :=
          heff2.2.2.2.2.1 pathBid (by simp [hpb_m]) (by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hpath_ne_gz hrb.symm) id (fun hmb => (hmb_ne pathBid hmb).2 rfl) hpath_ne_err (fun _ => rfl)
        have hplen2 : m2.strlenAt pathBid 0 = some plen := by rwa [strlenAt_of_blocks_eq hpb_eq2]
        obtain ⟨msgBlk, hmsgB_m, _, _, hmlen_lt_blk⟩ := strlenAt_spec hmlen_m
        have hmlen_lt : mlen + 1 < ptrDiffLimit := by have := msgBlk.sizeLt; omega
        have hmsgB_ne : msgB ≠ gzBid ∧ msgB ≠ pathBid ∧ (∀ mb, msgBid? = some mb → msgB ≠ mb) ∧ msgB ≠ os.errnoBlk :=
          let hd := hmsg_disj msgB rfl; ⟨fun h => hd (Or.inl h), fun h => hd (Or.inr (Or.inl h)), fun mb hmb h => hd (Or.inr (Or.inr (Or.inl (h ▸ hmb)))), fun h => hd (Or.inr (Or.inr (Or.inr h)))⟩
        have hmsgB_eq2 : m2.blocks msgB = m.blocks msgB :=
          heff2.2.2.2.2.1 msgB (by simp [hmsgB_m]) (by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hmsgB_ne.1 hrb.symm) id (fun hmb => hmsgB_ne.2.2.1 msgB hmb rfl) hmsgB_ne.2.2.2 (fun _ => rfl)
        have hmlen2 : m2.strlenAt msgB msgOff = some mlen := by rwa [strlenAt_of_blocks_eq hmsgB_eq2]
        rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "msg" = some _)]; dsimp only
        rw [h.base.gEnv_lookup_none "malloc" (by decide), h.base.prog_tags_eq, enumConst_none_of_not_mem (by decide), ← h.base.prog_tags_eq, h.prog_fnProtos_malloc]
        gz_steps h; unfold vcVarCont
        rw [h.base.gEnv_lookup_none "strlen" (by decide), h.base.prog_tags_eq, enumConst_none_of_not_mem (by decide), ← h.base.prog_tags_eq, h.prog_fnProtos_strlen]
        dsimp only [SpecEnv.toContracts, gzlibLibcSpecEnv, Option.map_some, strlenSpec, CallSpec.toCallContract]; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        gz_read h, hsat2, "path"; gz_steps h; refine ⟨⟨pathBid, 0, plen, rfl, hplen2⟩, ?_⟩
        rintro rv_p m3 os3 ⟨hmu3, hos3, _, _, hargs_p, _, hret_p⟩; subst os3; cases hargs_p; have := hret_p plen hplen2; subst this
        have heff3 := OSLocalEffect.step_roExt_same heff2 hmu3.roExt; have hsat3 := hsat2.of_blocks_eq (hmu3.2 gzBid)
        have hmlen3 : m3.strlenAt msgB msgOff = some mlen := by rwa [strlenAt_of_blocks_eq (hmu3.2 msgB)]
        gz_steps h; refine ⟨rfl, rfl, rfl, rfl, ?_⟩; gz_steps h; refine ⟨⟨msgB, msgOff, mlen, rfl, hmlen3⟩, ?_⟩
        rintro rv_m m4 os4 ⟨hmu4, hos4, _, _, hargs_m, _, hret_m⟩; subst os4; cases hargs_m; have := hret_m mlen hmlen3; subst this
        have heff4 := OSLocalEffect.step_roExt_same heff3 hmu4.roExt; have hsat4 := hsat3.of_blocks_eq (hmu4.2 gzBid)
        have hplen4 : m4.strlenAt pathBid 0 = some plen := by rwa [strlenAt_of_blocks_eq ((hmu4.2 pathBid).trans (hmu3.2 pathBid))]
        have hmlen4 : m4.strlenAt msgB msgOff = some mlen := by rwa [strlenAt_of_blocks_eq (hmu4.2 msgB)]
        let needBv : BitVec 64 := BitVec.ofNat 64 plen + BitVec.ofNat 64 mlen + BitVec.ofInt 64 3
        obtain ⟨hneed_nat, hneed_ge3⟩ := gz_error_len_add3 hplen_lt hmlen_lt
        refine vcBinary_u64_add (vcBinary_u64_add_lit (by decide) ?_); gz_steps h
        refine ⟨⟨needBv, by dsimp only [Sem.ofIntCast, IntKind.signed, IntKind.bits]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl⟩, ?_⟩
        rintro rv_mal m5 os5 ⟨hos5, hle5, hmal_res⟩; subst os5
        rcases hmal_res with ⟨rfl, hblks5⟩ | ⟨nBv, mb', mblk', hargs_mal, rfl, hn_lt, hge5, hlt5, hnone5, hsome5, hsz5, hal5, hperm5, hkind5, _, hother5⟩
        · have heff5 := OSLocalEffect.step_roExt_same heff4 (MemUnchanged.roExt ⟨hle5, hblks5⟩); have hsat5 := hsat4.of_blocks_eq (hblks5 gzBid)
          refine vcCast_ptr_null ?_; gz_write_direct hsat5, "msg"; refine vcCast_ptr_null ?_; refine ⟨Or.inl rfl, fun m6 _ hsat6 hmut6 => ?_⟩
          have heff6 := OSLocalEffect.step_range_in heff5 hmut6 (Option.isSome_iff_exists.mpr hsat5.blk_some) (by change 120 ≤ 0 + 128; omega) (by change 0 + 128 + 8 ≤ 136; omega)
          gz_steps h; refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) (by decide) ?_
          refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_; gz_write_direct hsat6, "err"; refine vcCast_i32 ?_
          refine ⟨⟨BitVec.ofInt 32 (-4), rfl⟩, fun m7 _ hsat7 hmut7 => ?_⟩
          have heff7 := OSLocalEffect.step_range_in heff6 hmut7 (Option.isSome_iff_exists.mpr hsat6.blk_some) (by change 120 ≤ 0 + 120; omega) (by change 0 + 120 + 4 ≤ 136; omega)
          refine vcStmtListGen_return_none rfl ?_; dsimp only
          exact ⟨rfl, rfl, .ptr gzBid 0, errVal, .ptr msgB msgOff, gzBid, pathBid, msgBid?, none, rfl, rfl, hpath_f,
            heff7.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => False.elim h), (fun h => by cases h), hmb_none_info,
            (fun mb hmb => ⟨(hmb_pre_info mb hmb).1, (hmb_pre_info mb hmb).2, ((hmut7.2.1 mb (hmb_ne mb hmb).1).trans (hmut6.2.1 mb (hmb_ne mb hmb).1)).trans ((hblks5 mb).trans ((hmu4.2 mb).trans ((hmu3.2 mb).trans (hfreed2 mb hmb))))⟩), trivial,
            ⟨-4, hsat7.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), (fun h => by cases h), (fun _ => Or.inr rfl), (fun h => by cases h), hsat7.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac)⟩⟩
        · have hn_eq : nBv = needBv := by
            dsimp only [Sem.ofIntCast, IntKind.signed, IntKind.bits] at hargs_mal
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hargs_mal
            exact (val_int_u64_inj (List.cons.inj hargs_mal).1).symm
          subst hn_eq
          have hmb'_ge_m : m.nextBlock ≤ mb' := Nat.le_trans heff4.1 hge5
          have hmb'_none_m : m.blocks mb' = none := m.fresh mb' hmb'_ge_m
          have hmb'_ne_gz : mb' ≠ gzBid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hgz_m) hmb'_ge_m)
          have hmb'_ne_path : mb' ≠ pathBid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hpb_m) hmb'_ge_m)
          have hmb'_ne_msgB : mb' ≠ msgB := Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hmsgB_m) hmb'_ge_m)
          have hmb'_ne_err : mb' ≠ os.errnoBlk := Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hlib.2.2.errnoValid.choose_spec.1) hmb'_ge_m)
          have hmb'_ne_err0 : mb' ≠ os0.errnoBlk := by rwa [← hlib.2.2.errnoBlkEq]
          have hmb'_none_m0 : (m0.blocks mb').isNone = true := by
            cases hm0b : m0.blocks mb' with | none => rfl | some _ => exfalso; have heq := hlib.2.2.roGlobals mb' (by simp [hm0b]) hmb'_ne_err0; rw [hmb'_none_m, hm0b] at heq; cases heq
          have hmb'_ne_old : ∀ mb, msgBid? = some mb → mb' ≠ mb := fun mb hmb => by rw [hmb] at hmsg_match; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hmsg_match.2.2.choose_spec.1) hmb'_ge_m)
          have heff5 : OSLocalEffect m m5 os os [(gzBid, 120, 136)] (fun _ => False) (fun b => some mb' = some b) (fun b => msgBid? = some b) :=
            (OSLocalEffect.step_malloc_ok heff4 hle5 hge5 hlt5 hnone5 hsome5 hperm5 hkind5 hother5).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ hx => hx.elim False.elim (fun heq => heq ▸ rfl))
          have hsat5 := hsat4.of_blocks_eq (hother5 gzBid hmb'_ne_gz.symm)
          refine vcCast_ptr_ptr ?_; gz_write_direct hsat5, "msg"; refine vcCast_ptr_ptr ?_; refine ⟨Or.inr ⟨mb', 0, rfl⟩, fun m6 _ hsat6 hmut6 => ?_⟩
          have heff6 := OSLocalEffect.step_range_in heff5 hmut6 (Option.isSome_iff_exists.mpr hsat5.blk_some) (by change 120 ≤ 0 + 128; omega) (by change 0 + 128 + 8 ≤ 136; omega)
          have hplen6 : m6.strlenAt pathBid 0 = some plen := by rwa [strlenAt_of_blocks_eq ((hmut6.2.1 pathBid hpath_ne_gz).trans (hother5 pathBid hmb'_ne_path.symm))]
          have hmlen6 : m6.strlenAt msgB msgOff = some mlen := by rwa [strlenAt_of_blocks_eq ((hmut6.2.1 msgB hmsgB_ne.1).trans (hother5 msgB hmb'_ne_msgB.symm))]
          have hmb'_m6 : m6.blocks mb' = some mblk' := (hmut6.2.1 mb' hmb'_ne_gz).trans hsome5
          gz_steps h; refine vcVarCont_none_fnProto h rfl (by decide) (by decide) h.prog_fnProtos_snprintf ?_
          dsimp only [SpecEnv.toContracts, gzlibLibcSpecEnv, Option.map_some, snprintfSpec, CallSpec.toCallContract]; refine ⟨rfl, rfl, rfl, rfl, vcCallArgs_cons_mk.mpr ?_⟩
          gz_read h, hsat6, "msg"; gz_steps h; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_strlen ?_
          dsimp only [SpecEnv.toContracts, gzlibLibcSpecEnv, Option.map_some, strlenSpec, CallSpec.toCallContract]; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          gz_read h, hsat6, "path"; gz_steps h; refine ⟨⟨pathBid, 0, plen, rfl, hplen6⟩, ?_⟩
          rintro rv_p2 m7 os7 ⟨hmu7, hos7, _, _, hargs_p2, _, hret_p2⟩; subst os7; cases hargs_p2; have := hret_p2 plen hplen6; subst this
          have heff7 := OSLocalEffect.step_roExt_same heff6 hmu7.roExt; have hsat7 := hsat6.of_blocks_eq (hmu7.2 gzBid)
          have hmlen7 : m7.strlenAt msgB msgOff = some mlen := by rwa [strlenAt_of_blocks_eq (hmu7.2 msgB)]
          gz_steps h; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_strlen ?_; refine ⟨rfl, rfl, rfl, rfl, ?_⟩; gz_steps h; refine ⟨⟨msgB, msgOff, mlen, rfl, hmlen7⟩, ?_⟩
          rintro rv_m2 m8 os8 ⟨hmu8, hos8, _, _, hargs_m2, _, hret_m2⟩; subst os8; cases hargs_m2; have := hret_m2 mlen hmlen7; subst this
          have heff8 := OSLocalEffect.step_roExt_same heff7 hmu8.roExt; have hsat8 := hsat7.of_blocks_eq (hmu8.2 gzBid)
          have hmb'_m8 : m8.blocks mb' = some mblk' := (hmu8.2 mb').trans ((hmu7.2 mb').trans hmb'_m6)
          refine vcBinary_u64_add (vcBinary_u64_add_lit (by decide) ?_); gz_steps h; refine ⟨by decide, fun fmtBid hle_fmt baseFmt => ?_⟩
          let m9 := allocAt m8 fmtBid hle_fmt ("%s%s%s".utf8ByteSize + 1) 1 .ro .global baseFmt (fun i => .byte (("%s%s%s".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
          have hro9 := allocAt_strLit_roExt hle_fmt baseFmt "%s%s%s" (by decide)
          have heff9 := OSLocalEffect.step_roExt_same heff8 hro9; have hsat9 := hsat8.of_roExt hro9
          have hmb'_m9 : m9.blocks mb' = some mblk' := (hro9.2.1 mb' (lt_nextBlock_of_some hmb'_m8)).trans hmb'_m8
          gz_steps h; gz_read h, hsat9, "path"; gz_steps h; refine ⟨by decide, fun sepBid hle_sep baseSep => ?_⟩
          let m10 := allocAt m9 sepBid hle_sep (": ".utf8ByteSize + 1) 1 .ro .global baseSep (fun i => .byte ((": ".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
          have hro10 := allocAt_strLit_roExt hle_sep baseSep ": " (by decide)
          have heff10 := OSLocalEffect.step_roExt_same heff9 hro10; have hsat10 := hsat9.of_roExt hro10
          have hfmt10 : Libc.printfFmtOk m10 fmtBid 0 := printfFmtOk_of_blocks_eq (hro10.2.1 fmtBid (Nat.lt_succ_self fmtBid)) (gz_error_strLit_fmt_ok hle_fmt baseFmt)
          have hmb'_m10 : m10.blocks mb' = some mblk' := (hro10.2.1 mb' (lt_nextBlock_of_some hmb'_m9)).trans hmb'_m9
          have hlib10 : LibGlobalsOk prog gEnv m0 os0 m10 os := OSLocalEffect.to_libGlobalsOk hlib heff10 (fun b hm0b _ => ⟨
            by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb; have hn0 := (hfresh gzBid (by simp)).1; cases hm0 : m0.blocks gzBid <;> simp [hm0] at hm0b hn0,
            id, fun hmb => by have hn0 := (hfresh b (by simp [hmb])).1; cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => rfl⟩) (fun _ => rfl)
          have hwr10 : Libc.validWritableRange m10 mb' 0 needBv.toNat = true := validWritableRange_iff.mpr ⟨mblk', hmb'_m10, hperm5, inBounds_iff.mpr ⟨by decide, by change 0 + needBv.toNat ≤ mblk'.size; omega⟩⟩
          gz_steps h
          refine ⟨⟨LibGlobalsOk.validErrno hlib10, .ptr mb' 0, needBv, fmtBid, 0, [.ptr pathBid 0, .ptr sepBid 0, .ptr msgB msgOff],
            by dsimp only [Sem.ofIntCast, IntKind.signed, IntKind.bits]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl,
            (fun h => by cases h), hfmt10, Or.inr ⟨mb', 0, rfl, hwr10⟩⟩, ?_⟩
          rintro rv_sn m11 os11 ⟨hle11, hos11, buf_sn, sz_sn, fb_sn, fo_sn, va_sn, ret_sn, hargs_sn, rfl, hbody_sn⟩; subst os11
          have hargs_sn' : [Val.ptr mb' 0, Val.int .u64 needBv, Val.ptr fmtBid 0, Val.ptr pathBid 0, Val.ptr sepBid 0, Val.ptr msgB msgOff] = buf_sn :: Val.int .u64 sz_sn :: Val.ptr fb_sn fo_sn :: va_sn := by
            dsimp only [CallSpec.of_ext, List.length, List.drop, List.map, promoteVariadicArg, Sem.ofIntCast, IntKind.signed, IntKind.bits] at hargs_sn
            simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hargs_sn
          have hbuf_sn := (List.cons.inj hargs_sn').1; have hsz_eq : sz_sn = needBv := (val_int_u64_inj (List.cons.inj (List.cons.inj hargs_sn').2).1).symm; subst hsz_eq
          rcases hbody_sn with ⟨hzero, _⟩ | ⟨_, bb_sn, ob_sn, outBytes, hbuf_eq, _, _, hother11, herr_m11, _, hbb_wr11⟩
          · dsimp only [needBv] at hzero; omega
          · have hbuf_eq' : Val.ptr mb' 0 = Val.ptr bb_sn ob_sn := hbuf_sn.trans hbuf_eq; injection hbuf_eq' with hbb_eq hob_eq; subst hbb_eq hob_eq
            have heff11 := OSLocalEffect.step_fresh_block_mut heff10 hmb'_none_m (OSLocalEffect.of_snprintf_ok (bb := mb') (LibGlobalsOk.validErrno hlib10) (Option.isSome_iff_exists.mpr ⟨mblk', hmb'_m10⟩) hmb'_ne_err hle11 hother11 herr_m11 hbb_wr11)
            have hsat11 := hsat10.of_blocks_eq (hother11 gzBid hmb'_ne_gz.symm hgz_ne_err)
            obtain ⟨mblk'', hmb'_m11, hwa11, hslen11⟩ := hbb_wr11 hmb'_ne_err mblk' hmb'_m10
            obtain ⟨mlen', _, hmlen'⟩ := hslen11 (inBounds_iff.mpr ⟨by decide, by change 0 + needBv.toNat ≤ mblk'.size; omega⟩)
            unfold vcCast; dsimp only [vcPureCast?, CTy.isVoid, CTy.unqual, SymState.exitBlock, SymState.exitFn, List.length, List.take, List.drop, List.map]
            have hfs : m11.freeStack [] = m11 := by cases m11; simp [Mem.freeStack]
            rw [hfs, hfs]
            exact ⟨rfl, rfl, .ptr gzBid 0, errVal, .ptr msgB msgOff, gzBid, pathBid, msgBid?, some mb', rfl, rfl, hpath_f, heff11, (fun h => by cases h), hmb_none_info,
              (fun mb hmb => ⟨(hmb_pre_info mb hmb).1, (hmb_pre_info mb hmb).2, by
                have hmb_lt : mb < m.nextBlock := by rw [hmb] at hmsg_match; exact lt_nextBlock_of_some hmsg_match.2.2.choose_spec.1
                exact (hother11 mb (hmb'_ne_old mb hmb).symm (hmb_ne_err mb hmb)).trans ((hro10.2.1 mb (Nat.lt_of_lt_of_le hmb_lt heff9.1)).trans ((hro9.2.1 mb (Nat.lt_of_lt_of_le hmb_lt heff8.1)).trans ((hmu8.2 mb).trans ((hmu7.2 mb).trans ((hmut6.2.1 mb (hmb_ne mb hmb).1).trans ((hother5 mb (hmb'_ne_old mb hmb).symm).trans ((hmu4.2 mb).trans ((hmu3.2 mb).trans (hfreed2 mb hmb)))))))))⟩),
              ⟨by simp [hmb'_none_m], hmb'_none_m0, hmb'_ne_err0, hmb'_ne_gz, hmb'_ne_path, hmb'_ne_old, mblk'', hmb'_m11, hwa11.metaEq.2.2.2.1.trans hkind5, hwa11.metaEq.2.2.1.trans hperm5, mlen', hmlen'⟩,
              ⟨errVal.toInt, hsat11.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl, (fun _ => ⟨rfl, herr_m4⟩), (fun h => by cases h), (fun h => by cases h), hsat11.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac)⟩⟩

private theorem gz_error_core_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : GzErrorCorePre prog gEnv m0 os0 m_clean os args) : GzErrorCorePre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, _, errVal, msgArg, gzBid, pathBid, msgBid?, rfl, rfl, hgz, hfresh, hpath, ⟨pblk, hpb, hpk, hpp, plen, hplen⟩, ⟨curErr, herr, hmsg⟩, hne1, hne2, hopt, hdisj⟩
  have hga := hslot.agree gzBid (hslot.not_mem_of_some hgz.choose_spec.1); have hpa := hslot.agree pathBid (hslot.not_mem_of_some hpb)
  refine ⟨hslot.libGlobalsOk hlib, .ptr gzBid 0, errVal, msgArg, gzBid, pathBid, msgBid?, rfl, rfl, ⟨hgz.choose, hga.trans hgz.choose_spec.1, hgz.choose_spec.2⟩, hfresh,
    by rwa [readField?_congr_block prog.tags hga], ⟨pblk, hpa.trans hpb, hpk, hpp, plen, by rwa [strlenAt_of_blocks_eq hpa]⟩,
    ⟨curErr, by rwa [readIntField?_congr_block prog.tags hga], ?_⟩, hne1, hne2, ?_, hdisj⟩
  · cases msgBid? with
    | none => exact hmsg.imp (fun h => by rwa [readField?_congr_block prog.tags hga]) (fun ⟨h1, b, o, h2⟩ => ⟨h1, b, o, by rwa [readField?_congr_block prog.tags hga]⟩)
    | some mb => obtain ⟨h1, h2, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg; have hma := hslot.agree mb (hslot.not_mem_of_some hmb)
                 exact ⟨h1, by rwa [readField?_congr_block prog.tags hga], mblk, hma.trans hmb, hmk, hmp, ml, by rwa [strlenAt_of_blocks_eq hma]⟩
  · exact hopt.imp id fun ⟨mb, mo, ml, heq, hsl⟩ => ⟨mb, mo, ml, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree mb (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩

private theorem gz_error_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : GzErrorPre prog gEnv m0 os0 m_clean os args) : GzErrorPre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, _, errVal, msgArg, gzBid, pathBid, msgBid?, rfl, rfl, hgz, hfresh, hpath, ⟨pblk, hpb, hpk, hpp, plen, hplen⟩, ⟨curErr, herr, hmsg⟩, hne1, hne2, hopt, hdisj⟩
  have hga := hslot.agree gzBid (hslot.not_mem_of_some hgz.choose_spec.1); have hpa := hslot.agree pathBid (hslot.not_mem_of_some hpb)
  refine ⟨hslot.libGlobalsOk hlib, .ptr gzBid 0, errVal, msgArg, gzBid, pathBid, msgBid?, rfl, rfl, ⟨hgz.choose, hga.trans hgz.choose_spec.1, hgz.choose_spec.2⟩, hfresh,
    by rwa [readField?_congr_block prog.tags hga], ⟨pblk, hpa.trans hpb, hpk, hpp, plen, by rwa [strlenAt_of_blocks_eq hpa]⟩,
    ⟨curErr, by rwa [readIntField?_congr_block prog.tags hga], ?_⟩, hne1, hne2, ?_, hdisj⟩
  · cases msgBid? with
    | none => exact hmsg.imp (fun h => by rwa [readField?_congr_block prog.tags hga]) (fun ⟨hm4, mp, hmp, ⟨mb0, mo0, ml0, heq, hsl0⟩⟩ => ⟨hm4, mp, by rwa [readField?_congr_block prog.tags hga], mb0, mo0, ml0, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree mb0 (hslot.not_mem_of_some (strlenAt_spec hsl0).choose_spec.1))]⟩)
    | some mb => obtain ⟨h1, h2, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg; have hma := hslot.agree mb (hslot.not_mem_of_some hmb)
                 exact ⟨h1, by rwa [readField?_congr_block prog.tags hga], mblk, hma.trans hmb, hmk, hmp, ml, by rwa [strlenAt_of_blocks_eq hma]⟩
  · exact hopt.imp id fun ⟨mb, mo, ml, heq, hsl⟩ => ⟨mb, mo, ml, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree mb (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩

noncomputable def gz_errorCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gz_error (GzErrorCorePre prog gEnv m0 os0) (GzErrorCorePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (gzlibLibcSpecEnv h userExt) gzlibTU_fn_gz_error gzErrorAnn (GzErrorCorePre prog gEnv m0 os0) (GzErrorCorePost prog gEnv m0 os0)
    h.prog_fns_gz_error (erase_annotateCStmt {} _) (fun p hp => by simp only [gzlibTU_fn_gz_error, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩) (fun hp => hp.1)
    (fun hslot hp hpo => by
      rcases hpo with ⟨_, rfl, _, _, _, gzBid, _, msgBid?, msgBid'?, hargs, rfl, _, heff, _⟩; rcases hp with ⟨_, _, _, _, gzBid0, _, _, hargs0, hst0, hgz0, _⟩
      rw [hargs] at hargs0; cases hargs0; cases hst0; have hgz_not := hslot.not_mem_of_some hgz0.choose_spec.1
      exact ⟨[(gzBid, 120, 136)], fun _ => False, fun b => msgBid'? = some b, fun b => msgBid? = some b, heff, rfl,
        fun x hx => ⟨by rintro ⟨r, hr, hrx⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrx; exact hgz_not (hrx ▸ hx), id⟩⟩)
    (fun hle hblks ⟨hret, hos, st, ev, ma, gzB, pB, mb?, mb'?, hargs, hst, hpf, heff, hnull, hmn, hfr, hmb', herr⟩ => by
      refine ⟨hret, hos, st, ev, ma, gzB, pB, mb?, mb'?, hargs, hst, hpf, heff.post_ext hle hblks,
        fun h => let ⟨h1, h2⟩ := hnull h; ⟨h1, (hblks _).trans h2⟩, hmn, fun mb hm => let ⟨h1, h2, h3⟩ := hfr mb hm; ⟨h1, h2, (hblks mb).trans h3⟩, ?_, ?_⟩
      · cases mb'? with | none => trivial | some mb' => obtain ⟨h1, h2, h3, h4, h5, h6, blk', hb', hk', hp', ml', hsl'⟩ := hmb'; exact ⟨h1, h2, h3, h4, h5, h6, blk', (hblks mb').trans hb', hk', hp', ml', by rwa [strlenAt_of_blocks_eq (hblks mb')]⟩
      · obtain ⟨e', he', hs1, hs2, hs3, hms⟩ := herr; refine ⟨e', by rw [hst] at he' ⊢; rwa [readIntField?_congr_block prog.tags (hblks gzB)], hs1, hs2, hs3, ?_⟩
        cases mb'? <;> (rw [hst] at hms ⊢; rwa [readField?_congr_block prog.tags (hblks gzB)]))
    gz_error_core_pre_mono
    (fun {m_clean m m_after os os' args rv bs} hslot _ hp hpo => by
      rcases hpo with ⟨rfl, rfl, _, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl, hpf, heff, hnull, hmn, hfr, hmb', herr⟩
      rcases hp with ⟨hlib, _, _, _, gzBid0, _, _, hargs0, hst0, hgz0, _⟩; rw [hargs] at hargs0; cases hargs0; cases hst0
      have hgz_not : gzBid ∉ bs := hslot.not_mem_of_some hgz0.choose_spec.1; have herr_not : os'.errnoBlk ∉ bs := hslot.not_mem_of_some hlib.2.2.errnoValid.choose_spec.1
      have hheff_drop := heff.post_drop_no_stack_freed hslot
      refine ⟨rfl, rfl, .ptr gzBid 0, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl,
        by rwa [readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at hpf, hheff_drop,
        fun hma => let ⟨h1, h2⟩ := hnull hma; ⟨h1, (dropBlks_blocks_not_mem _ _ herr_not).trans (h2.trans (hslot.agree _ herr_not))⟩,
        fun hn => (hmn hn).imp (fun h => by rwa [readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at h) (fun h => by rwa [readIntField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at h),
        (fun mb hmb => let ⟨h1, ⟨e, he, hne4⟩, h3⟩ := hfr mb hmb; ⟨by rwa [readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at h1, ⟨e, by rwa [readIntField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at he, hne4⟩, if hm : mb ∈ bs then dropBlks_blocks_mem _ _ hm else (dropBlks_blocks_not_mem _ _ hm).trans h3⟩), ?_, ?_⟩
      · cases msgBid'? with
        | none => trivial
        | some mb' =>
          obtain ⟨hn_m, hn_m0, hne_e, hne_g, hne_p, hne_o, mblk', hb', hk', hp', ml', hsl'⟩ := hmb'
          have hmb'_not : mb' ∉ bs := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hslot.lt_next mb' hm) (heff.2.2.2.2.2.2.2.2.2 mb' mblk' (Option.isNone_iff_eq_none.mp hn_m) hb').1)
          exact ⟨by rw [← hslot.agree mb' hmb'_not]; exact hn_m, hn_m0, hne_e, hne_g, hne_p, hne_o, mblk', (dropBlks_blocks_not_mem _ _ hmb'_not).trans hb', hk', hp', ml', by rwa [strlenAt_of_blocks_eq (dropBlks_blocks_not_mem _ _ hmb'_not)]⟩
      · obtain ⟨e', he', hs1, hs2, hs3, hms⟩ := herr
        refine ⟨e', by rwa [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)], hs1, hs2, hs3, ?_⟩
        cases msgBid'? <;> rwa [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)])
    (gz_error_core_vcFn h userExt)

theorem gz_errorCorePost_to_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (hpre : GzErrorPre prog gEnv m0 os0 m os args)
    (hcore : GzErrorCorePost prog gEnv m0 os0 m os args rv m' os') : FrozenGzErrorPost prog gEnv m0 os0 m os args rv m' os' := by
  rcases hcore with ⟨rfl, hos_eq, _, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl, hpath_f, heff, _, _, hfr, hmb', herr⟩; subst os'
  rcases hpre with ⟨hlib, _, _, _, gzBid0, pathBid0, msgBid0?, hargs0, hst0, ⟨gzBlk, hgz_m, hgz_k, _⟩, hfresh, hpath0, _, ⟨curErr0, hcur0, hmsg0⟩, _, hmb_ne0, _, _⟩
  rw [hargs] at hargs0; cases hargs0; cases hst0; rw [hpath_f] at hpath0; cases hpath0
  have hmsg_sub : ∀ mb, msgBid? = some mb → msgBid0? = some mb := fun mb hmb => by
    obtain ⟨hmf, ⟨e, he, hne4⟩, _⟩ := hfr mb hmb
    cases h0 : msgBid0? with
    | none => rw [h0] at hmsg0; exact False.elim (hmsg0.elim (fun hn => by rw [hmf] at hn; cases hn) (fun ⟨hc4, _⟩ => by rw [he] at hcur0; cases hcur0; exact hne4 hc4))
    | some mb0 => rw [h0] at hmsg0; have hm0 := hmsg0.2.1; rw [hmf] at hm0; cases hm0; rfl
  have hgz_ne_err : gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gzBid (by simp)).2
  have hgz_nf : ¬ (msgBid? = some gzBid) := fun hmb => (hmb_ne0 gzBid (hmsg_sub gzBid hmb)).1 rfl
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := OSLocalEffect.to_libGlobalsOk hlib heff (fun b hm0b _ => ⟨
    by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb; have hn0 := (hfresh gzBid (by simp)).1; cases hm0 : m0.blocks gzBid <;> simp [hm0] at hm0b hn0,
    id, fun hmb => by have hn0 := (hfresh b (by simp [hmsg_sub b hmb])).1; cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => rfl⟩) (fun _ => rfl)
  have hstk' := OSLocalEffect.to_stackPostPreserved_lib hlib heff rfl
    (fun b blk hb hk => ⟨(by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb; rw [hgz_m] at hb; cases hb; rw [hgz_k] at hk; cases hk), id⟩)
  have hfp := OSLocalEffect.to_framePreserved heff
    (fun b _ hna => ⟨(by rintro ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl hrb.symm)), id, fun h => hna (Or.inr (Or.inl h)), fun h => hna (Or.inr (Or.inr (Or.inr h))), fun _ => rfl⟩)
    (fun b _ hna h => hna (Or.inr (Or.inr (Or.inl h))))
  refine ⟨⟨rfl, hlib', rfl, rfl, hstk', rfl, .ptr gzBid 0, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl, hpath_f, fun mb hmb => (hfr mb hmb).2.2, hmb',
    let ⟨e', he', hs1, hs2, _, hms⟩ := herr; ⟨e', he', hs1, hs2, hms⟩, ?_, ?_, ?_, hfp, OSLocalEffect.to_noHeapLeak heff (fun _ h => h)⟩,
    gzBid, msgBid?, msgBid'?, by rw [hargs]; rfl, OSLocalEffect.ranges_to_block1 (fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]) heff, fun mb hmb => ⟨(hfr mb hmb).1, (hfr mb hmb).2.1⟩, ?_⟩
  · intro fld hnot; unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "gz_state") fld with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p; obtain ⟨fd, hmem, rfl, rfl, rfl⟩ := gzStateSchemaComplete_of_init h fld foff fty hfl
      have hsz := ((gzStateLayoutOK_of_init h).fieldSizesAligns fd hmem).1; have hlt := ((gzStateLayoutOK_of_init h).fieldMeta hmem).2.1
      have h0 : 0 ≤ (Int64.ofInt fd.off).toInt := by rw [int64_ofInt_toInt (by omega) (by dsimp only [gzStateSchema] at hlt; omega)]; omega
      have hne_err : fd.name ≠ "err" := fun heq => hnot (by simp [heq]); have hne_msg : fd.name ≠ "msg" := fun heq => hnot (by simp [heq])
      simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      refine readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) h0 fun r hr _ => ?_
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [hsz]
      dsimp only [gzStateSchema] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact False.elim (hne_err rfl) | exact False.elim (hne_msg rfl) | exact Or.inl (by decide) | exact Or.inr (by decide)
  · intro fld hmem; unfold readField?; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_int]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_ptr]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_pos, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [← sizeofTy_unqual]; change _ + sizeofTy _ (.int .i64) ≤ _; rw [sizeofTy_int]; decide))
  · intro off ty hge hlt; have ho : (Int64.ofInt off).toInt = off := int64_ofInt_toInt (by omega) hlt
    exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by omega) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (by dsimp only; omega))
  · cases msgBid'? with | none => trivial | some _ => exact ⟨hmb'.1, hmb'.2.1, hmb'.2.2.1⟩

noncomputable def gz_errorSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gz_error (GzErrorPre prog gEnv m0 os0) (FrozenGzErrorPost prog gEnv m0 os0) :=
  let core := gz_errorCoreSpec h userExt
  { spec := {
      sym := core.spec.sym, paramTys := core.spec.paramTys, retTy := core.spec.retTy, variadic := core.spec.variadic
      pre := GzErrorPre prog gEnv m0 os0, post := FrozenGzErrorPost prog gEnv m0 os0
      pre_mono := fun bs hle hnone hagree hlt hstk => gz_error_pre_mono ⟨hle, hnone, hagree, hlt, hstk⟩
      post_stack := post_stack_of_preserve fun hpo => ⟨hpo.1.2.2.2.2.1.1, fun b blk hb hk => (hpo.1.2.2.2.2.1.2 b blk hb hk).1 id⟩
      post_drop := fun {m_clean m m_after os os' args rv} bs hle hnone hagree hlt hstk hpre hpo => by
        have hslot : StackSlotExt bs m_clean m := ⟨hle, hnone, hagree, hlt, hstk⟩
        rcases hpo with ⟨⟨rfl, hlib', hos_e, hos_s, hstk', hos_r, _, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl, hpf, hfr_n, hmb', herr, hother_gz, hother_f, hother_off, hfp, hnhl⟩, gzBid2, msgBid2?, msgBid2'?, hhd2, heff2, hfr2, hmb2'⟩
        rcases hpre with ⟨hlib0, _, _, _, gzBid0, _, _, hargs0, hst0, hgz0, _⟩; rw [hargs] at hargs0 hhd2; cases hargs0; cases hst0; cases hhd2
        have hgz_not : gzBid ∉ bs := hslot.not_mem_of_some hgz0.choose_spec.1
        have hheff_drop := heff2.post_drop_no_stack_freed hslot
        refine ⟨⟨rfl, hslot.drop_libGlobalsOk hlib0 hlib', hos_e, hos_s, hslot.drop_stackPostPreserved hstk', hos_r, .ptr gzBid 0, errVal, msgArg, gzBid, pathBid, msgBid?, msgBid'?, hargs, rfl,
          by rwa [readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at hpf,
          (fun mb hmb => if hm : mb ∈ bs then dropBlks_blocks_mem _ _ hm else (dropBlks_blocks_not_mem _ _ hm).trans (hfr_n mb hmb)), ?_, ?_,
          fun fld hn => by rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not), hother_gz fld hn, readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)],
          fun fld hm => by rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not), hother_f fld hm, readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)],
          fun off ty hge hlt' => by rw [readVal_congr_block_gz prog.tags (dropBlks_blocks_not_mem _ _ hgz_not), hother_off off ty hge hlt', readVal_congr_block_gz prog.tags (hslot.agree gzBid hgz_not)],
          hslot.drop_framePreserved hfp, hslot.drop_noHeapLeak hnhl⟩, gzBid, msgBid2?, msgBid2'?, by rw [hargs]; rfl, hheff_drop,
          fun mb hmb => let ⟨h1, e, h2, h3⟩ := hfr2 mb hmb; ⟨by rwa [readField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at h1, e, by rwa [readIntField?_congr_block prog.tags (hslot.agree gzBid hgz_not)] at h2, h3⟩, ?_⟩
        · cases msgBid'? with
          | none => trivial
          | some mb' =>
            obtain ⟨hn_m, hn_m0, hne_e, hne_g, hne_p, hne_o, mblk', hb', hk', hp', ml', hsl'⟩ := hmb'
            have hmb'_not : mb' ∉ bs := fun hm => by obtain ⟨_, hs, _⟩ := hslot.is_stack mb' hm; rw [hs] at hn_m; cases hn_m
            exact ⟨by rw [← hslot.agree mb' hmb'_not]; exact hn_m, hn_m0, hne_e, hne_g, hne_p, hne_o, mblk', (dropBlks_blocks_not_mem _ _ hmb'_not).trans hb', hk', hp', ml', by rwa [strlenAt_of_blocks_eq (dropBlks_blocks_not_mem _ _ hmb'_not)]⟩
        · obtain ⟨e', he', hs1, hs2, hms⟩ := herr; refine ⟨e', by rwa [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)], hs1, hs2, ?_⟩
          cases msgBid'? <;> rwa [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)]
        · cases msgBid2'? with
          | none => trivial
          | some mb' => obtain ⟨hn_m, hn_m0, hne_e⟩ := hmb2'; have hmb'_not : mb' ∉ bs := fun hm => by obtain ⟨_, hs, _⟩ := hslot.is_stack mb' hm; rw [hs] at hn_m; cases hn_m
                        exact ⟨by rw [← hslot.agree mb' hmb'_not]; exact hn_m, hn_m0, hne_e⟩
      sound := fun hs hf hp hc hpre hcont => core.spec.sound hs hf hp hc (by rw [core.pre_eq]; exact GzErrorPre.toCore hpre) (fun rv m' os' hpo => hcont rv m' os' (gz_errorCorePost_to_frozen h hpre (by rw [← core.post_eq]; exact hpo)))
      sound_safe := fun hs hf hp hc hpre hcont => core.spec.sound_safe hs hf hp hc (by rw [core.pre_eq]; exact GzErrorPre.toCore hpre) (fun rv m' os' hpo => hcont rv m' os' (gz_errorCorePost_to_frozen h hpre (by rw [← core.post_eq]; exact hpo))) }
    sym_eq := core.sym_eq, paramTys_eq := core.paramTys_eq, retTy_eq := core.retTy_eq, variadic_eq := core.variadic_eq, pre_eq := rfl, post_eq := rfl }

theorem coerceCallArgs_gz_error_ok_null {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gzBid : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gzBid 0, stateTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] =
      some [.ptr gzBid 0, .int .i32 0, .null] := by
  rw [(gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq]
  dsimp only [gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum, Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gw_msg_owned_not_clear {gw : GzWitness} (hnd : gw.ownedList.Nodup) {b : BlockId} (hmb : gw.msg? = some b) :
    b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := none } : GzWitness).ownedList :=
  ⟨by simp [GzWitness.ownedList, hmb], fun hm' => by
    simp only [GzWitness.ownedList, hmb, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append] at hnd hm'
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, h4⟩ := List.nodup_cons.mp h2; have ⟨h5, _⟩ := List.nodup_cons.mp h4
    simp only [List.mem_cons] at hm'; rcases hm' with rfl | rfl | hrest
    · exact h1 (by simp)
    · exact h3 (by simp)
    · exact h5 hrest⟩

/-- Clearing the message drops exactly its allocation from the handle's owned blocks. -/
theorem gz_msg_eq_iff_dropped {gw : GzWitness} (distinct : gw.ownedList.Nodup) (b : BlockId) :
    gw.msg? = some b ↔ b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := none } : GzWitness).ownedList := by
  refine ⟨gw_msg_owned_not_clear distinct, ?_⟩
  intro ⟨wasOwned, dropped⟩
  simp only [GzWitness.ownedList, List.mem_append, List.mem_cons, Option.mem_toList,
    Option.toList_none, List.not_mem_nil] at wasOwned dropped
  grind

/-! ## 6. `ZlibInv` Gz Combinators -/

/-- Replacing a gzip handle's witness preserves all previously owned blocks that remain live.
The read and write step relations mark exactly the blocks dropped by the handle as freed. -/
theorem owned_after_gz_step {streams}
    {before after : List GzWitness} {old new : GzWitness} {m m' : Mem} {os os' : OSState}
    {ranges : List (BlockId × Nat × Nat)} {changed allocated : BlockId → Prop}
    (effect : OSLocalEffect m m' os os' ranges changed allocated
      (fun b => b ∈ old.ownedList ∧ b ∉ new.ownedList))
    {b : BlockId} (wasOwned : b ∈ allOwnedList streams (before ++ old :: after)) :
    m'.blocks b = none ∨ b ∈ allOwnedList streams (before ++ new :: after) := by
  simp only [allOwnedList, List.flatMap_append, List.flatMap_cons, List.mem_append] at wasOwned ⊢
  rcases wasOwned with stream | earlier | handle | later
  · exact Or.inr (Or.inl stream)
  · exact Or.inr (Or.inr (Or.inl earlier))
  · by_cases retained : b ∈ new.ownedList
    · exact Or.inr (Or.inr (Or.inr (Or.inl retained)))
    · obtain ⟨_, _, _, freed⟩ := effect.2.2.2.2.2.2.2.1 b ⟨handle, retained⟩
      exact Or.inl freed
  · exact Or.inr (Or.inr (Or.inr (Or.inr later)))

theorem _root_.Zlib.Proof.LibGlobalsOk.fresh_not_m0 {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) {b : BlockId} (hnone : m.blocks b = none) :
    (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
  have hne : b ≠ os0.errnoBlk := fun heq => by
    subst heq; obtain ⟨_, heblk, _⟩ := hlib.2.2.errnoValid; rw [hlib.2.2.errnoBlkEq] at heblk; rw [hnone] at heblk; cases heblk
  refine ⟨?_, hne⟩
  cases hm0 : m0.blocks b with
  | none => rfl
  | some blk => exfalso; have hs := hlib.2.2.roGlobals b (by simp [hm0]) hne; rw [hnone, hm0] at hs; cases hs

theorem _root_.Zlib.Proof.StreamStateInv.blk_active_ne_errno {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    {p : (BlockId × Int64) × StreamWit} (hss : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) :
    (m.blocks p.1.1).isSome = true ∧ p.1.1 ≠ os.errnoBlk := by
  have hst_f := hss.state_eq
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" = some (56, .ptr (.structTy "internal_state")) := by
    rw [hinv.toAllProps.base.prog_tags_eq]; exact fieldLayout_z_stream_s_state
  unfold readField? Sem.readVal at hst_f
  simp only [hfl, bind, Option.bind, CTy.unqual, CTy.intKind?] at hst_f
  cases hpb : m.blocks p.1.1 with
  | none => simp [hpb] at hst_f
  | some blk =>
    refine ⟨rfl, fun heq => ?_⟩
    obtain ⟨eblk, heblk, hesz, _, _, _⟩ := hinv.toBaseInv.errnoValid; rw [heq, heblk] at hpb; cases hpb
    have hrb : ∀ o : Int64, m.readBytes os.errnoBlk o 8 = none := fun o => by
      unfold Mem.readBytes; rw [heblk]; dsimp only [bind, Option.bind]
      have hinb : Mem.inBounds blk o 8 = false := by
        unfold Mem.inBounds; rw [hesz]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hinb]; rfl
    rw [heq, heblk] at hst_f
    simp only [hrb, guard, pure, Pure.pure, failure, Alternative.failure] at hst_f
    split at hst_f <;> cases hst_f

theorem _root_.Zlib.Proof.ZlibInv.roG_of_osLocalEffect {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet} {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hnt : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → ¬ TouchesBlock mr b ∧ ¬ mb b) :
    ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
  intro b blk hmb hbk hbp
  have hne_err : b ≠ os.errnoBlk := fun heq => by
    subst heq; obtain ⟨_, he, _, _, hep, _⟩ := hinv.toBaseInv.errnoValid; rw [hmb] at he; cases he; rw [hbp] at hep; cases hep
  have hnf : ¬ freed b := fun hf => by
    obtain ⟨_, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hmb] at hfb; cases hfb; rw [hbk] at hfk; cases hfk
  obtain ⟨h1, h2⟩ := hnt b blk hmb hbk hbp
  exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hmb]) h1 h2 hnf hne_err (fun _ => hstr_eq)

theorem _root_.Zlib.Proof.ZlibInv.os_ro {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet} (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk) : ZlibInv prog gEnv m0 os0 v owned m' os' := by
  have hc := hinv; rcases hinv with ⟨hbase, _, _, _, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, _⟩
  have hroG := hc.roG_of_osLocalEffect heff hstr_eq (fun b _ _ _ _ => ⟨touchesBlock_nil b, id⟩)
  have ⟨⟨hsw', hgz'⟩, hgzb'⟩ := LocalEffect_to_ZlibInv_untouched_others' heff
    (fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩)
    hgz hroG (fun _ => True) (fun _ => True)
    (fun p hp _ => ⟨⟨touchesBlock_nil p.1.1, id, id, (StreamStateInv.blk_active_ne_errno hc (hst p hp).1).2, fun _ => hstr_eq⟩,
      fun b hb => ⟨touchesBlock_nil b, id, id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_stream hp hb))).2.2, fun _ => hstr_eq⟩,
      fun ibw heq => ⟨id, fun _ => hstr_eq, (hst p hp).2.2 ibw heq⟩, (hst p hp).2.1⟩)
    (fun gw hg _ b hb => ⟨touchesBlock_nil b, id, id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_gz hg hb))).2.2, fun _ => hstr_eq⟩)
  exact OSLocalEffect_to_ZlibInv hc heff (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => hstr_eq⟩)
    streamWits gzWits hms hmg hnd_v hnd_all hown (fun p hp => hsw' p hp trivial) (fun gw hg => hgz' gw hg trivial)
    (fun gw hg => hc.gzSafe_of_blocks hmg hg (hgzb' gw hg trivial _ (by simp [GzWitness.ownedList])) hstr_eq)
    (fun gw hg => hc.gzRest_of_blocks hmg hg (hgzb' gw hg trivial _ (by simp [GzWitness.ownedList])))
    (noNewStreams (fun _ h => h)) (Or.inl ⟨touchesBlock_nil _, id⟩)

theorem _root_.Zlib.Proof.ZlibInv.add_gz {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet} {alloced : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (gw : GzWitness)
    (hfresh_m : ∀ b ∈ gw.ownedList, (m.blocks b).isNone = true) (hgz_new : GzStateInv prog.tags gEnv m' gw)
    (heff : OSLocalEffect m m' os os' [] (fun _ => False) alloced (fun _ => False))
    (halloc_sub : ∀ b, alloced b → b ∈ gw.ownedList) (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hsafe_new : GzStrmMsgSafe prog.tags m' os' gw.gzBid) (hrest_new : GzRest prog.tags m' gw.gzBid) :
    let owned' : BlockSet := fun b => owned b ∨ b ∈ gw.ownedList
    (∀ b, alloced b → owned' b) ∧ OwnershipStep m m' owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.addGz (.ptr gw.gzBid 0)) owned' m' os' := by
  have hc := hinv; rcases hinv with ⟨hbase, _, _, _, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, _⟩
  let owned' : BlockSet := fun b => owned b ∨ b ∈ gw.ownedList
  have hgw_disj : ∀ b ∈ gw.ownedList, ¬ owned b := fun b hb ho => by
    obtain ⟨⟨_, hmb, _⟩, _⟩ := hc.owned_heap_not_m0 ho; have hn := hfresh_m b hb; simp [hmb] at hn
  have hnd_all' : (allOwnedList streamWits (gw :: gzWits)).Nodup := by
    unfold allOwnedList at hnd_all ⊢; rw [List.flatMap_cons]
    have ⟨hns, hng, hdsg⟩ := List.nodup_append.mp hnd_all
    have h1 : (gw.ownedList ++ gzWits.flatMap GzWitness.ownedList).Nodup :=
      List.nodup_append.mpr ⟨hgz_new.1, hng, fun x hx1 y hy2 heq => by
        subst heq; exact hgw_disj x hx1 ((hown x).mpr (List.mem_append_right _ hy2))⟩
    exact List.nodup_append.mpr ⟨hns, h1, fun x hx1 y hy2 => (List.mem_append.mp hy2).elim
      (fun hg heq => by subst heq; exact hgw_disj x hg ((hown x).mpr (List.mem_append_left _ hx1)))
      (fun hz => hdsg x hx1 y hz)⟩
  have hown' : ∀ b, owned' b ↔ b ∈ allOwnedList streamWits (gw :: gzWits) := fun b => by
    simp only [owned', allOwnedList, List.flatMap_cons, List.mem_append]; rw [hown b]; simp only [allOwnedList, List.mem_append]
    exact ⟨fun h => h.elim (fun h1 => h1.imp id Or.inr) (fun h2 => Or.inr (Or.inl h2)),
      fun h => h.elim (Or.inl ∘ Or.inl) (fun h2 => h2.elim Or.inr (Or.inl ∘ Or.inr))⟩
  have hroG := hc.roG_of_osLocalEffect heff hstr_eq (fun b _ _ _ _ => ⟨touchesBlock_nil b, id⟩)
  have ⟨⟨hsw', hgz'⟩, hgzb'⟩ := LocalEffect_to_ZlibInv_untouched_others' (owned' := owned') heff
    (fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩)
    hgz hroG (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      have ⟨hp_some, hp_ne_err⟩ := StreamStateInv.blk_active_ne_errno hc (hst p hp).1
      have hp_not_gw : p.1.1 ∉ gw.ownedList := fun hm => by have hn := hfresh_m p.1.1 hm; cases h1 : m.blocks p.1.1 <;> simp [h1] at hp_some hn
      refine ⟨⟨touchesBlock_nil p.1.1, id, id, hp_ne_err, fun _ => hstr_eq⟩,
        fun b hb => ⟨touchesBlock_nil b, id, id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_stream hp hb))).2.2, fun _ => hstr_eq⟩,
        fun ibw heq => ⟨id, fun _ => hstr_eq, fun ho' => ho'.elim ((hst p hp).2.2 ibw heq) fun hmgw => by
          have hss := (hst p hp).1; rw [heq] at hss; rcases hss.2.2.2.2.2.1 with ⟨_, _, _, hpeq, hwb, _⟩; cases hpeq; have hn := hfresh_m ibw.winBid hmgw; simp [hwb] at hn⟩,
        fun ho' => ho'.elim (hst p hp).2.1 hp_not_gw⟩)
    (fun _ hg _ b hb => ⟨touchesBlock_nil b, id, id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_gz hg hb))).2.2, fun _ => hstr_eq⟩)
  exact ⟨fun b ha => Or.inr (halloc_sub b ha), ⟨fun b hb => hb.imp id (hfresh_m b), fun _ hb => Or.inr (Or.inl hb)⟩,
    OSLocalEffect_to_ZlibInv hc heff (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => hstr_eq⟩)
      streamWits (gw :: gzWits) hms (by simp [ClientView.addGz, PtrBlock, hmg]) hnd_v hnd_all' hown'
      (fun p hp => hsw' p hp trivial) (fun g hg => (List.mem_cons.mp hg).elim (fun r => r ▸ hgz_new) (fun ht => hgz' g ht trivial))
      (fun g hg => (List.mem_cons.mp hg).elim (fun r => r ▸ hsafe_new)
        (fun ht => hc.gzSafe_of_blocks hmg ht (hgzb' g ht trivial _ (by simp [GzWitness.ownedList])) hstr_eq))
      (fun g hg => (List.mem_cons.mp hg).elim (fun r => r ▸ hrest_new)
        (fun ht => hc.gzRest_of_blocks hmg ht (hgzb' g ht trivial _ (by simp [GzWitness.ownedList]))))
      (noNewStreams (fun _ h => h)) (Or.inl ⟨touchesBlock_nil _, id⟩)⟩

theorem _root_.Zlib.Proof.ZlibInv.update_gz {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet} {gb : BlockId} {freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gb ∈ v.gzFiles) (gw' : GzWitness)
    (hupd : ∀ gw, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw →
      gw'.gzBid = gw.gzBid ∧ (∀ b ∈ gw'.ownedList, b ∈ gw.ownedList) ∧ GzStateInv prog.tags gEnv m' gw' ∧
      (∀ b, freed b ↔ b ∈ gw.ownedList ∧ b ∉ gw'.ownedList))
    (heff : OSLocalEffect m m' os os' [] (fun b => b = gb) (fun _ => False) freed)
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hsafe : GzStrmMsgSafe prog.tags m os gb → GzStrmMsgSafe prog.tags m' os' gb)
    (hrest : GzRest prog.tags m gb → GzRest prog.tags m' gb) :
    ∃ owned' : BlockSet, (∀ b, owned' b → owned b) ∧ OwnershipStep m m' owned owned' ∧ ZlibInv prog gEnv m0 os0 v owned' m' os' := by
  have hc := hinv
  obtain ⟨streamWits, gzWits, gw, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hgw_mem, hgw_bid, hgw_inv, hgw_own, hfresh⟩ := hinv.lookup_gz hhas
  obtain ⟨hbid', hsub', hgz'_inv, hfreed⟩ := hupd gw hgw_bid hgw_inv
  have hfr_sub := fun b => (hfreed b).mp
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hgw_mem
  let gzWits' := l1 ++ gw' :: l2; let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits gzWits'
  have hown'_sub : ∀ b, owned' b → owned b := fun b hb => by
    rw [hown b]; simp only [owned', allOwnedList, gzWits', List.flatMap_append, List.flatMap_cons, List.mem_append] at hb ⊢
    rcases hb with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (hsub' b h3)))
    · exact Or.inr (Or.inr (Or.inr h4))
  have hdisj_gw : ∀ x ∈ gw.ownedList, x ∉ streamWits.flatMap (fun p => p.2.ownedList) ∧ x ∉ l1.flatMap GzWitness.ownedList ∧ x ∉ l2.flatMap GzWitness.ownedList := by
    intro x hx; unfold allOwnedList at hnd_all; rw [List.flatMap_append, List.flatMap_cons] at hnd_all
    have ⟨_, hng, hdsg⟩ := List.nodup_append.mp hnd_all; have ⟨_, hng2, hd12⟩ := List.nodup_append.mp hng; have ⟨_, _, hdg2⟩ := List.nodup_append.mp hng2
    exact ⟨fun hs => hdsg x hs x (List.mem_append_right _ (List.mem_append_left _ hx)) rfl,
      fun h1 => hd12 x h1 x (List.mem_append_left _ hx) rfl,
      fun h2 => hdg2 x hx x h2 rfl⟩
  have hnd_all' : (allOwnedList streamWits gzWits').Nodup := by
    unfold allOwnedList at hnd_all ⊢; simp only [gzWits', List.flatMap_append, List.flatMap_cons] at hnd_all ⊢
    have ⟨hns, hng, hdsg⟩ := List.nodup_append.mp hnd_all; have ⟨hn1, hng2, hd12⟩ := List.nodup_append.mp hng; have ⟨_, hn2, hdg2⟩ := List.nodup_append.mp hng2
    refine List.nodup_append.mpr ⟨hns, List.nodup_append.mpr ⟨hn1, List.nodup_append.mpr ⟨hgz'_inv.1, hn2, fun x h1 y h2 => hdg2 x (hsub' x h1) y h2⟩,
      fun x h1 y h2 => (List.mem_append.mp h2).elim (fun h => hd12 x h1 y (List.mem_append_left _ (hsub' y h))) (fun h => hd12 x h1 y (List.mem_append_right _ h))⟩,
      fun x h1 y h2 => (List.mem_append.mp h2).elim (fun h => hdsg x h1 y (List.mem_append_left _ h))
        (fun h => (List.mem_append.mp h).elim (fun h' => hdsg x h1 y (List.mem_append_right _ (List.mem_append_left _ (hsub' y h'))))
          (fun h' => hdsg x h1 y (List.mem_append_right _ (List.mem_append_right _ h'))))⟩
  have hmg' : gzWits'.map GzWitness.gzBid = v.gzFiles := by simp only [gzWits', List.map_append, List.map_cons, hbid']; simpa [List.map_append, List.map_cons] using hmg
  have hgb_mem : gb ∈ gw.ownedList := hgw_bid ▸ by simp [GzWitness.ownedList]
  have hroG := hc.roG_of_osLocalEffect heff hstr_eq (fun b blk hmb hbk _ => ⟨touchesBlock_nil b, fun heq => by
    subst b; obtain ⟨_, hhb, hhk, _⟩ := hgw_inv.owned_heap gb hgb_mem; rw [hmb] at hhb; cases hhb; rw [hbk] at hhk; cases hhk⟩)
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk → ¬ TouchesBlock [] b ∧ ¬ (b = gb) ∧ ¬ freed b ∧ (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :=
    fun b hm0b _ => ⟨touchesBlock_nil b,
      fun heq => by subst b; have hn0 := (hfresh gb hgb_mem).1; cases h0 : m0.blocks gb <;> simp [h0] at hm0b hn0,
      fun hf => by have hn0 := (hfresh b (hfr_sub b hf).1).1; cases h0 : m0.blocks b <;> simp [h0] at hm0b hn0, fun _ => hstr_eq⟩
  have hbase := hc.toBaseInv
  have ⟨⟨hsw', hgz_other'⟩, hgz_blk'⟩ := LocalEffect_to_ZlibInv_untouched_others' (owned' := owned') heff
    (fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩)
    hgz hroG (fun _ => True) (fun g => g ∈ l1 ∨ g ∈ l2)
    (fun p hp _ => ⟨⟨touchesBlock_nil p.1.1, fun heq => (hst p hp).2.1 (heq ▸ hgw_own gb hgb_mem),
        fun hf => (hst p hp).2.1 (hgw_own p.1.1 (hfr_sub p.1.1 hf).1), (StreamStateInv.blk_active_ne_errno hc (hst p hp).1).2, fun _ => hstr_eq⟩,
      fun b hb => ⟨touchesBlock_nil b, fun heq => (hdisj_gw gb hgb_mem).1 (heq ▸ List.mem_flatMap.mpr ⟨p, hp, hb⟩),
        fun hf => (hdisj_gw b (hfr_sub b hf).1).1 (List.mem_flatMap.mpr ⟨p, hp, hb⟩),
        by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_stream hp hb))).2.2, fun _ => hstr_eq⟩,
      fun ibw heq => ⟨fun hf => (hst p hp).2.2 ibw heq (hgw_own ibw.winBid (hfr_sub ibw.winBid hf).1), fun _ => hstr_eq, fun ho' => (hst p hp).2.2 ibw heq (hown'_sub ibw.winBid ho')⟩,
      fun ho' => (hst p hp).2.1 (hown'_sub p.1.1 ho')⟩)
    (fun g hg h12 b hb => ⟨touchesBlock_nil b,
      fun heq => h12.elim (fun h1 => (hdisj_gw gb hgb_mem).2.1 (heq ▸ List.mem_flatMap.mpr ⟨g, h1, hb⟩)) (fun h2 => (hdisj_gw gb hgb_mem).2.2 (heq ▸ List.mem_flatMap.mpr ⟨g, h2, hb⟩)),
      fun hf => h12.elim (fun h1 => (hdisj_gw b (hfr_sub b hf).1).2.1 (List.mem_flatMap.mpr ⟨g, h1, hb⟩)) (fun h2 => (hdisj_gw b (hfr_sub b hf).1).2.2 (List.mem_flatMap.mpr ⟨g, h2, hb⟩)),
      by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ((hown b).mpr (mem_allOwnedList_of_gz hg hb))).2.2, fun _ => hstr_eq⟩)
  exact ⟨owned', hown'_sub, ⟨fun b hb => Or.inl (hown'_sub b hb),
    fun b hb => owned_after_gz_step (heff.congr_freed hfreed) ((hown b).mp hb)⟩,
    OSLocalEffect_to_ZlibInv hc heff hm0 streamWits gzWits' hms hmg' hnd_v hnd_all' (fun _ => Iff.rfl) (fun p hp => hsw' p hp trivial)
      (fun g hg => by simp only [gzWits', List.mem_append, List.mem_cons] at hg; rcases hg with h1 | rfl | h2; exact hgz_other' g (by simp [h1]) (Or.inl h1); exact hgz'_inv; exact hgz_other' g (by simp [h2]) (Or.inr h2))
      (fun g hg => by
        simp only [gzWits', List.mem_append, List.mem_cons] at hg
        rcases hg with h1 | rfl | h2
        · exact hc.gzSafe_of_blocks hmg (by simp [h1]) (hgz_blk' g (by simp [h1]) (Or.inl h1) _ (by simp [GzWitness.ownedList])) hstr_eq
        · rw [hbid', hgw_bid]; exact hsafe (hc.gzMsgSafe gb hhas)
        · exact hc.gzSafe_of_blocks hmg (by simp [h2]) (hgz_blk' g (by simp [h2]) (Or.inr h2) _ (by simp [GzWitness.ownedList])) hstr_eq)
      (fun g hg => by
        simp only [gzWits', List.mem_append, List.mem_cons] at hg
        rcases hg with h1 | rfl | h2
        · exact hc.gzRest_of_blocks hmg (by simp [h1]) (hgz_blk' g (by simp [h1]) (Or.inl h1) _ (by simp [GzWitness.ownedList]))
        · rw [hbid', hgw_bid]; exact hrest (hc.gzRest gb hhas)
        · exact hc.gzRest_of_blocks hmg (by simp [h2]) (hgz_blk' g (by simp [h2]) (Or.inr h2) _ (by simp [GzWitness.ownedList])))
      (noNewStreams (fun _ h => h)) (Or.inl ⟨touchesBlock_nil _, fun h => hc.owned_ne_errno (hgw_own gb hgb_mem) h.symm⟩)⟩

theorem _root_.Zlib.Proof.ZlibInv.update_caller_cell {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet} {eb : BlockId} (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' [] (fun b => b = eb) (fun _ => False) (fun _ => False)) (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hrw : ∃ eblk, m.blocks eb = some eblk ∧ eblk.perm = .rw) (hnot_own : ¬ owned eb)
    (hnot_stream : ∀ key k, (key, k) ∈ v.streams → key.1 ≠ eb)
    (hne_err : eb ≠ os.errnoBlk) :
    ZlibInv prog gEnv m0 os0 v owned m' os' := by
  have hc := hinv; rcases hinv with ⟨hbase, _, hnon, _, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, _⟩
  obtain ⟨eblk, heb_m, heb_perm⟩ := hrw
  have hroG := hc.roG_of_osLocalEffect heff hstr_eq (fun b blk hmb _ hbp => ⟨touchesBlock_nil b, fun heq => by subst b; rw [heb_m] at hmb; cases hmb; rw [heb_perm] at hbp; cases hbp⟩)
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk → ¬ TouchesBlock [] b ∧ ¬ (b = eb) ∧ ¬ False ∧ (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := by
    intro b hm0b hne0; obtain ⟨m0blk, hm0blk⟩ := Option.isSome_iff_exists.mp hm0b
    have hro0 := (hnon b m0blk hm0blk hne0).1; have hmb0 := (hbase.roGlobals b hm0b hne0).trans hm0blk
    exact ⟨touchesBlock_nil b, (fun heq => by subst b; rw [heb_m] at hmb0; cases hmb0; rw [heb_perm] at hro0; cases hro0), id, fun _ => hstr_eq⟩
  refine OSLocalEffect_to_ZlibInv hc heff hm0 streamWits gzWits hms hmg hnd_v hnd_all hown ?_ ?_ ?_ ?_
    (noNewStreams (fun _ h => h)) (Or.inl ⟨touchesBlock_nil _, fun h => hne_err h.symm⟩)
  rotate_left 2
  · intro gw hg
    have hb_own := (hown gw.gzBid).mpr (mem_allOwnedList_of_gz hg (by simp [GzWitness.ownedList]))
    exact hc.gzSafe_untouched heff hstr_eq (by rw [← hmg]; exact List.mem_map_of_mem hg) (hgz gw hg)
      ⟨touchesBlock_nil _, fun heq => hnot_own (heq ▸ hb_own), id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 hb_own).2.2, fun _ => hstr_eq⟩
  · intro gw hg
    have hb_own := (hown gw.gzBid).mpr (mem_allOwnedList_of_gz hg (by simp [GzWitness.ownedList]))
    exact hc.gzRest_untouched heff (by rw [← hmg]; exact List.mem_map_of_mem hg) (hgz gw hg)
      ⟨touchesBlock_nil _, fun heq => hnot_own (heq ▸ hb_own), id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 hb_own).2.2, fun _ => hstr_eq⟩
  · intro p hp
    have ⟨hp_some, hp_ne_err⟩ := StreamStateInv.blk_active_ne_errno hc (hst p hp).1
    have hp_ne_eb : p.1.1 ≠ eb := hnot_stream p.1 p.2.kind (by rw [← hms]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hp_blk_eq := OSLocalEffect.blocks_eq_of_isSome heff hp_some (touchesBlock_nil p.1.1) hp_ne_eb id hp_ne_err (fun _ => hstr_eq)
    have hp_own_eq : ∀ y ∈ p.2.ownedList, m'.blocks y = m.blocks y := fun y hy => by
      obtain ⟨_, hyb, _, _⟩ := (hst p hp).1.owned_heap y hy; have hy_own := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hyb]) (touchesBlock_nil y) (fun heq => hnot_own (heq ▸ hy_own)) id (by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 hy_own).2.2) (fun _ => hstr_eq)
    refine ⟨?_, (hst p hp).2.1, (hst p hp).2.2⟩
    rcases p with ⟨psb, psw⟩
    cases psw with
    | deflate dw =>
      refine ⟨DeflateStateInv.congr_blocks hp_own_eq ⟨readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq⟩ (hst _ hp).1.1, ?_⟩
      obtain ⟨dt, hdt⟩ := (hst _ hp).1.2.1
      exact ⟨⟨dt, by rw [readIntField?_congr_block prog.tags hp_blk_eq]; exact hdt⟩,
        (hst _ hp).1.2.2.congr_block (hp_own_eq dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList]))⟩
    | inflate iw => exact InflateStateInv.congr_blocks rfl hp_own_eq ⟨readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq⟩ hroG (hst _ hp).1
    | inflateBack ibw =>
      have hp_inv := (hst (psb, .inflateBack ibw) hp).1; dsimp only [StreamStateInv, StreamWit.kind] at hp_inv ⊢
      have hwin_m' : Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) := by
        rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq, hwb, hwperm, hwinb⟩; cases hpeq
        by_cases hwe : ibw.winBid = os.errnoBlk
        · obtain ⟨eb2, heb2, hsz2, _, _, _⟩ := hbase.errnoValid; rw [hwe, heb2] at hwb; cases hwb
          have hlib' := OSLocalEffect.to_libGlobalsOk hc.toLibGlobalsOk heff hm0 (fun hs => False.elim ((hc.strerrorValid hs).2.2.1 rfl))
          obtain ⟨eb2', heb2', hsz2', _, hep2', _⟩ := hlib'.2.2.errnoValid; rw [heff.2.1] at heb2'
          exact ⟨ibw.winBid, ibw.winOff, eb2', rfl, hwe ▸ heb2', hep2', by simpa [Mem.inBounds, hsz2', hsz2] using hwinb⟩
        · by_cases htm : ibw.winBid = eb
          · obtain ⟨wblk', hwb', hmeta, _⟩ := heff.2.2.2.2.2.1 ibw.winBid wblk hwb hwe (Or.inr htm) id (fun _ => hstr_eq)
            exact ⟨ibw.winBid, ibw.winOff, wblk', rfl, hwb', hmeta.2.2.1.trans hwperm, by simpa [Mem.inBounds, hmeta.1] using hwinb⟩
          · exact ⟨ibw.winBid, ibw.winOff, wblk, rfl, (OSLocalEffect.blocks_eq_of_isSome heff (by simp [hwb]) (touchesBlock_nil _) htm id hwe (fun _ => hstr_eq)).trans hwb, hwperm, hwinb⟩
      exact InflateBackInv.congr_blocks (hp_own_eq ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])) hwin_m' ⟨readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq, readField?_congr_block prog.tags hp_blk_eq⟩ hp_inv
  · intro gw hg
    refine LocalEffect_to_ZlibInv_untouched_gz heff (hgz gw hg) (fun b hb => ?_) hroG
    have hb_own := (hown b).mpr (mem_allOwnedList_of_gz hg hb)
    exact ⟨touchesBlock_nil b, fun heq => hnot_own (heq ▸ hb_own), id, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 hb_own).2.2, fun _ => hstr_eq⟩

end Zlib.Proof.GzlibCore
