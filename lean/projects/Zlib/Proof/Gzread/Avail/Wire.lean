import Zlib.Proof.Gzread.Avail.VC12

/-! # `gz_avail`: `GzAvailAfterCopyVC` from the call / assignment segments (`Zlib.Proof.GzreadAvailWire`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Memory after the copy statement, relative to the entry memory `m` and the `got` slot `bid`. -/
def GzAvailCopied (prog : Prog) (m : Mem) (bid inBid : BlockId) (A : Nat) (mm : Mem) : Prop :=
  ∃ (hle : m.nextBlock ≤ bid) (base : UInt64) (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0),
    MemMutRange (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
      .rw .stack base (fun _ => .undef) (of_eq_true (decl_sz_int _ _)) (of_eq_true (decl_al_int _ _)) hba)
      mm inBid 0 A ∧ CursorBuf mm inBid 0 A A

abbrev gzAvailLoadArgs (gz inBid : BlockId) (A sz : Nat) (bid : BlockId) : List Val :=
  [.ptr gz 0, .ptr inBid (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)),
    .int .u32 (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A), .ptr bid 0]

/-- After the copy, the handle still satisfies the step precondition and `got` is a stack cell. -/
def GzAvailOStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) : Prop :=
  ∀ (gw : GzWitness) bid inBid A mm, GzReadStepPre prog gEnv m0 os0 m os gw →
    (∃ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz) →
    readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) →
    GzAvailCopied prog m bid inBid A mm →
    GzReadStepPre prog gEnv m0 os0 mm os gw ∧ TypedCell prog.tags mm (.ptr bid 0) (.int .u32) ∧
      ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .stack

/-- `gz_load` failed: the `gz_avail` post for `return -1`. -/
def GzAvailOFail (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ bid inBid A sz mm m' os', GzAvailCopied prog m bid inBid A mm →
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    FrozenGzLoadPostCoh prog gEnv m0 os0 mm os (gzAvailLoadArgs gz inBid A sz bid) (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
    FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) (m'.freeStack [bid]) os'

/-- `gz_load` succeeded: the facts the two `strm` updates and the final `return 0` need. -/
def GzAvailOOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ bid inBid A sz mm r m' os', GzAvailCopied prog m bid inBid A mm →
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some A →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    FrozenGzLoadPostCoh prog gEnv m0 os0 mm os (gzAvailLoadArgs gz inBid A sz bid) (.int .i32 r) m' os' → r.toInt ≠ -1 →
    ∃ (gblk : Block) (hv : BitVec 32), m'.blocks gz = some gblk ∧ (m'.blocks bid).isSome = true ∧
      Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 hv) ∧
      Sem.readVal prog.tags m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32)) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)) ∧
      (∃ m4, Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
        (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4) ∧
      ∀ m4, Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
          (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 →
        ∃ (g4 : Block) (vals : FieldVals), m4.blocks gz = some g4 ∧ StructAt prog.tags m4 gz 0 gzStateSchema true vals ∧
          vals "in" = some (.ptr inBid 0) ∧
          (∃ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5) ∧
          ∀ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 →
            FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) (m5.freeStack [bid]) os'

theorem gzAvail_bvsub_toNat {A sz : Nat} (hA : A ≤ sz) (hsz : sz < 2 ^ 32) :
    (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A).toNat = sz - A := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32), Nat.mod_eq_of_lt (by omega : A < 2 ^ 32)]
  omega

theorem gzAvail_afterCopy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {m : Mem} {os : OSState} {gz : BlockId}
    (hc : contracts "gz_load" = some c) (hsym : c.sym = "gz_load") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_load.params.map (·.ty)) (hva : c.variadic = false)
    (hpre_c : ∀ mm os a, GzLoadPre prog gEnv m0 os0 mm os a → (strict = true → os.readBudget.isSome = true) → c.pre mm os a)
    (hpost_c : c.post = FrozenGzLoadPostCoh prog gEnv m0 os0)
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0]) (hbud : strict = true → os.readBudget.isSome = true)
    (OS : GzAvailOStep prog gEnv m0 os0 m os) (OF : GzAvailOFail prog gEnv m0 os0 m os gz)
    (OK : GzAvailOOk prog gEnv m0 os0 m os gz) :
    GzAvailAfterCopyVC prog strict contracts gEnv m0 os0 m os gz := by
  intro bid _ _ heof s' hJ
  obtain ⟨hr, hs, hos, inBid, A, hin_f, havi, hle, base, hba, hmut, hcb⟩ := hJ
  have hcop : GzAvailCopied prog m bid inBid A s'.mem := ⟨hle, base, hba, hmut, hcb⟩
  rcases s' with ⟨r', st', mm, os'⟩
  dsimp only at hr hs hos hmut hcb hcop
  subst hr hs hos
  obtain ⟨gw, sz, hargs, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  have hstep0 := hstep
  rcases hstep.2.1 with ⟨hnd, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, inBid0, _, _, _, _, hinw, _, _, _, _, _, _, _, hin_f0, _, _, _, _, _, _, _, _, _, _,
    ⟨nextIn, availIn, _, havi0, hni_ok⟩, _⟩ := hread ⟨hszpos, hm7⟩
  rw [hin_f] at hin_f0; cases hin_f0
  rw [havi] at havi0; cases havi0
  have hAsz : A ≤ sz := by rcases hni_ok with ⟨h0, _⟩ | ⟨o, _, ho, _⟩ <;> omega
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hnd (b := inBid) (by simp [hinw])
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hgz_blk
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne m bid hle _ _ .rw .stack base _ _ _ hba hgzne)
  have hok_g := gzStateLayoutOK_of_init h
  have hin_mm : readField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
    rw [readField?_congr_block prog.tags hgzmm]; exact hin_f
  have hsz_mm : readNatField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    rw [readNatField?_congr_block prog.tags hgzmm]; exact hszf
  have heof_mm : readIntField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 := by
    rw [readIntField?_congr_block prog.tags hgzmm]; exact heof
  have hpath_mm : readField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [readField?_congr_block prog.tags hgzmm]; exact hpath_f
  have hsat := ((gzState_to_structAt_empty h ⟨gzb, hgzmm.trans hgzb, hgzk, hgzp, hgzs, hgza⟩ hpath_mm).withField
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin_mm)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz_mm).2
  have hA32 : A < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl havi
  have hsz32 : sz < 2 ^ 32 := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hszf
  have hav_mm : readField? prog.tags mm (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))))
      "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)) := by
    rw [gzAvail_off136, readField?_congr_block prog.tags hgzmm]
    exact readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl havi
  obtain ⟨blkI, hbI, _, _, _, hcap, _⟩ := hcb
  obtain ⟨hstep_mm, hcell, hbk⟩ := OS gw bid inBid A mm hstep0 ⟨sz, hszf, hszpos⟩ hin_f hcop
  have hAnat : 0 + (BitVec.ofNat IntKind.u32.bits A).toNat = A := by
    simp only [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt hA32, Nat.zero_add]
  have hlen := gzAvail_bvsub_toNat hAsz hsz32
  obtain ⟨inBid', _, hin', hpreL⟩ := gzAvail_loadPre (a := A)
    (len := BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A) hstep_mm hsz_mm hszpos heof_mm
    (by erw [hlen]; omega) (by have := blkI.sizeLt; have hl : ptrDiffLimit = 2 ^ 63 := rfl; omega) hcell hbk
  rw [hin_mm] at hin'; cases hin'
  refine gzAvail_loadCall h hc hsym hret hpt hva hsat (by vc_field_vals_tac) (by vc_field_vals_tac) hav_mm hbI hcap hA32
    (hpre_c _ _ _ (by rw [hAnat]; exact hpreL) hbud) (fun rv m' os' hpo => ?_) (fun m' os' hpo => ?_)
    (fun r m' os' hpo hr => ?_)
  · rw [hpost_c] at hpo
    obtain ⟨⟨_, _, _, _, _, _, r, _, _, _, _, hrv, _⟩, _⟩ := hpo.1
    exact ⟨r, hrv⟩
  · rw [hpost_c] at hpo
    exact OF bid inBid A sz mm m' os' hcop hin_f hpo
  · rw [hpost_c] at hpo
    obtain ⟨gblk, hv, hgzm, hgotb, hgot, hold, hw, hrest⟩ := OK bid inBid A sz mm r m' os' hcop hin_f havi hszf heof hpo hr
    refine gzAvail_assigns h hgzm hgotb hgot hold (fun m4 hw4 => ?_) hw
    obtain ⟨g4, vals, hg4, hsat4, hvin4, hw2, hfin⟩ := hrest m4 hw4
    exact gzAvail_assign2 h hg4 hsat4 hvin4 hw2 hfin

end Zlib.Proof
