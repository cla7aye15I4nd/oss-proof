import Zlib.Proof.GzreadLookVC17
import Zlib.Proof.GzreadLookPost1

/-! # `gz_look`, `size != 0`, after the main `gz_avail` call: returns discharged
(`Zlib.Proof.GzreadLookMainA`)

`if (gz_avail(state) == -1) return -1; if (strm->avail_in == 0 || (state->again && strm->avail_in < 4)) return 0;`
against `FrozenGzLookPost`, using the `gz_avail` post `FrozenGzAvailPostE` (frozen post plus
`GzAvailPostEof`: an unchanged `avail_in` implies `eof != 0` after the call). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_readField?_u32_of_readNat {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32) (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact hok.fieldLayoutSome fd hmem
  have hrv := (readVal_u32_of_readNatField?_schema hok hty hf hfty hrn).2
  unfold readField?
  simpa [hfl] using hrv

theorem gzLook_mainAvail_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    {sz : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hpre_c : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → c.pre m os [.ptr gz 0])
    (hpost_c : ∀ m os args rv m' os', c.post m os args rv m' os' → FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m' os')
    (hk : k.onReturn = fun rv m' os' => FrozenGzLookPost prog gEnv m0 os0 m os [.ptr gz 0] rv m' os')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (HN : ∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } (gzLookBodyList.drop 5)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 3) := by
  have hspos : 0 < sz := Nat.pos_of_ne_zero hs0
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  -- `avail_in` at entry
  obtain ⟨gwL, hargsL, hstepL, _, _⟩ := hp
  have hp0 : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0] := ⟨gwL, hargsL, hstepL, ‹_›, ‹_›⟩
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  subst hargsL
  obtain ⟨a0, ha0⟩ : ∃ a0, readNatField? prog.tags m (.ptr gwL.gzBid 136) "z_stream_s" "avail_in" = some a0 := by
    rcases hstepL.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
      f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
    rw [hsz] at f3; cases f3
    have hm7 : mode = 7247 := by rw [hstepL.2.2.1] at f1; cases f1; rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, availIn, _, hai, _⟩, _⟩ := hread ⟨hspos, hm7⟩
    exact ⟨availIn, hai⟩
  refine gzLook_main_availF h hc hsym hret hpt hva hpre_c hpost_c hp0 hsz hs0 (fun m' os' hpo => ?_)
    (fun r m' os' hpo hr => ?_)
  · rw [hk]; exact frozenGzLookPost_of_avail hp0 hsz hspos hpo.1 (fun h0 => absurd h0 (by decide))
  · have hpo0 := hpo
    obtain ⟨⟨⟨gw, r1, gw', hargs, hrv, hr01, _, _, _, _, hf1, _, _, _, hr0, _, _, hstep⟩, _⟩, hEof, _⟩ := hpo
    cases hrv
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
    have hbid' : gw'.gzBid = gwL.gzBid := hstep.2.2.1.trans hargs.symm
    have hr0' : r.toInt = 0 := by rcases hr01 with h1 | h1; exact h1; exact absurd h1 hr
    have hrz : r = BitVec.ofInt 32 0 := BitVec.eq_of_toInt_eq (by rw [hr0']; decide)
    subst hrz
    have hinv' := hstep.2.2.2.2.1
    have hmode' := hstep.2.2.2.2.2.1
    have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
      have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; rw [← hargs] at e
      exact readNatField?_of_field_eq e hsz
    obtain ⟨_, hgzblk, ⟨_, _, _, hpath⟩, _⟩ := id hinv'
    rcases hinv' with ⟨_, _, _, _, mode, _, size, _, _, again, _, _, _, _, _, _, _,
      f1, _, f3, _, _, f6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, _, hread, _⟩
    rw [hsz'] at f3; cases f3
    have hm7 : mode = 7247 := by rw [hmode'] at f1; cases f1; rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, a, _, hai, _⟩, _⟩ := hread ⟨hspos, hm7⟩
    have hok_g := gzStateLayoutOK_of_init h
    obtain ⟨hag1, hag2, hagv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6
    have hsat := (gzState_to_structAt_empty h hgzblk hpath).withField
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) hagv
    rw [hbid'] at hsat hai f6 hmr
    have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai
    refine ⟨_, again, a, hsat, by simp [FieldVals.set]; rfl, hag1, hag2,
      by rw [h136]; exact gzL_readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai,
      ha32, fun hcnd => ?_, fun h1 h2 => HN _ m' os' hpo0 hr a hai h1⟩
    rw [hk]
    refine frozenGzLookPost_of_avail hp0 hsz hspos hpo0.1 (fun _ => ⟨a0, a, ha0, hai, ?_⟩)
    have hai'' : readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some a := by
      rw [hbid']; exact hai
    have ha0' : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a0 := by
      rw [← hargs]; exact ha0
    obtain ⟨_, _, c3, c4⟩ := hr0 hr0' a0 a ha0' hai''
    rcases hcnd with h0 | ⟨hag, _⟩
    · exact Or.inl h0
    · by_cases hlt : a0 < a
      · exact Or.inr hlt
      · have heq : a = a0 := by omega
        subst heq
        by_cases hz : a = 0
        · exact Or.inl hz
        · exfalso
          obtain ⟨e, he, hne⟩ := hEof _ _ a rfl rfl hr0' ha0 hai
          obtain ⟨_, _, _, eof, _, _, _, j4, _, _, _, _, _, jeof⟩ := hmr hm7
          rw [he] at j4; cases j4
          rcases jeof hne with h1 | h1
          · exact hag h1
          · rw [hai] at h1; cases h1; exact hz rfl

end Zlib.Proof
