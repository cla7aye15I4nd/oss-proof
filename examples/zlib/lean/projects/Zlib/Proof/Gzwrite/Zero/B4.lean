import Zlib.Proof.Gzwrite.Zero.B3

/-! # `gz_zero` loop body, part 3: `ret = gz_comp(state, Z_NO_FLUSH); n -= strm->avail_in;`
(`Zlib.Proof.GzwriteZeroB4`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwZ4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (sz : Nat) (ib : BlockId) (s0 : Int) (m : Mem) (os : OSState) (n r : BitVec 32) : Prop :=
  GzwZB prog gEnv m0 os0 gz mm osm sz ib m os ∧
  readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s0 ∧ 0 ≤ s0 ∧
  GzwInInit m ib (min sz s0.toNat) ∧ n.toNat ≤ min sz s0.toNat ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
  (r.toInt = 0 → n.toNat = min sz s0.toNat ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 ∧
    readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat (min sz s0.toNat)))) ∧
  (r.toInt = -1 → ∃ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e ∧ e ≠ 0)

theorem gzw_zero_H4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {s0 : Int} {m : Mem} {os : OSState}
    {nb : BitVec 32}
    (Z : GzwZ3 prog gEnv m0 os0 gz mm osm sz ib s0 m os nb) :
    GzCompPre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] ∧
      ∀ (r : BitVec 32) m1 os1, GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] (.int .i32 r) m1 os1 →
        ∃ (vz : FieldVals) (a : BitVec 32), StructAt prog.tags m1 gz 136 zStreamSchema true vz ∧
          vz "avail_in" = some (.int .u32 a) ∧ GzwZ4 prog gEnv m0 os0 gz mm osm sz ib s0 m1 os1 (nb - a) r := by
  obtain ⟨⟨B, hs0, h0, hnb, hII⟩, hav, hni⟩ := Z
  obtain ⟨⟨hsz, h8, hszM, hin, hfl⟩, W⟩ := B
  obtain ⟨gw, hg, hinw, hpre⟩ := gzw_wit_pre W
  subst hg
  have inv := hpre.2.1
  obtain ⟨_, inBlk, hin_m, _, _, _⟩ := gzw_in_of_field inv hpre.2.2.1 hsz (by omega) hin
  have hsz32 : sz < 2 ^ 32 := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hni0 : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat 0)) := by
    rw [hni]; rfl
  have hle : 0 + nb.toNat ≤ 2 * sz := by omega
  have hby : ∀ j < nb.toNat, ∃ u : UInt8, inBlk.bytes (0 + j) = .byte u := fun j hj => by
    rw [Nat.zero_add]; exact hII inBlk hin_m j (by omega)
  refine ⟨gzw_compPre_of h hpre hsz (by omega) hin hni0 hav hle (fun blk hb => by rw [hin_m] at hb; cases hb; exact hby),
    fun r m1 os1 hpo => ?_⟩
  obtain ⟨hr, hflc, _, herrc, hinc⟩ := gzw_compPostC_facts hpo hsz (by omega)
  obtain ⟨gw2, _, _, hib2, F2⟩ := hpo.2 gw 0 rfl hpre sz hsz (by omega)
  have hb2 : m1.blocks ib = some inBlk := (hib2 ib hinw).trans hin_m
  obtain ⟨nI', a', hni', hav', hle', _, hsz2, hdr⟩ :=
    gzw_inClause_after_comp hpo.1.1.1 hsz (by omega) hni0 hav hle hsz32 hin_m hb2 hby
  have W1 : GzwZeroWit prog gEnv m0 os0 gw.gzBid mm osm m1 os1 ib := by
    refine ⟨W.1, fun gwM hgM hpM => ?_⟩
    obtain ⟨gwA, hgA, hinA, FA⟩ := W.2 gwM hgM hpM
    obtain ⟨gwB, hgB, hinB, _, FB⟩ := hpo.2 gwA 0 (by rw [hgA]; rfl) (gzw_pre_of_post FA.1) sz (by rw [hgA]; exact hsz) (by omega)
    exact ⟨gwB, hgB.trans hgA, hinB.trans hinA, gzw_frozenStepPost_trans FA FB⟩
  obtain ⟨gwP, hgP, _, hpreP⟩ := gzw_wit_pre W1
  have hZ1 := gzw_strm_structAt h hpreP.2.1
  rw [hgP] at hZ1
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema (zStreamLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl hav'
  have hZ1' := hZ1.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) hrv
  have hfl5 : ∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) := fun fld hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with h | h | h | h <;> simp [h]
  have ha32 : (BitVec.ofNat 32 a').toNat = a' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hsub : (nb - BitVec.ofNat 32 a').toNat = nb.toNat - a' := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha32]; omega), ha32]
  refine ⟨_, BitVec.ofNat 32 a', hZ1', by simp [FieldVals.set]; try rfl,
    ⟨⟨hsz2, h8, hszM, by rw [hinc]; exact hin, fun fld hm => by rw [hflc fld (hfl5 fld hm)]; exact hfl fld hm⟩, W1⟩,
    by unfold readIntField? at hs0 ⊢; rw [hflc "skip" (by simp)]; exact hs0, h0,
    fun blk hb => by rw [hb2] at hb; cases hb; exact hII inBlk hin_m, by rw [hsub]; omega, hr, fun hr0 => ?_, herrc⟩
  obtain ⟨ha0, hnI⟩ := hdr hr0
  subst ha0
  refine ⟨by rw [hsub]; omega, hav', by rw [hni', hnI, Nat.zero_add, hnb]⟩

end Zlib.Proof
