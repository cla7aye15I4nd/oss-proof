import Zlib.Proof.Gzwrite.Init.Wire
import Zlib.Proof.Gzwrite.Init.Dir
import Zlib.Proof.Gzwrite.Init.Tail

/-! # `gz_init`: `GzInitAfterInHyp` from narrower obligations (`Zlib.Proof.GzwriteInitWire2`)

After a successful `in` allocation the direct / compressed split, the `out` allocation and test, and the
final stores of the direct path are proved; what remains:
* `GzInitOutFailHyp`: `{ free(state->in); gz_error(...); return -1; }` after `state->out = NULL`;
* `GzInitDirRestHyp`: the allocator stores, `deflateInit2(...)` and its failure branch, then (through the
  block continuation) the final stores of the compressed path;
* `GzInitDirectRetHyp`: the `return 0` post in direct mode after `next_in = NULL; size = want`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzInitK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : ContPost :=
  gzwKBlk (fnEntryPost gzwriteTU_fn_gz_init (FrozenGzInitPostC prog gEnv m0 os0) m os [.ptr gz 0]) 1

/-- Memory facts after `state->in = malloc(...)` succeeded. -/
def GzInitInOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId)
    (m'' : Mem) (os' : OSState) : Prop :=
  ∃ (gw : GzWitness) (n : BitVec 64) (bid : BlockId) (m' : Mem), gw.gzBid = gz ∧
    GzInitPre prog gEnv m0 os0 m os [.ptr gz 0] ∧
    MallocPost m os [.int .u64 n] (.ptr bid 0) m' os' ∧
    (∀ want, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some want → n.toNat = 2 * want) ∧
    Sem.writeVal m' gz gzwOffIn (CTy.int IntKind.u8).ptr (.ptr bid 0) = some m''

def GzInitOutFailHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os gz m'' os', GzInitInOk prog gEnv m0 os0 m os gz m'' os' →
    ∀ n m3 os3 m4, MallocPost m'' os' [.int .u64 n] .null m3 os3 →
      Sem.writeVal m3 gz gzwOffOut (CTy.int IntKind.u8).ptr .null = some m4 →
      ∀ k2 : ContPost, k2.onReturn = (gzInitK prog gEnv m0 os0 m os gz).onReturn →
        vcStmtGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32) k2
          { regs := gzInitRegs gz, stack := [], mem := m4, os := os3 } gzInitOutFail

def GzInitDirRestHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os gz m'' os', GzInitInOk prog gEnv m0 os0 m os gz m'' os' →
    ∀ n ob m3 os3 m4, MallocPost m'' os' [.int .u64 n] (.ptr ob 0) m3 os3 →
      Sem.writeVal m3 gz gzwOffOut (CTy.int IntKind.u8).ptr (.ptr ob 0) = some m4 →
      (∀ want, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some want → n.toNat = want) →
      ∀ kk : ContPost,
        kk.normal = (fun s1 => vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32)
          (gzInitK prog gEnv m0 os0 m os gz) s1 (gzInitBodyList.drop 5)) →
        kk.onReturn = (gzInitK prog gEnv m0 os0 m os gz).onReturn →
        readIntField? prog.tags m (.ptr gz 0) "gz_state" "direct" = some 0 →
        vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32) (gzwDirK kk)
          { regs := gzInitRegs gz, stack := [], mem := m4, os := os3 } (gzInitDirList.drop 2)

def GzInitDirectRetHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os gz m'' os', GzInitInOk prog gEnv m0 os0 m os gz m'' os' →
    ∀ m1 m2, MemMutRange m'' m1 gz 136 144 →
      readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "next_in" = some .null →
      MemMutRange m1 m2 gz 40 44 →
      (∃ w, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some w ∧
        readField? prog.tags m2 (.ptr gz 0) "gz_state" "size" = some (.int .u32 (BitVec.ofNat 32 w))) →
      (∃ d, readIntField? prog.tags m (.ptr gz 0) "gz_state" "direct" = some d ∧ d ≠ 0) →
      FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 0) m2 os'

theorem gzInitAfterIn_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    (HOF : GzInitOutFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HDR : GzInitDirRestHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HDT : GzInitDirectRetHyp prog gEnv m0 os0) :
    GzInitAfterInHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gw hp n bid m' os' m'' hpo hn hw
  have hok : GzInitInOk prog gEnv m0 os0 m os gw.gzBid m'' os' := ⟨gw, n, bid, m', rfl, hp, hpo, hn, hw⟩
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  have hbid : gw.gzBid = gw'.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, want, direct, _, _, _, _, _, _, _, _,
    _, _, _, f4, f5, _⟩
  rw [← hbid] at hgz_blk hpath_f f4 f5
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  have hsat := ((gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
    (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f4).2).withField
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f5).2.2
  obtain ⟨gzb, hgzb, _⟩ := hgz_blk
  have hgz' : m'.blocks gw.gzBid = m.blocks gw.gzBid := by
    rcases hpo.2.2 with ⟨_, hall⟩ | ⟨_, bid', _, _, _, _, _, _, hnone, _, _, _, _, _, _, hoth⟩
    · exact hall _
    · exact hoth _ (fun e => by rw [e, hnone] at hgzb; cases hgzb)
  obtain ⟨m3, hw3, hsat3, _⟩ := (hsat.of_blocks_eq hgz').writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm3 : m3 = m'' := Option.some.inj (hw3.symm.trans hw)
  subst hm3
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hst3 : StructAt prog.tags m3 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hsat3 hok_z; rw [h136] at this; exact this
  refine gzInit_dir_test h hsat3 (by vc_field_vals_tac) (fun hd kk hkn hkr => ?_) (fun hd => ?_)
  · refine gzInit_dir_out h (c := (mallocSpec h.prog_fns_malloc fun _ _ _ _ => by
        simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract)
      rfl rfl rfl rfl rfl (fun n => ⟨n, rfl⟩) rfl hsat3 (by vc_field_vals_tac)
      (fun rv m4 os4 m5 hpo4 hw4 hrv k2 hk2 => ?_) (fun ob m4 os4 m5 hpo4 hw4 => ?_)
    · subst hrv; exact HOF m os gw.gzBid m3 os' hok _ m4 os4 m5 hpo4 hw4 k2 (hk2.trans hkr)
    · refine HDR m os gw.gzBid m3 os' hok _ ob m4 os4 m5 hpo4 hw4 (fun want' hw' => ?_) kk hkn hkr ?_
      · rw [f4] at hw'; cases hw'
        have hlt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac : gzStateSchema.field? "want" = some _) rfl f4
        have e : (BitVec.ofNat IntKind.u32.bits want).toNat = want := by
          show (BitVec.ofNat 32 want).toNat = want; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
        rw [BitVec.ofInt_natCast]; erw [e]; show (BitVec.ofNat 64 want).toNat = want
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hb := readVal_i32_of_readIntField?_schema hok_g rfl
        (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) rfl f5
      have e := congrArg BitVec.toInt hd
      rw [BitVec.toInt_ofInt] at e
      have e2 : direct.bmod (2 ^ IntKind.i32.bits) = direct := Int.bmod_eq_of_le (by
        have := hb.1; simp [IntKind.bits] at this ⊢; omega) (by have := hb.2.1; simp [IntKind.bits] at this ⊢; omega)
      rw [e2] at e
      rw [f5, e]; rfl
  · refine gzInit_tail h hsat3 hst3 (by vc_field_vals_tac) (by vc_field_vals_tac) (fun h0 => absurd h0 hd)
      (fun m1 m2 hmut1 hni1 hmut2 hsz2 => ⟨fun _ rv hrv => ?_, fun h0 => absurd h0 hd⟩)
    subst hrv
    exact HDT m os gw.gzBid m3 os' hok m1 m2 hmut1 hni1 hmut2 ⟨want, f4, hsz2⟩
      ⟨direct, f5, fun h0 => hd (by subst h0; rfl)⟩

end Zlib.Proof
