import Zlib.Proof.Gzwrite.Init.DirRest
import Zlib.Proof.Gzwrite.Init.Wire2

/-! # `gz_init`: `GzInitDirRestHyp` from the `deflateInit2` obligation (`Zlib.Proof.GzwriteInitDirWire`)

`GzInitDeflHyp` is what remains of the compressed-mode block after the proved allocator stores and the
`deflateInit2_` call VC: the `deflateInit2_` pre at the call, and for every post the VC of
`if (ret != Z_OK) { free(out); free(in); gz_error(...); return -1; }` and of the block exit (final stores,
`return 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzInitDeflHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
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
        ∀ level strat, readIntField? prog.tags m (.ptr gz 0) "gz_state" "level" = some level →
          readIntField? prog.tags m (.ptr gz 0) "gz_state" "strategy" = some strat →
        ∀ m1 m2 m5, MemMutRange m4 m1 gz 200 208 → MemMutRange m1 m2 gz 208 216 → MemMutRange m2 m5 gz 216 224 →
          readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zalloc" = some .null →
          readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zfree" = some .null →
          readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "opaque" = some .null →
          ∀ (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64),
            DeflateInit2Pre prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3
              (gzwDeflArgs prog gz vb (BitVec.ofInt 32 level) (BitVec.ofInt 32 strat)) ∧
            ∀ rv m6 os6, DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3
              (gzwDeflArgs prog gz vb (BitVec.ofInt 32 level) (BitVec.ofInt 32 strat)) rv m6 os6 →
              ∀ r : BitVec 32, rv = .int .i32 r →
              vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32) (gzwDirK kk)
                { regs := (gzInitRegs gz).set "ret" (.int .i32 r) (.int .i32), stack := [], mem := m6, os := os6 }
                (gzInitDirList.drop 6)

theorem gzInitDirRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    (HD : GzInitDeflHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    GzInitDirRestHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gz m'' os' hok n ob m3 os3 m4 hpo3 hw4 hnw kk hkn hkr hdir
  have hok0 := hok
  obtain ⟨gw0, n0, bid, m', hgz0, hp, hpo0, _, hw0⟩ := hok
  obtain ⟨gw, hargs, hstep, _⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  obtain ⟨hlib, hinv, _, hfresh, _, _⟩ := hstep
  obtain ⟨hos, hle, hres⟩ := hpo0
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨_, bid', blk, _, hrv, _, hge, hlt2, hnone, hsome, _, _, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  obtain ⟨hos3, hle3, hres3⟩ := hpo3
  subst os3
  have hall3 : ∀ b, b ≠ ob → m3.blocks b = m''.blocks b := by
    rcases hres3 with ⟨_, hall⟩ | ⟨_, ob', _, _, hrv, _, _, _, _, _, _, _, _, _, _, hoth3⟩
    · exact fun b _ => hall b
    · injection hrv with hrv1 _; subst hrv1; exact hoth3
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hgz_ne : gw.gzBid ≠ bid := fun e => by rw [e, hnone] at hgzb; cases hgzb
  have hgz' : m'.blocks gw.gzBid = some gzBlk := (hoth _ hgz_ne).trans hgzb
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, hgz', hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hoth _ hgz_ne)]; exact hpath)
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, level, strat, _, _, _, _,
    _, _, _, _, _, _, _, f8, f9, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  have hsat'2 := (hsat'.withField (by gz_schema_field_tac : gzStateSchema.field? "level" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac : gzStateSchema.field? "level" = some _) rfl
        (by rw [readIntField?_congr_block prog.tags (hoth _ hgz_ne)]; exact f8)).2.2).withField
    (by gz_schema_field_tac : gzStateSchema.field? "strategy" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac : gzStateSchema.field? "strategy" = some _) rfl
        (by rw [readIntField?_congr_block prog.tags (hoth _ hgz_ne)]; exact f9)).2.2
  obtain ⟨m5, hw5, hsat5, hmutA⟩ := hsat'2.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm5 : m5 = m'' := Option.some.inj (hw5.symm.trans hw0)
  subst m5
  have hgzob : gw.gzBid ≠ ob := fun e => by
    obtain ⟨gzB5, hgz5, _⟩ := hmutA.2.2 gzBlk hgz'
    rcases hres3 with ⟨hnull, _⟩ | ⟨_, ob', _, _, hrv, _, _, _, hnone3, _⟩
    · cases hnull
    · injection hrv with hrv1 _; subst hrv1; rw [← e, hgz5] at hnone3; cases hnone3
  have hsat3 := hsat5.of_blocks_eq (hall3 _ hgzob)
  obtain ⟨m6, hw6, hsat6, _⟩ := hsat3.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) ob 0)
  have hm6 : m6 = m4 := Option.some.inj (hw6.symm.trans hw4)
  subst m6

  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hst6 : StructAt prog.tags m4 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hsat6 (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  refine gzInit_dirRest h D hsat6 hst6 (by vc_field_vals_tac) (by vc_field_vals_tac) ?_
  intro m1 m2 m7 hm1 hm2 hm7 hza hzf hop vb hle7 base
  exact HD m os gw.gzBid m'' os hok0 n ob m3 os m4 ⟨rfl, hle3, hres3⟩ hw4 hnw kk hkn hkr hdir level strat f8 f9
    m1 m2 m7 hm1 hm2 hm7 hza hzf hop vb hle7 base

end Zlib.Proof
