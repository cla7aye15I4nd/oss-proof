import Zlib.Proof.Gzwrite.Init.Err

/-! # `gz_init`: the `in`-allocation failure post (`Zlib.Proof.GzwriteInitInFail`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzInitInFailSem_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : GzInitInFailSemHyp prog gEnv m0 os0 := by
  intro m os gw0 hp n m' os' m'' hpo hw sb hle base
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw0.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  rw [hg] at hw ⊢
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  obtain ⟨hos, hle', hres⟩ := hpo
  subst os'
  have hall : ∀ b, m'.blocks b = m.blocks b := by
    rcases hres with ⟨_, hall⟩ | ⟨_, _, _, _, hrv, _⟩
    · exact hall
    · cases hrv
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, (hall _).trans hgzb, hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hall _)]; exact hpath)
  obtain ⟨m3, hw3, _, hmut0⟩ := hsat'.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_null (ty := (CTy.int IntKind.u8).ptr))
  have hm3 : m3 = m'' := Option.some.inj (hw3.symm.trans hw)
  subst m3
  have heff0 : OSLocalEffect m m'' os os [(gw.gzBid, 48, 56)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    ((OSLocalEffect.refl_mr m os _).post_ext hle' hall).step_range_mem hmut0 (by simp [hall, hgzb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  exact gzInitErrRet h hlib hinv hmode hfresh hstr hsize0 heff0
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨rfl, Nat.le_refl _, by show 56 ≤ 64; decide⟩) sb hle base

end Zlib.Proof
