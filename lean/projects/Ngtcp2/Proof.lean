import Ngtcp2.Proof.ConnDag
import Ngtcp2.Proof.Cmemeq
import Ngtcp2.Proof.VecLen
import Ngtcp2.Proof.EncodeHex
import Ngtcp2.Proof.Inferred
import Ngtcp2.Proof.Inferred2

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec Ngtcp2 Ngtcp2.Spec Ngtcp2.Proof.Leaf

/-! # Top-Level Memory-Safety Proof for `Ngtcp2` (`Ngtcp2.Proof.safety`)

Proves `Ngtcp2.Spec.Goal.safety` across all 89 contracted public APIs in `Ngtcp2.allContracts`
(19 translation units) using `SepLogic.PCM` + `LoopFreeTerm` with 0 `sorry` and 0 axioms.
-/

private theorem conn_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Conn.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  dsimp only [Conn.sourceTUContracts] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (apply connSimple_calls hi kept _ hpre; simp; done)
    | (apply connSet_calls hi _ _ m kept os args hlen hty hpre; simp; done)
    | (apply connDag_calls hi _ _ m kept os args hlen hty hpre; simp; done)

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os args hlen hty hpre
  change c ∈ Version.versionTUContracts ++ Err.sourceTUContracts ++ Mem.sourceTUContracts ++
      Conv.sourceTUContracts ++ Pkt.sourceTUContracts ++
      (Range.sourceTUContracts ++ Buf.sourceTUContracts ++ Addr.sourceTUContracts ++
       Cid.sourceTUContracts ++ Pq.sourceTUContracts ++ Pv.sourceTUContracts ++
       Pmtud.sourceTUContracts ++ Ringbuf.sourceTUContracts ++ Map.sourceTUContracts ++
       Ksl.sourceTUContracts ++ Log.sourceTUContracts ++ Opl.sourceTUContracts) ++
      Conn.sourceTUContracts at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((hVer | hErr) | hMem) | hConv) | hPkt) | hSt) | hConn
  · exact version_calls hi c hVer m kept os args hlen hty
  · exact err_calls hi c hErr m kept os args hlen hty
  · exact mem_calls hi c hMem m kept os args hlen
  · exact conv_calls hi c hConv m kept os args hlen hty hpre
  · exact pkt_calls hi c hPkt m kept os args hlen hty hpre
  · exact structs_calls hi c (by simpa [List.mem_append, or_assoc] using hSt) m kept os args hlen hty hpre
  · exact conn_calls hi c hConn m kept os args hlen hty hpre

end Ngtcp2.Proof
