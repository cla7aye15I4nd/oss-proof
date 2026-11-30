import Zlib.Proof.Inflate.Main.Tbl.Lens6

/-!
# `Zlib.Proof.InflateMainTblG3` — `TlG3` from the mode-16198 clause (`distcode = codes`)
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_g3 (ctx : IfCtx) : TlG3 ctx := by
  intro rv sf sv s hh hmode
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16198 := by rw [hh.core.readNat_mode, hmode]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdc98, _⟩ :=
    (tlModeCl_of_inv hh.inv 16198 hmd).2.1 rfl
  have rDC := tl_readField_st hh.core.state_at (fld := "distcode") (get := fun sf => sf.distcode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  rw [rDC] at hdc98
  injection hdc98 with h
  exact ⟨0, h, by decide⟩

end Zlib.Proof.InflateMain.Tbl
