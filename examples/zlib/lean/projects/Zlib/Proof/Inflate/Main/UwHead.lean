import Zlib.Proof.Inflate.Main.Tail
import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `Zlib.Proof.InflateMainUwHead` — `inflate_state` fields outside `[72, 96)` survive `updatewindow`

From the G32 footprint of `FrozenUpdatewindowPost` (`[(stBid,72,84),(stBid,88,96)]` plus the window
block): discharges the former gaps `gU` / `gUf` / `g32n` (`state->head` is at `[56, 64)`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifuw_rf_pres {ctx : IfCtx} {m m' : Mem} {os os' : OSState} {args : List Val} {r : Val}
    {fld : String} {fd : FieldDesc}
    (hpo : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args r m' os')
    (hhd : args.head? = some ctx.strm)
    (hstf : readField? ctx.prog.tags m ctx.strm "z_stream_s" "state" = some (.ptr ctx.iw.stBid 0))
    (hf : inflateStateSchema.field? fld = some fd) (hd : fd.off + fd.sz ≤ 72 ∨ 96 ≤ fd.off) :
    readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
  obtain ⟨_, sb2, soff2, iw2, mb, al, hhd2, hiw2, heff, hmb, _⟩ := hpo
  rw [hhd] at hhd2
  injection hhd2 with hs
  rw [← hs] at hiw2
  have hst2 := hiw2.2.2.1
  rw [hstf] at hst2
  injection hst2 with hst2; injection hst2 with hst2
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hiw2.1
  rw [← hst2] at hstb
  have hnmb : ¬ mb ctx.iw.stBid := fun h => hiw2.2.1 _ (hmb _ h) hst2
  obtain ⟨blk', hb', hmeta, hbytes⟩ :=
    heff.2.2.2.1 _ stblk hstb (Or.inl ⟨_, List.Mem.head _, hst2.symm⟩) (fun h => h)
  have hok := inflateStateLayoutOK_of_init ctx.h
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hfm := hok.fieldMeta hmem
  have hS : inflateStateSchema.size = 8328 := rfl
  rw [hS] at hfm
  show readField? ctx.prog.tags m' ctx.st "inflate_state" fld = readField? ctx.prog.tags m ctx.st "inflate_state" fld
  rw [readField?_state_eq hf, readField?_state_eq hf]
  have ho : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
  refine readVal_eq_of_bytes_agree_dw hstb hb' hmeta.1 hmeta.2.2.2.2 (fun i hi => hbytes hnmb _ ?_)
  rintro ⟨rg, hrg, hrb, hlo, hhi⟩
  rw [ho] at hlo hhi
  rw [hsz] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl <;> simp only [Int.toNat_natCast] at hlo hhi <;> omega

/-- `state->head` survives `updatewindow` (former gaps `gU` / `gUf` / `g32n`). -/
theorem ifuw_head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {r : Val} {m' : Mem} {os' : OSState} (hc : IfCore ctx rv sf sv s)
    (hpo : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) r m' os') :
    readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" :=
  ifuw_rf_pres (fld := "head") hpo rfl hc.base.s_state (by zlib_schema_field_tac) (by decide)

end Zlib.Proof.InflateMain
