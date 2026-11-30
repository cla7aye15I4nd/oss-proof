import Zlib.Proof.Deflate.Init.Init2Seg2
import Zlib.Proof.Deflate.WinBase

/-!
# `deflateInit2_` stream-field preservation (`Zlib.Proof.DeflateInit2FP`)

`DI2FP m m'`: every `z_stream` field except `msg`, `state`, `zalloc`, `zfree`, `opaque` reads the
same in `m'` as in `m`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def di2FPFlds : List String :=
  ["next_in", "avail_in", "total_in", "next_out", "avail_out", "total_out", "data_type", "adler", "reserved"]

def DI2FP (tags : TypeEnv) (m m' : Mem) (sb : BlockId) (soff : Int64) : Prop :=
  ∀ fld ∈ di2FPFlds,
    readField? tags m' (.ptr sb soff) "z_stream_s" fld = readField? tags m (.ptr sb soff) "z_stream_s" fld

theorem DI2FP.refl (tags : TypeEnv) (m : Mem) (sb : BlockId) (soff : Int64) : DI2FP tags m m sb soff :=
  fun _ _ => rfl

theorem DI2FP.trans {tags : TypeEnv} {m1 m2 m3 : Mem} {sb : BlockId} {soff : Int64}
    (h1 : DI2FP tags m1 m2 sb soff) (h2 : DI2FP tags m2 m3 sb soff) : DI2FP tags m1 m3 sb soff :=
  fun fld hf => (h2 fld hf).trans (h1 fld hf)

theorem DI2FP.of_block {tags : TypeEnv} {m m' : Mem} {sb : BlockId} {soff : Int64}
    (h : m'.blocks sb = m.blocks sb) : DI2FP tags m m' sb soff :=
  fun _ _ => readField?_congr_block tags h

theorem d7_rf_eq {tags : TypeEnv} {m m' : Mem} {sb : BlockId} {soff : Int64} {fld : String}
    (h : ∀ foff fty, fieldLayout? tags (.structTy "z_stream_s") fld = some (foff, fty) →
      Sem.readVal tags m' sb (Int64.ofInt (soff.toInt + foff)) fty =
        Sem.readVal tags m sb (Int64.ofInt (soff.toInt + foff)) fty) :
    readField? tags m' (.ptr sb soff) "z_stream_s" fld = readField? tags m (.ptr sb soff) "z_stream_s" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "z_stream_s") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    exact h foff fty hfl

theorem DI2FP.of_sh1 {tags : TypeEnv} {mI m : Mem} {osI os : OSState} {sb : BlockId} {soff : Int64}
    {vals : FieldVals} {W : List String} {fr : BlockId → Prop}
    (sh : SymHeap1 tags mI osI m os sb soff zStreamSchema vals W fr)
    (hcomp : StructSchemaComplete tags zStreamSchema) (hW : ∀ fld ∈ di2FPFlds, fld ∉ W) :
    DI2FP tags mI m sb soff :=
  fun fld hf => d7_rf_eq fun _ _ hfl => sh.readVal_unchanged hcomp hfl (hW fld hf)

theorem DI2FP.of_sh2 {tags : TypeEnv} {mI m : Mem} {osI os : OSState} {sb st : BlockId} {soff : Int64}
    {v1 v2 : FieldVals} {W1 W2 : List String} {fr : BlockId → Prop}
    (sh : SymHeap2 tags mI osI m os sb soff zStreamSchema v1 W1 st 0 internalStateSchema v2 W2 fr)
    (hcomp : StructSchemaComplete tags zStreamSchema) (hW : ∀ fld ∈ di2FPFlds, fld ∉ W1) :
    DI2FP tags mI m sb soff :=
  fun fld hf => d7_rf_eq fun _ _ hfl => sh.readVal_unchanged1 hcomp hfl (hW fld hf)

theorem DI2FP.of_le {tags : TypeEnv} {m m' : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {al : BlockId → Prop}
    (h : LocalEffect m m' os os [] (fun _ => False) al (fun _ => False)) (hs : (m.blocks sb).isSome = true) :
    DI2FP tags m m' sb soff :=
  DI2FP.of_block (h.2.2.1 sb hs (fun ⟨_, hr, _⟩ => by cases hr) id id)

/-- `DI2FP` covers every `z_stream` field outside `msg`, `zalloc`, `zfree`, `opaque`, `state`. -/
theorem DI2FP.toAll {tags : TypeEnv} {m m' : Mem} {sb : BlockId} {soff : Int64}
    (hcomp : StructSchemaComplete tags zStreamSchema) (h : DI2FP tags m m' sb soff) :
    ∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? tags m' (.ptr sb soff) "z_stream_s" fld = readField? tags m (.ptr sb soff) "z_stream_s" fld := by
  intro fld hf
  by_cases hin : fld ∈ di2FPFlds
  · exact h fld hin
  · unfold readField?
    cases hfl : fieldLayout? tags (.structTy "z_stream_s") fld with
    | none => rfl
    | some p =>
      obtain ⟨fd, hfd, hname, _, _⟩ := hcomp fld p.1 p.2 hfl
      exfalso
      subst hname
      simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [di2FPFlds] at hin hf

end Zlib.Proof
