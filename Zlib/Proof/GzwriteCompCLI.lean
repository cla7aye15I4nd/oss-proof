import Zlib.Proof.GzwriteCompTermD
import Zlib.Proof.GzwriteCompLoopX
import Zlib.Proof.GzwriteCompRD

/-! # The concrete compressed-loop invariant of `gz_comp` (`Zlib.Proof.GzwriteCompCLI`)

`GzwCLI gz flush mm osm m os`: relative to the loop-entry state `(mm, osm)` with entry witness `gwM`, a frozen
relaxed write step `mm → m` (so `GzStateInvBase … false` holds at `m` with the deflate branch), the `in` buffer and
input pointers untouched up to the `deflate` relation, the fixed `size ≥ 8`, and the fields `gz_comp` must keep. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwCLI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (gz : BlockId) (flush : BitVec 32) (mm : Mem) (osm : OSState) (m : Mem) (os : OSState) : Prop :=
  0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
  ∃ gwM gwY sz, gwM.gzBid = gz ∧ gwY.gzBid = gz ∧
    GzWriteStepPreCore false prog gEnv m0 os0 mm osm gwM ∧
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 mm osm gwM m os gwY ∧
    gwY.in? = gwM.in? ∧ (∀ ib, gwM.in? = some ib → m.blocks ib = mm.blocks ib) ∧
    readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some sz ∧
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = readField? prog.tags mm (.ptr gz 0) "gz_state" "in" ∧
    (∀ nI aI, readField? prog.tags mm (.ptr gz 136) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags mm (.ptr gz 136) "z_stream_s" "avail_in" = some aI →
      ∃ nI' aI', readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI' ∧
        readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI' ∧ aI' ≤ aI ∧
        (aI' = aI → nI' = nI) ∧
        (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧ (ib ≠ gz ∧ ib ≠ os0.errnoBlk) ∧
          nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧ (aI' = 0 ∨ Readable m nI' aI'))) ∧
    readIntField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" = readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" ∧
    (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m (.ptr gz 0) "gz_state" fld = readField? prog.tags mm (.ptr gz 0) "gz_state" fld) ∧
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "direct" = some 0 ∧
    GzwRD prog os0 gz m gwY ∧ GzwRDS prog gz m os

/-- The deflate branch of the invariant at a loop state. -/
theorem gzw_cli_defl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState}
    (H : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) :
    ∃ gwY sz outBid dw xOff outOff avOut, gwY.gzBid = gz ∧
      GzStateInvBase true true false prog.tags gEnv m gwY ∧ HeapBlocksFreshFromLib m0 os0 gwY.ownedList ∧
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
      gwY.out? = some outBid ∧ gwY.stream? = some (.inr dw) ∧
      (∃ outBlk, m.blocks outBid = some outBlk ∧ outBlk.kind = .heap ∧ outBlk.perm = .rw ∧ sz ≤ outBlk.size ∧
        ∀ j < outOff - xOff, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u) ∧
      readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr outBid 0) ∧
      DeflateStateInv prog.tags gEnv m (.ptr gz 136) dw ∧
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
      readField? prog.tags m (.ptr gz 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
      readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr outBid (Int64.ofNat outOff)) ∧
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some avOut ∧
      xOff ≤ outOff ∧ outOff + avOut = sz ∧ DeflateRestSlack prog.tags m dw := by
  obtain ⟨_, _, gwM, gwY, sz, _, hgY, _, ⟨⟨_, _, _, _, _, inv, mo, fr, _⟩, _⟩, _, _, _, hsz, h8, _, _, _, _, hdir, _⟩ := H
  have inv0 := inv
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  subst hgY
  rw [f3] at hsz; cases hsz
  rw [f5] at hdir; cases hdir
  rw [f1] at mo; cases mo
  obtain ⟨_, _, inBid, inBlk, _, _, _, _, _, _, _, _, _, hD⟩ := b15 ⟨by omega, rfl⟩
  obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, hok, hop, hosz, _, hof, hdsi, hgzh, _, _, hxn,
    hno, hao, hxo, hoa, hbyo, hrs⟩ := hD rfl
  exact ⟨gwY, _, outBid, dw, xOff, outOff, avOut, rfl, inv, fr, f3, h8, ho, hs, ⟨outBlk, hob, hok, hop, hosz, hbyo⟩,
    hof, hdsi, hgzh, hxn, hno, hao, hxo, hoa, hrs⟩

/-- The loop-invariant facts the termination argument consumes. -/
theorem gzw_cli_hli {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState}
    (H : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) :
    0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧ ∃ sz b aom,
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
      readField? prog.tags m (.ptr gz 136) "z_stream_s" "state" = some (.ptr b 0) ∧ b ≠ gz ∧ b ≠ os0.errnoBlk ∧
      readField? prog.tags m (.ptr b 0) "internal_state" "gzhead" = some .null ∧
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some aom := by
  refine ⟨H.1, H.2.1, ?_⟩
  obtain ⟨gwY, sz, outBid, dw, _, _, avOut, hgY, inv, hfr, hsz, h8, _, hs, _, _, hdsi, hgzh, _, _, hao, _⟩ :=
    gzw_cli_defl H
  have hmem : dw.stBid ∈ gwY.ownedList := by
    simp [GzWitness.ownedList, hs, GzWitness.streamOwnedList, DeflateWitness.ownedList]
  have hnd := inv.1
  unfold GzWitness.ownedList at hnd
  have htail : dw.stBid ∈ (gwY.pathBid :: (gwY.msg?.toList ++ gwY.in?.toList ++ gwY.out?.toList ++
      GzWitness.streamOwnedList gwY.stream?)) := by
    simp [hs, GzWitness.streamOwnedList, DeflateWitness.ownedList]
  have h1 := (List.nodup_cons.mp hnd).1
  have hne : dw.stBid ≠ gz := by
    intro he; rw [he, ← hgY] at htail; exact h1 htail
  exact ⟨sz, dw.stBid, avOut, hsz, h8, hdsi.1.2.2.1, hne, (hfr _ hmem).2, hgzh, hao⟩

/-- **`gz_comp` termination for the concrete loop invariant**, from the single `deflate` hypothesis `hLFO`. -/
theorem gzw_compTerm_cli {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hLFO : GzwLFOHyp prog gEnv m0 os0) : GzCompTermHyp prog gEnv m0 os0 (GzwCLI prog gEnv m0 os0) :=
  gzCompTermHyp_of_lex (gzw_compTermLex hLFO (fun _ _ _ _ _ _ H => gzw_cli_hli H))

end Zlib.Proof
