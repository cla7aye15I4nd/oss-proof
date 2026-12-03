import Libpsl.ConcurrentSafety
import Libpsl.Proof.Concurrency.PoolSim
import Libpsl.Proof.SequentialSafety
import Libpsl.Proof.Handles.FreeApi
import Libpsl.Proof.Psl.Sep.QueryApi

/-!
# Complete Concurrent Reader / Join Memory Safety for `Libpsl` (`Libpsl.Proof.ConcurrentSafety`)

Closes `Libpsl.Spec.Goal.concurrent_read_safety` over arbitrary finite reader pools
(`ThreadPool.Step` interleavings) executing all 8 `concurrentReadContracts`:
- `psl_suffix_count`, `psl_suffix_exception_count`, `psl_suffix_wildcard_count`,
- `psl_is_public_suffix`, `psl_is_public_suffix2`,
- `psl_unregistrable_domain`, `psl_registrable_domain`,
- `psl_is_cookie_domain_acceptable`,
followed by a post-join `psl_free` termination and postcondition check.

Architecture:
1. Block-preservation lemmas transporting `loadedContextValid` and `CString` across any memory
   agreeing on `contextBlockSet` and `ConcurrentContextLabelBlock`.
2. `cleanPMem N` transport across `freezeCleanMem N hidden0 m`: shows `readVal`, `ArrBlk`, `FVal`,
   `FArr`, `FBytes`, `FStr`, `PslCStr`, `FObj`, `EntryRO`, `VectorRO`, `QueryCtxOk`, and all 3
   `Globals` records survive prefix freezing/sanitization when all live pointers lie below `N`.
3. Initialization bounds proving `EnvIn (· < m.nextBlock) gEnv` (all 12 global bindings remain
   live in `m` via `ApiGlobalsKept` and `ErrnoGlobal4`) and `ValIn (· < m.nextBlock)` for every
   concurrent reader argument.
4. Solo shadow adequacy (`concurrent_read_entry_solo_safe`) via `psl_all47_pure_tableValid` and
   `tableValid_adequacy` under `shadowQueryExt = restrictExt pureQueryExt queryExtSyms`.
5. Assembly with `pool_star_sim` and `Libpsl.Proof.Handles.psl_free_terminates_safe` into
   `Libpsl.Proof.concurrent_read_safety : Libpsl.Spec.Goal.concurrent_read_safety`.
-/

namespace Libpsl.Proof

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic
open Libpsl.Spec Libpsl.Psl Libpsl.Contract Libpsl.External Libpsl.Proof.Psl Libpsl.Proof.Concurrency

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

/-! ## 1. Block-Preservation for `loadedContextValid`, `Readable`, and `CString` -/

private theorem readVal_of_blocks_eq' {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (heq : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  rw [heq]

private theorem field?_of_blocks_eq' {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (heq : m2.blocks b = m1.blocks b) :
    field? tags m2 (.ptr b off) ty name = field? tags m1 (.ptr b off) ty name := by
  unfold field?
  cases fieldLayout? tags ty name with
  | none => rfl
  | some p => exact readVal_of_blocks_eq' heq

private theorem natField?_of_blocks_eq' {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (heq : m2.blocks b = m1.blocks b) :
    natField? tags m2 (.ptr b off) ty name = natField? tags m1 (.ptr b off) ty name := by
  unfold natField?
  rw [field?_of_blocks_eq' heq]

private theorem vectorSlot?_of_blocks_eq' {tags : TypeEnv} {m1 m2 : Mem} {ab : BlockId}
    {off : Int64} {i : Nat} (heq : m2.blocks ab = m1.blocks ab) :
    vectorSlot? tags m2 (.ptr ab off) i = vectorSlot? tags m1 (.ptr ab off) i := by
  unfold vectorSlot?
  exact readVal_of_blocks_eq' heq

private theorem readable_of_block_kept {m1 m2 : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (hkept : ∀ blk, m1.blocks b = some blk → m2.blocks b = some blk)
    (hr : Readable m1 (.ptr b off) n) : Readable m2 (.ptr b off) n := by
  obtain ⟨b', off', blk, hptr, hb, hin, hby⟩ := hr
  cases hptr
  exact ⟨b, off, blk, rfl, hkept blk hb, hin, hby⟩

private theorem cString_of_block_kept {m1 m2 : Mem} {b : BlockId} {off : Int64}
    (hkept : ∀ blk, m1.blocks b = some blk → m2.blocks b = some blk)
    (hcs : CString m1 (.ptr b off)) : CString m2 (.ptr b off) := by
  obtain ⟨b', off', n, hptr, hlen⟩ := hcs
  cases hptr
  refine ⟨b, off, n, rfl, ?_⟩
  unfold Mem.strlenAt at hlen ⊢
  cases hb : m1.blocks b with
  | none => rw [hb] at hlen; cases hlen
  | some blk =>
    rw [hb] at hlen
    rw [hkept blk hb]
    exact hlen

private theorem loadedContextValid_of_sources_kept {tags : TypeEnv} {m1 m2 : Mem} {handle : Val}
    (hkept : ∀ b blk,
      (contextBlockSet tags m1 handle b ∨ ConcurrentContextLabelBlock tags m1 handle b) →
      m1.blocks b = some blk → m2.blocks b = some blk)
    (hvalid : loadedContextValid tags m1 handle) :
    loadedContextValid tags m2 handle := by
  obtain ⟨⟨cb, cblk, rfl, hmcb, hckind, hcin, hcal⟩, cb2, hcbEq, dafsa, suffixes,
    hfd, hfs, ⟨ns, hfns⟩, ⟨ne, hfne⟩, ⟨nw, hfnw⟩, hkind⟩ := hvalid
  cases hcbEq
  have hm2cb : m2.blocks cb = some cblk :=
    hkept cb cblk (.inl ⟨.inl rfl, cblk, hmcb, hckind⟩) hmcb
  have hcbEqB : m2.blocks cb = m1.blocks cb := by rw [hm2cb, hmcb]
  have hfd2 : field? tags m2 (.ptr cb 0) ctxTy "dafsa" = some dafsa :=
    (field?_of_blocks_eq' hcbEqB).trans hfd
  have hfs2 : field? tags m2 (.ptr cb 0) ctxTy "suffixes" = some suffixes :=
    (field?_of_blocks_eq' hcbEqB).trans hfs
  refine ⟨⟨cb, cblk, rfl, hm2cb, hckind, hcin, hcal⟩, cb, rfl, dafsa, suffixes,
    hfd2, hfs2,
    ⟨ns, (natField?_of_blocks_eq' hcbEqB).trans hfns⟩,
    ⟨ne, (natField?_of_blocks_eq' hcbEqB).trans hfne⟩,
    ⟨nw, (natField?_of_blocks_eq' hcbEqB).trans hfnw⟩, ?_⟩
  rcases hkind with ⟨rfl, hsufCase, hdisjEnt, hdisjRule⟩ |
      ⟨rfl, hdne, dsz, hfdsz, ⟨db, dblk, rfl, hdbNe, hmdb, hdkind⟩, hdread⟩
  · rcases hsufCase with rfl | ⟨hvecR, hvbNe⟩
    · refine .inl ⟨rfl, .inl rfl, ?_, ?_⟩
      · intro v entries eb ⟨rfl, hf, _⟩; simp [field?] at hf
      · intro v entries count i rule rb ⟨rfl, hc, _⟩; simp [natField?, field?] at hc
    · obtain ⟨⟨vb, vblk, rfl, hmvb, hvkind, hvin, hval⟩,
        cap, count, entries, vb2, ab, hvb2, rfl, hvne, hcmp, hmax, hcur, hcle, hent,
        ⟨ablk, hmab, hakind, hain, haal⟩, hitems⟩ := hvecR
      cases hvb2
      have hm2vb : m2.blocks vb = some vblk :=
        hkept vb vblk (.inl ⟨.inr (.inl ⟨.ptr vb 0, hfs, rfl⟩), vblk, hmvb, hvkind⟩) hmvb
      have hvbEqB : m2.blocks vb = m1.blocks vb := by rw [hm2vb, hmvb]
      have hm2ab : m2.blocks ab = some ablk :=
        hkept ab ablk (.inl ⟨.inr (.inr (.inl ⟨.ptr vb 0, cap, count, .ptr ab 0,
          hfs, hmax, hcur, hent, rfl⟩)), ablk, hmab, hakind⟩) hmab
      have habEqB : m2.blocks ab = m1.blocks ab := by rw [hm2ab, hmab]
      refine .inl ⟨rfl, .inr ⟨?_, hvbNe⟩, ?_, ?_⟩
      · refine ⟨⟨vb, vblk, rfl, hm2vb, hvkind, hvin, hval⟩,
          cap, count, .ptr ab 0, vb, ab, rfl, rfl, hvne,
          (field?_of_blocks_eq' hvbEqB).trans hcmp,
          (natField?_of_blocks_eq' hvbEqB).trans hmax,
          (natField?_of_blocks_eq' hvbEqB).trans hcur,
          hcle,
          (field?_of_blocks_eq' hvbEqB).trans hent,
          ⟨ablk, hm2ab, hakind, hain, haal⟩, ?_⟩
        intro i hi
        obtain ⟨rule, hslot, hentR, hneVb, hneAb, huniq⟩ := hitems i hi
        obtain ⟨⟨rb, rblk, rfl, hmrb, hrkind, hrin, hral⟩,
          label, len, nlabels, flags, hflbl, hflen, hread, hfnl, hfflg⟩ := hentR
        have hm2rb : m2.blocks rb = some rblk :=
          hkept rb rblk (.inl ⟨.inr (.inr (.inr (.inl ⟨.ptr vb 0, count, .ptr ab 0, i,
            .ptr rb 0, hfs, hcur, hent, hi, hslot, rfl⟩))), rblk, hmrb, hrkind⟩) hmrb
        have hrbEqB : m2.blocks rb = m1.blocks rb := by rw [hm2rb, hmrb]
        have hread2 : Readable m2 label (len + 1) := by
          obtain ⟨lb, lo, lblk, rfl, hmlb, hlin, hlby⟩ := hread
          have hlblSrc : ConcurrentContextLabelBlock tags m1 (.ptr cb 0) lb :=
            ⟨.ptr vb 0, .ptr ab 0, count, i, .ptr rb 0, .ptr lb lo,
              hfs, hcur, hent, hi, hslot, hflbl, rfl⟩
          exact ⟨lb, lo, lblk, rfl, hkept lb lblk (.inr hlblSrc) hmlb, hlin, hlby⟩
        refine ⟨.ptr rb 0, (vectorSlot?_of_blocks_eq' habEqB).trans hslot,
          ⟨⟨rb, rblk, rfl, hm2rb, hrkind, hrin, hral⟩,
            label, len, nlabels, flags,
            (field?_of_blocks_eq' hrbEqB).trans hflbl,
            (natField?_of_blocks_eq' hrbEqB).trans hflen,
            hread2,
            (field?_of_blocks_eq' hrbEqB).trans hfnl,
            (field?_of_blocks_eq' hrbEqB).trans hfflg⟩,
          hneVb, hneAb, fun j hj prev hp =>
            huniq j hj prev ((vectorSlot?_of_blocks_eq' habEqB).symm.trans hp)⟩
      · intro v entries eb ⟨rfl, hf, hbz⟩
        exact hdisjEnt (.ptr vb 0) entries eb ⟨rfl, (field?_of_blocks_eq' hvbEqB).symm.trans hf, hbz⟩
      · intro v entries count' i rule rb ⟨rfl, hcur', hent', hi', hslot', hbz⟩
        have hent1 : field? tags m1 (.ptr vb 0) vectorTy "entry" = some entries :=
          (field?_of_blocks_eq' hvbEqB).symm.trans hent'
        rw [hent] at hent1; cases hent1
        exact hdisjRule (.ptr vb 0) (.ptr ab 0) count' i rule rb
          ⟨rfl, (natField?_of_blocks_eq' hvbEqB).symm.trans hcur', hent, hi',
            (vectorSlot?_of_blocks_eq' habEqB).symm.trans hslot', hbz⟩
  · have hm2db : m2.blocks db = some dblk :=
      hkept db dblk (.inl ⟨.inr (.inr (.inr (.inr ⟨.ptr db 0, dsz, hfd, hfdsz, rfl⟩))),
        dblk, hmdb, hdkind⟩) hmdb
    refine .inr ⟨rfl, hdne, dsz, (natField?_of_blocks_eq' hcbEqB).trans hfdsz,
      ⟨db, dblk, rfl, hdbNe, hm2db, hdkind⟩, ?_⟩
    exact readable_of_block_kept (fun blk hb => by rw [hmdb] at hb; cases hb; exact hm2db) hdread

/-! ## 2. Prefix-Freeze Transport (`cleanPMem N`) across `freezeCleanMem` -/

/-- Apply `freezeCleanBlock N` to every block of a partial memory `F`. -/
private def cleanPMem (N : Nat) (F : PMem) : PMem :=
  fun b => (F b).map (freezeCleanBlock N)

private theorem readBytes_freezeCleanBlock {N : Nat} {m1 m2 : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {len : Nat} {bs : List MemByte}
    (hb1 : m1.blocks b = some blk)
    (hb2 : m2.blocks b = some (freezeCleanBlock N blk))
    (hr : m1.readBytes b off len = some bs) :
    m2.readBytes b off len = some (bs.map (cleanByte N)) := by
  unfold Mem.readBytes at hr ⊢
  rw [hb1] at hr; rw [hb2]
  simp only [bind, Option.bind, pure, Pure.pure, guard, failure] at hr ⊢
  have hinEq : Mem.inBounds (freezeCleanBlock N blk) off len = Mem.inBounds blk off len := rfl
  rw [hinEq]
  cases hin : Mem.inBounds blk off len with
  | false => simp [hin] at hr
  | true =>
    simp only [hin, ↓reduceIte, Option.some.injEq] at hr ⊢
    subst bs
    simp [List.map_map, freezeCleanBlock, Function.comp]

private theorem decodeInt_go_map_cleanByte {N : Nat} :
    ∀ (acc sh : Nat) (bs : List MemByte) (n : Nat),
      Mem.decodeInt.go acc sh bs = some n →
      Mem.decodeInt.go acc sh (bs.map (cleanByte N)) = some n
  | acc, sh, [], n, h => h
  | acc, sh, .byte u :: rest, n, h =>
    decodeInt_go_map_cleanByte (acc ||| (u.toNat <<< sh)) (sh + 8) rest n h
  | _, _, .undef :: _, _, h => by cases h
  | _, _, .ptrFrag _ _ _ :: _, _, h => by cases h
  | _, _, .fnFrag _ _ :: _, _, h => by cases h

private theorem decodeInt_map_cleanByte {N : Nat} {k : IntKind} {bs : List MemByte}
    {bv : BitVec k.bits} (h : Mem.decodeInt k bs = some bv) :
    Mem.decodeInt k (bs.map (cleanByte N)) = some bv := by
  unfold Mem.decodeInt at h ⊢
  simp only [bind, Option.bind, pure, Pure.pure, guard, failure, List.length_map] at h ⊢
  cases hlen : (bs.length == k.bytes) with
  | false => simp [hlen] at h
  | true =>
    simp only [hlen, ↓reduceIte] at h ⊢
    cases hg : Mem.decodeInt.go 0 0 bs with
    | none => rw [hg] at h; cases h
    | some n =>
      rw [hg] at h; rw [decodeInt_go_map_cleanByte 0 0 bs n hg]; exact h

private theorem list_all_byte_map_cleanByte {N : Nat} {u : UInt8} :
    ∀ {bs : List MemByte}, bs.all (· == MemByte.byte u) = true →
      (bs.map (cleanByte N)).all (· == MemByte.byte u) = true
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hr⟩
    simp only [List.map_cons, cleanByte, List.all_cons, beq_self_eq_true, Bool.true_and]
    exact list_all_byte_map_cleanByte hr

private theorem decodePtr_map_cleanByte {N : Nat} {bs : List MemByte} {dp : Mem.DecodedPtr}
    (h : Mem.decodePtr bs = some dp)
    (hlt : ∀ pb po, dp = .ptr pb po → pb < N) :
    Mem.decodePtr (bs.map (cleanByte N)) = some dp := by
  have h0 := h
  unfold Mem.decodePtr at h
  simp only [bind, Option.bind, pure, Pure.pure, guard, failure] at h
  cases hlen : (bs.length == 8) with
  | false => simp [hlen] at h
  | true =>
    simp only [hlen, ↓reduceIte] at h
    cases hall : bs.all (· == MemByte.byte 0) with
    | true =>
      simp only [hall, ↓reduceIte] at h
      unfold Mem.decodePtr
      simp only [bind, Option.bind, pure, Pure.pure, guard, List.length_map, hlen, ↓reduceIte,
        list_all_byte_map_cleanByte hall]
      exact h
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i b o _ b1 o1 _ b2 o2 _ b3 o3 _ b4 o4 _ b5 o5 _ b6 o6 _ b7 o7 _
        cases heqs : (b == b1 && b == b2 && b == b3 && b == b4 && b == b5 && b == b6 && b == b7 &&
            o == o1 && o == o2 && o == o3 && o == o4 && o == o5 && o == o6 && o == o7) with
        | false => simp [heqs] at h
        | true =>
          simp only [heqs, ↓reduceIte, Option.some.injEq] at h; subst dp
          have hbLt : b < N := hlt b o rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at heqs
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩ := heqs
          subst h1 h2 h3 h4 h5 h6 h7 ho1 ho2 ho3 ho4 ho5 ho6 ho7
          have hmap : ([MemByte.ptrFrag b o ⟨0, by decide⟩, MemByte.ptrFrag b o ⟨1, by decide⟩,
              MemByte.ptrFrag b o ⟨2, by decide⟩, MemByte.ptrFrag b o ⟨3, by decide⟩,
              MemByte.ptrFrag b o ⟨4, by decide⟩, MemByte.ptrFrag b o ⟨5, by decide⟩,
              MemByte.ptrFrag b o ⟨6, by decide⟩, MemByte.ptrFrag b o ⟨7, by decide⟩]).map
              (cleanByte N) =
            [MemByte.ptrFrag b o ⟨0, by decide⟩, MemByte.ptrFrag b o ⟨1, by decide⟩,
              MemByte.ptrFrag b o ⟨2, by decide⟩, MemByte.ptrFrag b o ⟨3, by decide⟩,
              MemByte.ptrFrag b o ⟨4, by decide⟩, MemByte.ptrFrag b o ⟨5, by decide⟩,
              MemByte.ptrFrag b o ⟨6, by decide⟩, MemByte.ptrFrag b o ⟨7, by decide⟩] := by
            simp [cleanByte, hbLt]
          rw [hmap]; exact h0
      · rename_i s _ s1 _ s2 _ s3 _ s4 _ s5 _ s6 _ s7 _
        have hmap : ([MemByte.fnFrag s ⟨0, by decide⟩, MemByte.fnFrag s1 ⟨1, by decide⟩,
            MemByte.fnFrag s2 ⟨2, by decide⟩, MemByte.fnFrag s3 ⟨3, by decide⟩,
            MemByte.fnFrag s4 ⟨4, by decide⟩, MemByte.fnFrag s5 ⟨5, by decide⟩,
            MemByte.fnFrag s6 ⟨6, by decide⟩, MemByte.fnFrag s7 ⟨7, by decide⟩]).map
            (cleanByte N) =
          [MemByte.fnFrag s ⟨0, by decide⟩, MemByte.fnFrag s1 ⟨1, by decide⟩,
            MemByte.fnFrag s2 ⟨2, by decide⟩, MemByte.fnFrag s3 ⟨3, by decide⟩,
            MemByte.fnFrag s4 ⟨4, by decide⟩, MemByte.fnFrag s5 ⟨5, by decide⟩,
            MemByte.fnFrag s6 ⟨6, by decide⟩, MemByte.fnFrag s7 ⟨7, by decide⟩] := by
          simp [cleanByte]
        rw [hmap]; exact h0
      · cases h

private theorem readVal_freezeCleanBlock {N : Nat} {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {blk : Block} {off : Int64} {ty : CTy} {v : Val}
    (hb1 : m1.blocks b = some blk)
    (hb2 : m2.blocks b = some (freezeCleanBlock N blk))
    (hr : Sem.readVal tags m1 b off ty = some v)
    (hvin : ValIn (· < N) v) :
    Sem.readVal tags m2 b off ty = some v := by
  have hIntBranch : ∀ {ik : IntKind},
      (do
        let blk1 ← m1.blocks b
        guard (Mem.isAligned blk1 off ik.align)
        return Val.int ik (← Mem.decodeInt ik (← m1.readBytes b off ik.bytes))) = some v →
      (do
        let blk2 ← m2.blocks b
        guard (Mem.isAligned blk2 off ik.align)
        return Val.int ik (← Mem.decodeInt ik (← m2.readBytes b off ik.bytes))) = some v := by
    intro ik h
    simp only [bind, pure, Pure.pure, guard, failure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨blk1, hblk1, _, hguard, bs, hrb, bv, hdec, hvEq⟩ := h
    rw [hb1] at hblk1; cases hblk1
    exact ⟨freezeCleanBlock N blk, hb2, (), hguard, bs.map (cleanByte N),
      readBytes_freezeCleanBlock hb1 hb2 hrb, bv, decodeInt_map_cleanByte hdec, hvEq⟩
  unfold Sem.readVal at hr ⊢
  cases hut : ty.unqual with
  | array _ _ =>
    rw [hut] at hr; exact hr
  | «int» ik =>
    rw [hut] at hr
    simpa [CTy.intKind?, CTy.unqual] using hIntBranch (ik := ik) (by simpa [CTy.intKind?, CTy.unqual] using hr)
  | enumTy _ isU =>
    rw [hut] at hr
    simpa [CTy.intKind?, CTy.unqual] using
      hIntBranch (ik := if isU then .u32 else .i32) (by simpa [CTy.intKind?, CTy.unqual] using hr)
  | ptr _ =>
    rw [hut] at hr
    simp only [bind, pure, Pure.pure, guard, failure, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨blk1, hblk1, _, hguard, bs, hrb, dp, hdp, hret⟩ := hr
    rw [hb1] at hblk1; cases hblk1
    have hlt : ∀ pb po, dp = .ptr pb po → pb < N := by
      intro pb po heq; subst heq; simp only [Option.some.injEq] at hret; subst v; exact hvin
    exact ⟨freezeCleanBlock N blk, hb2, (), hguard, bs.map (cleanByte N),
      readBytes_freezeCleanBlock hb1 hb2 hrb, dp, decodePtr_map_cleanByte hdp hlt, hret⟩
  | fnPtr _ _ _ =>
    rw [hut] at hr
    simp only [bind, pure, Pure.pure, guard, failure, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨blk1, hblk1, _, hguard, bs, hrb, dp, hdp, hret⟩ := hr
    rw [hb1] at hblk1; cases hblk1
    have hlt : ∀ pb po, dp = .ptr pb po → pb < N := by
      intro pb po heq; subst heq; cases hret
    exact ⟨freezeCleanBlock N blk, hb2, (), hguard, bs.map (cleanByte N),
      readBytes_freezeCleanBlock hb1 hb2 hrb, dp, decodePtr_map_cleanByte hdp hlt, hret⟩
  | vaList =>
    rw [hut] at hr
    simp only [bind, pure, Pure.pure, guard, failure, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨bs, hrb, _, hguard, hvEq⟩ := hr
    have hall : bs.all (· == MemByte.byte 1) = true := by
      split at hguard
      · assumption
      · cases hguard
    exact ⟨bs.map (cleanByte N), readBytes_freezeCleanBlock hb1 hb2 hrb, (),
      by simp [list_all_byte_map_cleanByte hall], hvEq⟩
  | bool =>
    rw [hut] at hr
    simp only [bind, pure, Pure.pure, guard, failure, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨bs, hrb, bv, hdec, _, hguard, hvEq⟩ := hr
    exact ⟨bs.map (cleanByte N), readBytes_freezeCleanBlock hb1 hb2 hrb, bv,
      decodeInt_map_cleanByte hdec, (), hguard, hvEq⟩
  | bitField base w sh =>
    rw [hut] at hr
    simp only [bind, pure, Pure.pure, guard, failure] at hr ⊢
    split at hr
    · simp only [↓reduceIte, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨ik, hik, _, hguard, bs, hrb, raw, hgo, hret⟩ := hr
      exact ⟨ik, hik, (), hguard, bs.map (cleanByte N), readBytes_freezeCleanBlock hb1 hb2 hrb,
        raw, decodeInt_go_map_cleanByte 0 0 bs raw hgo, hret⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨ik, hik, _, hguard, bs, hrb, raw, hgo, hret⟩ := hr
      exact ⟨ik, hik, (), hguard, bs.map (cleanByte N), readBytes_freezeCleanBlock hb1 hb2 hrb,
        raw, decodeInt_go_map_cleanByte 0 0 bs raw hgo, hret⟩
  | flt fk =>
    rw [hut] at hr; dsimp only at hr ⊢
    cases hik : fltIntKind? fk with
    | none => rw [hik] at hr; cases hr
    | some ik =>
      rw [hik] at hr
      simpa using hIntBranch (ik := ik) (by simpa using hr)
  | _ => rw [hut] at hr; cases hr

private theorem arrBlk_int_freezeClean {N : Nat} {tags : TypeEnv} {el : CTy} {k : IntKind}
    {len : Nat} {blk : Block} (hun : el.unqual = .int k)
    (h : ArrBlk tags el len blk) : ArrBlk tags el len (freezeCleanBlock N blk) := by
  refine ⟨h.1, fun i hi m' b' hm' => ?_⟩
  obtain ⟨v, hv⟩ := h.2 i hi (memOfBlock b' blk) b' (memOfBlock_blocks b' blk)
  have hvin : ValIn (· < N) v := by
    let off0 : Int64 := Int64.ofInt ((i : Int) * (sizeofTy tags el : Int))
    have hv0 : Sem.readVal tags (memOfBlock b' blk) b' off0 el = some v := hv
    unfold Sem.readVal at hv0
    rw [hun] at hv0
    simp only [CTy.intKind?, CTy.unqual, bind, Option.bind, pure, Pure.pure, guard, failure,
      memOfBlock_blocks] at hv0
    cases hal : Mem.isAligned blk off0 k.align with
    | false => simp [hal] at hv0
    | true =>
      simp only [hal, ↓reduceIte] at hv0
      cases hrb : (memOfBlock b' blk).readBytes b' off0 k.bytes with
      | none => rw [hrb] at hv0; cases hv0
      | some bs =>
        rw [hrb] at hv0; dsimp only at hv0
        cases hdec : Mem.decodeInt k bs with
        | none => rw [hdec] at hv0; cases hv0
        | some bv => rw [hdec] at hv0; simp only [Option.some.injEq] at hv0; subst v; trivial
  exact ⟨v, readVal_freezeCleanBlock (memOfBlock_blocks b' blk) hm' hv hvin⟩

private theorem farr_int_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {b : BlockId}
    {el : CTy} {k : IntKind} {len : Nat} (hun : el.unqual = .int k)
    (h : FArr tags F b el len) : FArr tags (cleanPMem N F) b el len := by
  obtain ⟨blk, hFb, harr⟩ := h
  exact ⟨freezeCleanBlock N blk, by simp [cleanPMem, hFb], arrBlk_int_freezeClean hun harr⟩

private theorem fval_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {b : BlockId}
    {ty : CTy} {v : Val} (hvin : ValIn (· < N) v) (h : FVal tags F b ty v) :
    FVal tags (cleanPMem N F) b ty v := by
  obtain ⟨blk, hFb, hrd⟩ := h
  exact ⟨freezeCleanBlock N blk, by simp [cleanPMem, hFb], fun m' hm' =>
    readVal_freezeCleanBlock (memOfBlock_blocks b blk) hm'
      (hrd (memOfBlock b blk) (memOfBlock_blocks b blk)) hvin⟩

private theorem fbytes_freezeClean {N : Nat} {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : Libpsl.PslSafety.FBytes F b o n) : Libpsl.PslSafety.FBytes (cleanPMem N F) b o n := by
  obtain ⟨ho, blk, hFb, hsz, hby⟩ := h
  refine ⟨ho, freezeCleanBlock N blk, by simp [cleanPMem, hFb], hsz, fun j hj => ?_⟩
  obtain ⟨u, hu⟩ := hby j hj
  exact ⟨u, by simp [freezeCleanBlock, hu, cleanByte]⟩

private theorem fstr_freezeClean {N : Nat} {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : C99.Logic.FStr F b o n) : C99.Logic.FStr (cleanPMem N F) b o n := by
  obtain ⟨ho, blk, hFb, hsz, hnz, hz⟩ := h
  refine ⟨ho, freezeCleanBlock N blk, by simp [cleanPMem, hFb], hsz, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hu0⟩ := hnz i hi
    exact ⟨u, by simp [freezeCleanBlock, hu, cleanByte], hu0⟩
  · simp [freezeCleanBlock, hz, cleanByte]

private theorem pslCStr_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {b : BlockId}
    {el : CTy} {o : Int} {n : Nat} (h : Libpsl.PslSafety.PslCStr tags F b el o n) :
    Libpsl.PslSafety.PslCStr tags (cleanPMem N F) b el o n :=
  ⟨fstr_freezeClean h.fstr⟩

private theorem fobj_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {b : BlockId}
    {L : SLayout} {vals : String → Option Val}
    (h : FObj tags F b L vals)
    (hvals : ∀ f x, vals f = some x → ValIn (· < N) x) :
    FObj tags (cleanPMem N F) b L vals := by
  obtain ⟨blk, hFb, hsz, hal, hok, hrd⟩ := h
  exact ⟨freezeCleanBlock N blk, by simp [cleanPMem, hFb], hsz, hal, hok,
    fun o f ty x hcell hx m' hm' =>
      readVal_freezeCleanBlock (memOfBlock_blocks b blk) hm'
        (hrd o f ty x hcell hx (memOfBlock b blk) (memOfBlock_blocks b blk))
        (hvals f x hx)⟩

private theorem fobj_restrict {tags : TypeEnv} {F : PMem} {b : BlockId}
    {L : SLayout} {vals vals' : String → Option Val}
    (h : FObj tags F b L vals)
    (hsub : ∀ f x, vals' f = some x → vals f = some x) :
    FObj tags F b L vals' := by
  obtain ⟨blk, hFb, hsz, hal, hok, hrd⟩ := h
  exact ⟨blk, hFb, hsz, hal, hok, fun o f ty x hcell hx => hrd o f ty x hcell (hsub f x hx)⟩

private theorem entryRO_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {eb : BlockId}
    (hdom : ∀ b blk, F b = some blk → b < N)
    (h : Libpsl.PslSafety.EntryRO tags F eb) :
    Libpsl.PslSafety.EntryRO tags (cleanPMem N F) eb := by
  obtain ⟨evals, lb, lo, elen, nl, fl, hobj, hlbl, hlen, hnl, hfl, hby⟩ := h
  have hlbLt : lb < N := by
    obtain ⟨_, blk, hFlb, _, _⟩ := hby; exact hdom lb blk hFlb
  let evals' : String → Option Val := fun f =>
    if f = "label" then some (.ptr lb (Int64.ofInt lo))
    else if f = "length" then some (.int .u16 elen)
    else if f = "nlabels" then some (.int .u8 nl)
    else if f = "flags" then some (.int .u8 fl)
    else none
  have hobj' : FObj tags F eb Libpsl.PslSafety.entryL evals' := by
    refine fobj_restrict hobj fun f x hx => ?_
    dsimp only [evals'] at hx
    repeat (split at hx <;> try (cases hx; subst f; assumption))
    cases hx
  refine ⟨evals', lb, lo, elen, nl, fl, fobj_freezeClean hobj' (fun f x hx => ?_),
    by simp [evals'], by simp [evals'], by simp [evals'], by simp [evals'], fbytes_freezeClean hby⟩
  dsimp only [evals'] at hx
  split at hx
  · cases hx; exact hlbLt
  · split at hx
    · cases hx; trivial
    · split at hx
      · cases hx; trivial
      · split at hx
        · cases hx; trivial
        · cases hx

private theorem vectorRO_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem} {vb : BlockId}
    (hdom : ∀ b blk, F b = some blk → b < N)
    (h : Libpsl.PslSafety.VectorRO tags F vb) :
    Libpsl.PslSafety.VectorRO tags (cleanPMem N F) vb := by
  obtain ⟨vvals, ab, maxv, curv, entPtrs, hobj, hcmp, hent, hmax, hcur, hc0,
    ablk, hFa, hsz, hal, hitems⟩ := h
  have habLt : ab < N := hdom ab ablk hFa
  let vvals' : String → Option Val := fun f =>
    if f = "cmp" then some (.fnPtr "suffix_compare_array")
    else if f = "entry" then some (.ptr ab 0)
    else if f = "max" then some (.int .i32 maxv)
    else if f = "cur" then some (.int .i32 curv)
    else none
  have hobj' : FObj tags F vb Libpsl.PslSafety.vecL vvals' := by
    refine fobj_restrict hobj fun f x hx => ?_
    dsimp only [vvals'] at hx
    repeat (split at hx <;> try (cases hx; subst f; assumption))
    cases hx
  refine ⟨vvals', ab, maxv, curv, entPtrs, fobj_freezeClean hobj' (fun f x hx => ?_),
    by simp [vvals'], by simp [vvals'], by simp [vvals'], by simp [vvals'], hc0,
    freezeCleanBlock N ablk, by simp [cleanPMem, hFa], hsz, hal, fun i hi => ?_⟩
  · dsimp only [vvals'] at hx
    split at hx
    · cases hx; trivial
    · split at hx
      · cases hx; exact habLt
      · split at hx
        · cases hx; trivial
        · split at hx
          · cases hx; trivial
          · cases hx
  · obtain ⟨hrd, he⟩ := hitems i hi
    have hebLt : entPtrs i < N := by
      obtain ⟨_, _, _, _, _, _, ⟨eblk, hFe, _⟩, _⟩ := he
      exact hdom (entPtrs i) eblk hFe
    refine ⟨fun m' b' hm' => ?_, entryRO_freezeClean hdom he⟩
    exact readVal_freezeCleanBlock (memOfBlock_blocks b' ablk) hm'
      (hrd (memOfBlock b' ablk) b' (memOfBlock_blocks b' ablk)) hebLt

private theorem queryCtxOk_freezeClean {N : Nat} {tags : TypeEnv} {F : PMem}
    {bBuiltin pb : BlockId} {po : Int64}
    (hdom : ∀ b blk, F b = some blk → b < N)
    (h : Libpsl.PslSafety.QueryCtxOk tags bBuiltin pb po F) :
    Libpsl.PslSafety.QueryCtxOk tags bBuiltin pb po (cleanPMem N F) := by
  obtain ⟨rfl, rfl | ⟨vals, hobj, ⟨xns, hns⟩, ⟨xne, hne⟩, ⟨xnw, hnw⟩, hkind⟩⟩ := h
  · exact ⟨rfl, .inl rfl⟩
  · rcases hkind with ⟨db, dsz, hd, hdsz, harr⟩ | ⟨hd, hs⟩ | ⟨hd, vb, hs, hvec⟩
    · have hdbLt : db < N := by obtain ⟨dblk, hFd, _⟩ := harr; exact hdom db dblk hFd
      let vals' : String → Option Val := fun f =>
        if f = "dafsa" then some (.ptr db 0)
        else if f = "dafsa_size" then some (.int .u64 dsz)
        else if f = "nsuffixes" then some (.int .i32 xns)
        else if f = "nexceptions" then some (.int .i32 xne)
        else if f = "nwildcards" then some (.int .i32 xnw)
        else none
      have hobj' : FObj tags F pb Libpsl.PslSafety.ctxL vals' := by
        refine fobj_restrict hobj fun f x hx => ?_
        dsimp only [vals'] at hx
        repeat (split at hx <;> try (cases hx; subst f; assumption))
        cases hx
      refine ⟨rfl, .inr ⟨vals', fobj_freezeClean hobj' (fun f x hx => ?_),
        ⟨xns, by simp [vals']⟩, ⟨xne, by simp [vals']⟩, ⟨xnw, by simp [vals']⟩,
        .inl ⟨db, dsz, by simp [vals'], by simp [vals'], farr_int_freezeClean rfl harr⟩⟩⟩
      dsimp only [vals'] at hx
      split at hx
      · cases hx; exact hdbLt
      · split at hx
        · cases hx; trivial
        · split at hx
          · cases hx; trivial
          · split at hx
            · cases hx; trivial
            · split at hx
              · cases hx; trivial
              · cases hx
    · let vals' : String → Option Val := fun f =>
        if f = "dafsa" then some .null
        else if f = "suffixes" then some .null
        else if f = "nsuffixes" then some (.int .i32 xns)
        else if f = "nexceptions" then some (.int .i32 xne)
        else if f = "nwildcards" then some (.int .i32 xnw)
        else none
      have hobj' : FObj tags F pb Libpsl.PslSafety.ctxL vals' := by
        refine fobj_restrict hobj fun f x hx => ?_
        dsimp only [vals'] at hx
        repeat (split at hx <;> try (cases hx; subst f; assumption))
        cases hx
      refine ⟨rfl, .inr ⟨vals', fobj_freezeClean hobj' (fun f x hx => ?_),
        ⟨xns, by simp [vals']⟩, ⟨xne, by simp [vals']⟩, ⟨xnw, by simp [vals']⟩,
        .inr (.inl ⟨by simp [vals'], by simp [vals']⟩)⟩⟩
      dsimp only [vals'] at hx
      repeat (split at hx <;> try (cases hx; trivial))
      cases hx
    · have hvbLt : vb < N := by
        obtain ⟨_, _, _, _, _, ⟨vblk, hFv, _⟩, _⟩ := hvec
        exact hdom vb vblk hFv
      let vals' : String → Option Val := fun f =>
        if f = "dafsa" then some .null
        else if f = "suffixes" then some (.ptr vb 0)
        else if f = "nsuffixes" then some (.int .i32 xns)
        else if f = "nexceptions" then some (.int .i32 xne)
        else if f = "nwildcards" then some (.int .i32 xnw)
        else none
      have hobj' : FObj tags F pb Libpsl.PslSafety.ctxL vals' := by
        refine fobj_restrict hobj fun f x hx => ?_
        dsimp only [vals'] at hx
        repeat (split at hx <;> try (cases hx; subst f; assumption))
        cases hx
      refine ⟨rfl, .inr ⟨vals', fobj_freezeClean hobj' (fun f x hx => ?_),
        ⟨xns, by simp [vals']⟩, ⟨xne, by simp [vals']⟩, ⟨xnw, by simp [vals']⟩,
        .inr (.inr ⟨by simp [vals'], vb, by simp [vals'], vectorRO_freezeClean hdom hvec⟩)⟩⟩
      dsimp only [vals'] at hx
      split at hx
      · cases hx; trivial
      · split at hx
        · cases hx; exact hvbLt
        · repeat (split at hx <;> try (cases hx; trivial))
          cases hx

private theorem globals_freezeClean {N : Nat} {prog : Prog} {G : PMem} {bBuiltin : BlockId}
    (hL : Libpsl.LookupSafety.Globals prog G)
    (hLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :
    Libpsl.LookupSafety.Globals prog (cleanPMem N G) ∧
    Libpsl.PslSafety.LSGlobals prog (cleanPMem N G) bBuiltin ∧
    Libpsl.PslSafety.Globals prog (cleanPMem N G)
      (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨bt, tblk, hlk, hGt, harr⟩ := hL.table
    exact ⟨bt, freezeCleanBlock N tblk, hlk, by simp [cleanPMem, hGt],
      arrBlk_int_freezeClean rfl harr⟩
  · obtain ⟨bk, hlk, harr⟩ := hLS.kDafsa
    exact ⟨hLS.builtin, bk, hlk, farr_int_freezeClean rfl harr⟩
  · obtain ⟨bm, hlkM, hfM⟩ := hP.maxint
    obtain ⟨bNs, xNs, hlkNs, hfNs⟩ := hP.nsuffixes
    obtain ⟨bNe, xNe, hlkNe, hfNe⟩ := hP.nexceptions
    obtain ⟨bNw, xNw, hlkNw, hfNw⟩ := hP.nwildcards
    obtain ⟨bFt, xFt, hlkFt, hfFt⟩ := hP.file_time
    exact {
      maxint := ⟨bm, hlkM, fval_freezeClean trivial hfM⟩
      builtin := hP.builtin
      nsuffixes := ⟨bNs, xNs, hlkNs, fval_freezeClean trivial hfNs⟩
      nexceptions := ⟨bNe, xNe, hlkNe, fval_freezeClean trivial hfNe⟩
      nwildcards := ⟨bNw, xNw, hlkNw, fval_freezeClean trivial hfNw⟩
      file_time := ⟨bFt, xFt, hlkFt, fval_freezeClean trivial hfFt⟩
      sha1 := hP.sha1
      filename := hP.filename
      dist_filename := hP.dist_filename
    }

/-! ## 3. Global Environment Live Bounds & Concurrent Query Globals -/

private theorem initStatics_mem_eq_conc {staticBase strBase : Nat → UInt64}
    {prog0 : Prog} {gEnv : Env} {idx ns : Nat} {m m' : Mem}
    {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics staticBase strBase prog0 gEnv idx ns m acc fns =
      some (acc', m')) : m' = m := by
  induction fns generalizing idx ns m m' acc acc' with
  | nil =>
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
    exact hinit.2.symm
  | cons f rest ih =>
    unfold initProg.initStatics at hinit
    rw [hno f (.head _)] at hinit
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
    exact ih (fun g hg => hno g (.tail _ hg)) hinit

private theorem list_lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β}
    (hnodup : (l.map Prod.fst).Nodup) (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1; simp [List.lookup]
    · have hne : k ≠ k' := fun heq => hnodup.1 ⟨(k, v), h2, heq⟩
      simp [List.lookup, beq_false_of_ne hne, ih hnodup.2 h2]

private theorem resolveDeclTy_isReadOnly (ty : CTy) (iv? : Option InitVal) :
    (resolveDeclTy ty iv?).isReadOnly = ty.isReadOnly := by
  cases ty with
  | array el len =>
    cases len with
    | some _ => cases iv? <;> simp [resolveDeclTy, CTy.isReadOnly]
    | none =>
      cases iv? with
      | none => simp [resolveDeclTy, CTy.isReadOnly]
      | some iv =>
        cases iv with
        | expr e => cases e <;> simp [resolveDeclTy, CTy.isReadOnly]
        | list _ | intSeq _ _ | field _ _ => simp [resolveDeclTy, CTy.isReadOnly]
  | _ => cases iv? <;> simp [resolveDeclTy, CTy.isReadOnly]

private theorem allocVarInit_block_info {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl}
    {bid : BlockId} {ty : CTy}
    (hinit : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧
      (d.ty.isReadOnly = true → blk.perm = .ro) := by
  have hres := resolveDeclTy_isReadOnly d.ty d.init?
  cases hi : d.init? with
  | none =>
    obtain ⟨blk, hblk, hkind, hperm⟩ := allocVarInit_noInit_block hi hinit
    exact ⟨blk, hblk, hkind, fun hro => hperm.mpr (by simpa [hi] using hres.trans hro)⟩
  | some iv =>
    obtain ⟨m1, m2, ns1, halloc, hwrite, _, hproj⟩ := allocVarInit_writeInitVal hi hinit
    obtain ⟨blk, hblk, hkind, _⟩ := allocChecked_new_block halloc
    obtain ⟨blk', hblk', hmeta⟩ := writeInitVal_preserves_metadata hwrite blk hblk
    rcases hmeta with ⟨_, _, _, hkind', _⟩
    by_cases hro : d.ty.isReadOnly = true
    · have hro' : (resolveDeclTy d.ty (some iv)).isReadOnly = true := by
        simpa [hi] using hres.trans hro
      have hproj' : m'.blocks bid = some { blk' with perm := .ro } := by
        rw [hproj, hi, hro', hblk']; rfl
      exact ⟨{ blk' with perm := .ro }, hproj', by simpa [hkind'] using hkind, fun _ => rfl⟩
    · have hroF : d.ty.isReadOnly = false := Bool.eq_false_iff.mpr hro
      have hro' : (resolveDeclTy d.ty (some iv)).isReadOnly = false := by
        simpa [hi] using hres.trans hroF
      have hproj' : m'.blocks bid = some blk' := by rw [hproj, hi, hro', hblk']; rfl
      exact ⟨blk', hproj', by simpa [hkind'] using hkind, fun h => absurd h hro⟩

private theorem initGlobs_entries_info {prog : Prog} {gb lb : Nat → UInt64}
    {idx ns ns' : Nat} {env env' : Env} {m m' : Mem} {items : List (Linkage × VarDecl)}
    (hnodup : (items.map (·.2.name) ++ env.map Prod.fst).Nodup)
    (hinit : initProg.initGlobs gb lb prog idx ns env m items = some (env', m', ns')) :
    (env'.map Prod.fst).Nodup ∧
    ∀ x b ty, (x, b, ty) ∈ env' →
      ((x, b, ty) ∈ env ∧ ∀ blk, m.blocks b = some blk → m'.blocks b = some blk) ∨
      ∃ link d blk, (link, d) ∈ items ∧ d.name = x ∧
        m'.blocks b = some blk ∧ blk.kind = .global ∧
        (d.ty.isReadOnly = true → blk.perm = .ro) := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
    simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨rfl, rfl, rfl⟩ := hinit
    simp only [List.map_nil, List.nil_append] at hnodup
    exact ⟨hnodup, fun x b ty hm => .inl ⟨hm, fun _ h => h⟩⟩
  | cons item rest ih =>
    rcases item with ⟨link, d⟩
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append] at hnodup
    unfold initProg.initGlobs at hinit
    simp only [bind, Option.bind] at hinit
    split at hinit
    · obtain ⟨hnd, hall⟩ := ih hnodup.2 hinit
      refine ⟨hnd, fun x b ty hm => ?_⟩
      rcases hall x b ty hm with h1 | ⟨lk, d', blk, hmem, hrest⟩
      · exact .inl h1
      · exact .inr ⟨lk, d', blk, .tail _ hmem, hrest⟩
    · split at hinit
      · cases hinit
      · next res halloc =>
        rcases res with ⟨bid, ty0, m1, ns1⟩
        obtain ⟨blk0, hblk0, hk0, hro0⟩ := allocVarInit_block_info halloc
        have hndNext : (rest.map (·.2.name) ++ ((d.name, bid, ty0) :: env).map Prod.fst).Nodup := by
          have h1 : (rest.map (·.2.name) ++ env.map Prod.fst).Nodup := hnodup.2
          have h2 : d.name ∉ rest.map (·.2.name) := fun hm => hnodup.1 (.inl hm)
          have h3 : d.name ∉ env.map Prod.fst := fun hm => hnodup.1 (.inr hm)
          simp only [List.map_cons]
          exact List.nodup_append.mpr
            ⟨(List.nodup_append.mp h1).1, List.nodup_cons.mpr ⟨h3, (List.nodup_append.mp h1).2.1⟩,
              fun a ha b hb => by
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact fun heq => h2 (heq ▸ ha)
                · exact (List.nodup_append.mp h1).2.2 a ha b hb'⟩
        obtain ⟨hnd, hall⟩ := ih hndNext hinit
        refine ⟨hnd, fun x b ty hm => ?_⟩
        rcases hall x b ty hm with ⟨hm1, hpres1⟩ | ⟨lk, d', blk, hmem, hrest⟩
        · rcases List.mem_cons.mp hm1 with hhd | htl
          · cases hhd
            exact .inr ⟨link, d, blk0, .head _, rfl, hpres1 blk0 hblk0, hk0, hro0⟩
          · exact .inl ⟨htl, fun blk hmb => hpres1 blk (allocVarInit_preserves_block hmb halloc)⟩
        · exact .inr ⟨lk, d', blk, .tail _ hmem, hrest⟩

/-- Every global binding in `gEnv` (and `p.fnStatics sym ++ p.globalEnv`) stays live in `m`,
hence strictly below `m.nextBlock`, under `ApiGlobalsKept` and `ErrnoGlobal4`. -/
private theorem initProg_envs_lt_nextBlock {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Stdio.OpenStream} {view : ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0))
    (hview : ApiViewBound p m0 os0 isOpen view)
    (hkept : ApiGlobalsKept p m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    EnvIn (· < m.nextBlock) gEnv ∧
    ∀ sym, EnvIn (· < m.nextBlock) (p.fnStatics sym ++ p.globalEnv) := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, hs, rfl, hm02, hosE, hgenv, hglobs⟩ :=
    initProg_stages init
  have hm01 : m0 = m1 := hm02.trans (initStatics_mem_eq_conc allFiles_noStatics hs)
  have hst : ∀ sym, p.fnStatics sym = [] := fun sym => initialized_static_env_empty init
  have hnames : (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) =
      ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"] := by
    rw [linked_globalEntries, List.map_append, psl_globalNames]; rfl
  have hnodup : ((progOfTUs Libpsl.allFiles).globals.map (·.2.name) ++
      [("errno", eBid, CTy.int .i32)].map Prod.fst).Nodup := by
    rw [hnames]; simp only [List.map_cons, List.map_nil]; decide
  obtain ⟨hndEnv, hall⟩ := initGlobs_entries_info hnodup hg
  have henvIn : EnvIn (· < m.nextBlock) gEnv := by
    intro x b ty hmem
    rcases hall x b ty hmem with ⟨hm0, _⟩ | ⟨link, d, blk, hdMem, rfl, hmb1, hkind, hro⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm0
      obtain ⟨_, rfl, _⟩ := hm0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, herrEq⟩ := hview
      obtain ⟨eblk, hmeb, _, _, _⟩ := he4
      rw [herrEq, hosE] at hmeb
      exact lt_nextBlock_of_some hmeb
    · have hmb0 : m0.blocks b = some blk := hm01 ▸ hmb1
      by_cases hroD : d.ty.isReadOnly = true
      · exact lt_nextBlock_of_some (hkept.1 b blk hmb0 hkind (hro hroD))
      · have hroF : d.ty.isReadOnly = false := Bool.eq_false_iff.mpr hroD
        have hlk : p.globalEnv.lookup d.name = some (b, ty) := by
          rw [hgenv]; exact list_lookup_of_mem_nodup hndEnv hmem
        have hpriv : PrivateStaticScalarBlock p b := by
          have hdMem' := hdMem
          rw [linked_globalEntries, psl_globalEntries] at hdMem'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdMem'
          rcases hdMem' with h | h | h | h | h | h | h | h | h | h | h <;> cases h
          · simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table, CTy.isReadOnly] at hroF
          · simp [pslTU_global_kDafsa, CTy.isReadOnly] at hroF
          · exact ⟨_, ty, hglobs ▸ hdMem, by rfl, hroF, hlk⟩
          · exact ⟨_, ty, hglobs ▸ hdMem, by rfl, hroF, hlk⟩
          · exact ⟨_, ty, hglobs ▸ hdMem, by rfl, hroF, hlk⟩
          · exact ⟨_, ty, hglobs ▸ hdMem, by rfl, hroF, hlk⟩
          · simp [pslTU_global__psl_sha1_checksum, CTy.isReadOnly] at hroF
          · simp [pslTU_global__psl_filename, CTy.isReadOnly] at hroF
          · simp [pslTU_global_builtin_psl, CTy.isReadOnly] at hroF
          · simp [pslTU_global__psl_dist_filename, CTy.isReadOnly] at hroF
          · simp [pslTU_global_maxint, CTy.isReadOnly] at hroF
        exact lt_nextBlock_of_some (hkept.2 b blk hpriv hmb0)
  exact ⟨henvIn, fun sym => by rw [hst sym, List.nil_append, hgenv]; exact henvIn⟩

private theorem arrBlk_of_tableReady_conc {tags : TypeEnv} {m : Mem} {bt : BlockId} {blk : Block}
    (hb : m.blocks bt = some blk) (ht : TableReady m bt) :
    ArrBlk tags (.const_ (.int .i8)) 16 blk := by
  obtain ⟨blk', hb', _, hhi, hby⟩ := ht
  rw [hb] at hb'; cases hb'
  have helSz : sizeofTy tags (.const_ (.int .i8)) = 1 :=
    sizeofTy_scalar tags (sk := .int .i8) rfl
  have hhi16 : 16 ≤ blk.size := by simp at hhi; omega
  refine ⟨by rw [helSz, Nat.mul_one]; exact hhi16, fun i hi m' b' hm' => ?_⟩
  rw [helSz, Int.ofNat_one, Int.mul_one]
  have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
    ofInt_off_toInt (n := blk.size) (by omega) (by omega) blk.sizeLt
  have hal : Mem.isAligned blk (Int64.ofInt (i : Int)) IntKind.i8.align = true := by
    rw [isAligned_iff]; exact ⟨by rw [hto]; omega, by decide, Nat.mod_one _⟩
  have hbytes1 : IntKind.i8.bytes = 1 := rfl
  have hin : Mem.inBounds blk (Int64.ofInt (i : Int)) IntKind.i8.bytes = true := by
    rw [hbytes1, inBounds_iff]; exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
  obtain ⟨bv, hrd⟩ := readVal_int_of_bytes tags hm' hal hin (fun j hj => by
    rw [hbytes1] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [hto] using hby i hi)
  exact ⟨.int .i8 bv, by unfold Sem.readVal; exact hrd⟩

private theorem fval_of_readVal_conc {tags : TypeEnv} {G : PMem} {m0 : Mem} {b : BlockId}
    {blk : Block} {ty : CTy} {v : Val}
    (hGb : G b = some blk) (hmb : m0.blocks b = some blk)
    (hrd : Sem.readVal tags m0 b 0 ty = some v) :
    FVal tags G b ty v :=
  ⟨blk, hGb, fun _ hm' => (readVal_eq_of_block_eq (hm'.trans hmb.symm)).trans hrd⟩

/-- Extract the 7 read globals of `Libpsl.allFiles` into a persistent heaplet `G` whose blocks
all lie inside `ConcurrentReadSourceBlock`, hence live in `m` and disjoint from `hidden0`. -/
private theorem init_concurrent_query_globals {ι : Type} {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Stdio.OpenStream} {view : ApiView} {handle : Val}
    {requests : ι → ConcurrentReadRequest} {os : ι → OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (htls : ConcurrentTLSPrivate prog m0 m handle requests os) :
    ∃ (bBuiltin : BlockId) (G : PMem),
      (∀ x, view.builtin x ↔ x = bBuiltin) ∧
      (∀ b blk, G b = some blk →
        m.blocks b = some blk ∧ ¬ (∃ j : ι, ConcurrentTLSCell (os j) b)) ∧
      Libpsl.LookupSafety.Globals prog G ∧
      Libpsl.PslSafety.LSGlobals prog G bBuiltin ∧
      Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => initialized_static_env_empty init
  obtain ⟨bBuilt, tyBuilt, _, hlkBuilt, _, _, _, _, hviewBuilt, _, _⟩ := hview
  obtain ⟨bBuilt', hlkBuiltTy⟩ := init_psl_builtin_ty init
  have hbBuiltEq : bBuilt' = bBuilt := by
    rw [hst "psl_builtin", List.nil_append] at hlkBuilt
    rw [hlkBuiltTy] at hlkBuilt; cases hlkBuilt; rfl
  subst hbBuiltEq
  have hbuiltAll : ∀ f, (prog.fnStatics f ++ prog.globalEnv).lookup "builtin_psl" =
      some (bBuilt', Libpsl.PslSafety.builtinTy) := fun f => by
    rw [hst f, List.nil_append]; exact hlkBuiltTy
  obtain ⟨bt, _, tblk, hlkT, _, _, hbt0, htk, htp, htReady⟩ := linked_init_table_env init
  obtain ⟨bk, kblk, hlkK, hbk0, hkk, hkp, hkArr⟩ := init_psl_kDafsa init
  obtain ⟨bm, mblk, hlkM, hbm0, hmk, hmp, hmRd⟩ := init_psl_maxint init
  obtain ⟨bNs, blkNs, hlkNs, hprivNs, _, hbNs0, hkNs, hpNs, hrdNs⟩ := init_psl_nsuffixes init
  obtain ⟨bNe, blkNe, hlkNe, hprivNe, _, hbNe0, hkNe, hpNe, hrdNe⟩ := init_psl_nexceptions init
  obtain ⟨bNw, blkNw, hlkNw, hprivNw, _, hbNw0, hkNw, hpNw, hrdNw⟩ := init_psl_nwildcards init
  obtain ⟨bFt, blkFt, hlkFt, hprivFt, _, hbFt0, hkFt, hpFt, hrdFt⟩ := init_psl_file_time init
  obtain ⟨bSha, tySha, hlkSha, htySha, _, _, _, _, _⟩ := init_sha1_cstring init
  obtain ⟨bFn, tyFn, hlkFn, htyFn, _, _, _, _, _⟩ := init_filename_cstring init
  obtain ⟨bDf, tyDf, hlkDf, htyDf, _, _, _, _, _⟩ := dist_init_cstring init
  have hpt := VCGen.Call.initProg_progOfTUs init
  let gBlks : List BlockId := [bt, bk, bm, bNs, bNe, bNw, bFt]
  let G : PMem := fun b => if b ∈ gBlks then m0.blocks b else none
  have hGin : ∀ b, b ∈ gBlks → G b = m0.blocks b := fun b hb => by simp [G, hb]
  refine ⟨bBuilt', G, hviewBuilt, ?_, ?_, ?_, ?_⟩
  · intro b blk hGb
    simp only [G] at hGb
    split at hGb
    · rename_i hmem
      simp only [gBlks, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hbt0] at hGb; cases hGb
        exact ⟨hkept.1 b tblk hbt0 htk htp,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inl ⟨tblk, hbt0, htk, htp⟩)⟩
      · rw [hbk0] at hGb; cases hGb
        exact ⟨hkept.1 b kblk hbk0 hkk hkp,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inl ⟨kblk, hbk0, hkk, hkp⟩)⟩
      · rw [hbm0] at hGb; cases hGb
        exact ⟨hkept.1 b mblk hbm0 hmk hmp,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inl ⟨mblk, hbm0, hmk, hmp⟩)⟩
      · rw [hbNs0] at hGb; cases hGb
        exact ⟨hkept.2 b blkNs hprivNs hbNs0,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inr (.inl ⟨hprivNs, blkNs, hbNs0, hkNs, hpNs⟩))⟩
      · rw [hbNe0] at hGb; cases hGb
        exact ⟨hkept.2 b blkNe hprivNe hbNe0,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inr (.inl ⟨hprivNe, blkNe, hbNe0, hkNe, hpNe⟩))⟩
      · rw [hbNw0] at hGb; cases hGb
        exact ⟨hkept.2 b blkNw hprivNw hbNw0,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inr (.inl ⟨hprivNw, blkNw, hbNw0, hkNw, hpNw⟩))⟩
      · rw [hbFt0] at hGb; cases hGb
        exact ⟨hkept.2 b blkFt hprivFt hbFt0,
          fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj (.inr (.inl ⟨hprivFt, blkFt, hbFt0, hkFt, hpFt⟩))⟩
    · cases hGb
  · refine ⟨bt, tblk, by rw [hst, List.nil_append]; exact hlkT,
      by rw [hGin bt (by simp [gBlks])]; exact hbt0, arrBlk_of_tableReady_conc hbt0 htReady⟩
  · refine ⟨hbuiltAll "lookup_suffix", bk, by rw [hst, List.nil_append]; exact hlkK,
      ⟨kblk, by rw [hGin bk (by simp [gBlks])]; exact hbk0, hkArr⟩⟩
  · refine {
      maxint := ⟨bm, by rw [hst, List.nil_append]; exact hlkM,
        fval_of_readVal_conc (by rw [hGin bm (by simp [gBlks])]; exact hbm0) hbm0 hmRd⟩
      builtin := fun f _ => hbuiltAll f
      nsuffixes := ⟨bNs, BitVec.ofInt 32 10231, by rw [hst, List.nil_append]; exact hlkNs,
        fval_of_readVal_conc (by rw [hGin bNs (by simp [gBlks])]; exact hbNs0) hbNs0 hrdNs⟩
      nexceptions := ⟨bNe, BitVec.ofInt 32 8, by rw [hst, List.nil_append]; exact hlkNe,
        fval_of_readVal_conc (by rw [hGin bNe (by simp [gBlks])]; exact hbNe0) hbNe0 hrdNe⟩
      nwildcards := ⟨bNw, BitVec.ofInt 32 281, by rw [hst, List.nil_append]; exact hlkNw,
        fval_of_readVal_conc (by rw [hGin bNw (by simp [gBlks])]; exact hbNw0) hbNw0 hrdNw⟩
      file_time := ⟨bFt, BitVec.ofInt 64 1784989194, by rw [hst, List.nil_append]; exact hlkFt,
        fval_of_readVal_conc (by rw [hGin bFt (by simp [gBlks])]; exact hbFt0) hbFt0 hrdFt⟩
      sha1 := ⟨bSha, by
        rw [hst, List.nil_append, hpt.2.2.2]
        have hlen : builtinSha1String.utf8ByteSize + 1 = 41 := by decide
        simpa [htySha, hlen] using hlkSha⟩
      filename := ⟨bFn, by
        rw [hst, List.nil_append, hpt.2.2.2]
        have hlen : builtinFilenameString.utf8ByteSize + 1 = 23 := by decide
        simpa [htyFn, hlen] using hlkFn⟩
      dist_filename := ⟨bDf, by
        rw [hst, List.nil_append, hpt.2.2.2]
        simpa [htyDf] using hlkDf⟩
    }

/-! ## 4. Concurrent Read Arguments Bounds & Solo Shadow Adequacy -/

private theorem contextValid_ptr_lt_nextBlock {p : Prog} {m0 m : Mem} {os0 : OSState}
    {isOpen : Stdio.OpenStream} {baseView view : ApiView} {b : BlockId} {o : Int64}
    (hview : ApiViewBound p m0 os0 isOpen baseView)
    (hbuiltEq : view.builtin = baseView.builtin)
    (hkept : ApiGlobalsKept p m0 m)
    (hctx : contextValid p.tags view m (.ptr b o)) : b < m.nextBlock := by
  rcases hctx with ⟨b', hptr, hbi⟩ | ⟨⟨cb, cblk, hptr, hmcb, _, _, _⟩, _⟩
  · cases hptr
    obtain ⟨bBi, _, blkBi, _, hm0Bi, hkBi, hpBi, _, hBiView, _, _⟩ := hview
    have hbEq : b = bBi := (hBiView b).mp (hbuiltEq ▸ hbi)
    subst hbEq
    exact lt_nextBlock_of_some (hkept.1 b blkBi hm0Bi hkBi hpBi)
  · cases hptr
    exact lt_nextBlock_of_some hmcb

private theorem cString_ptr_lt_nextBlock {m : Mem} {b : BlockId} {o : Int64}
    (hcs : CString m (.ptr b o)) : b < m.nextBlock := by
  obtain ⟨b', o', _, hptr, hlen⟩ := hcs
  cases hptr
  unfold Mem.strlenAt at hlen
  cases hb : m.blocks b with
  | none => rw [hb] at hlen; cases hlen
  | some blk => exact lt_nextBlock_of_some hb

private theorem concurrent_read_entry_args_lt_nextBlock {p : Prog} {m0 m : Mem} {os0 : OSState}
    {isOpen : Stdio.OpenStream} {baseView view : ApiView} {handle : Val}
    {req : ConcurrentReadRequest}
    (hview : ApiViewBound p m0 os0 isOpen baseView)
    (hbuiltEq : view.builtin = baseView.builtin)
    (hkept : ApiGlobalsKept p m0 m)
    (hentry : ConcurrentReadEntry p view m handle req) :
    ∀ a ∈ req.args, ValIn (· < m.nextBlock) a := by
  obtain ⟨hmem, _, _, hpre, htyped⟩ := hentry
  simp only [concurrentReadContracts, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlen := htyped.1
  rcases hmem with h | h | h | h | h | h | h | h
  · -- `psl_suffix_count`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_count_contract, pslTU_fn_psl_suffix_count] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_count_contract, pslTU_fn_psl_suffix_count]))
    have hpre' : pv = .null ∨ contextValid p.tags view m pv := by simpa [psl_suffix_count_contract] using hpre
    intro a ha; simp only [List.mem_singleton] at ha; subst ha
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · trivial
    · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.resolve_left (by simp))
  · -- `psl_suffix_exception_count`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_exception_count_contract, pslTU_fn_psl_suffix_exception_count] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_exception_count_contract, pslTU_fn_psl_suffix_exception_count]))
    have hpre' : pv = .null ∨ contextValid p.tags view m pv := by simpa [psl_suffix_exception_count_contract] using hpre
    intro a ha; simp only [List.mem_singleton] at ha; subst ha
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · trivial
    · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.resolve_left (by simp))
  · -- `psl_suffix_wildcard_count`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_wildcard_count_contract, pslTU_fn_psl_suffix_wildcard_count] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_wildcard_count_contract, pslTU_fn_psl_suffix_wildcard_count]))
    have hpre' : pv = .null ∨ contextValid p.tags view m pv := by simpa [psl_suffix_wildcard_count_contract] using hpre
    intro a ha; simp only [List.mem_singleton] at ha; subst ha
    rcases hpv with rfl | ⟨pb, po, rfl⟩
    · trivial
    · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.resolve_left (by simp))
  · -- `psl_is_public_suffix`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
    have hpre' : (pv = .null ∨ contextValid p.tags view m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_is_public_suffix_contract] using hpre
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases hpv with rfl | ⟨pb, po, rfl⟩
      · trivial
      · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.1.resolve_left (by simp))
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.resolve_left (by simp))
  · -- `psl_is_public_suffix2`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | ⟨tv, _ | _⟩⟩⟩ <;>
      try (simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    obtain ⟨_, rfl⟩ := valHasCTy_i32_cases (htyped.2 (.int .i32) tv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    have hpre' : (pv = .null ∨ contextValid p.tags view m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_is_public_suffix2_contract] using hpre
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rcases hpv with rfl | ⟨pb, po, rfl⟩
      · trivial
      · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.1.resolve_left (by simp))
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.resolve_left (by simp))
    · trivial
  · -- `psl_unregistrable_domain`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain]))
    have hpre' : (pv = .null ∨ contextValid p.tags view m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_unregistrable_domain_contract] using hpre
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases hpv with rfl | ⟨pb, po, rfl⟩
      · trivial
      · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.1.resolve_left (by simp))
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.resolve_left (by simp))
  · -- `psl_registrable_domain`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain]))
    have hpre' : (pv = .null ∨ contextValid p.tags view m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_registrable_domain_contract] using hpre
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases hpv with rfl | ⟨pb, po, rfl⟩
      · trivial
      · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.1.resolve_left (by simp))
    · rcases hdv with rfl | ⟨b, o, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.resolve_left (by simp))
  · -- `psl_is_cookie_domain_acceptable`
    rw [h] at hlen hpre htyped
    rcases req with ⟨c, args⟩; dsimp only at h hlen hpre htyped; subst h
    rcases args with _ | ⟨pv, _ | ⟨hv, _ | ⟨cv, _ | _⟩⟩⟩ <;>
      try (simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hhv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP hv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hcv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP cv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hpre' : (pv = .null ∨ contextValid p.tags view m pv) ∧
        (hv = .null ∨ CString m hv) ∧ (cv = .null ∨ CString m cv) := by
      simpa [psl_is_cookie_domain_acceptable_contract] using hpre
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rcases hpv with rfl | ⟨pb, po, rfl⟩
      · trivial
      · exact contextValid_ptr_lt_nextBlock hview hbuiltEq hkept (hpre'.1.resolve_left (by simp))
    · rcases hhv with rfl | ⟨bh, oh, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.1.resolve_left (by simp))
    · rcases hcv with rfl | ⟨bc, oc, rfl⟩
      · trivial
      · exact cString_ptr_lt_nextBlock (hpre'.2.2.resolve_left (by simp))

/-- Memory obtained by removing `hidden0` blocks without freezing. -/
private noncomputable def hideBlocks (hidden0 : BlockId → Prop) (m : Mem) : Mem :=
  open Classical in
  { m with
    blocks := fun b => if hidden0 b then none else m.blocks b
    fresh := fun b hge => by
      split
      · rfl
      · exact m.fresh b hge }

private theorem cleanPMem_hideBlocks_eq_frameOutside (hidden0 : BlockId → Prop) (m : Mem) :
    cleanPMem m.nextBlock (hideBlocks hidden0 m).blocks =
      frameOutside (freezeCleanMem m.nextBlock hidden0 m)
        (fun b => ((freezeCleanMem m.nextBlock hidden0 m).blocks b).isNone) := by
  funext b
  classical
  by_cases hh : hidden0 b
  · have hnone : (freezeCleanMem m.nextBlock hidden0 m).blocks b = none := by
      simp [freezeCleanMem, hh]
    rw [frameOutside_of_allowed (by simp [hnone])]
    simp [cleanPMem, hideBlocks, hh]
  · cases hmb : m.blocks b with
    | none =>
      have hnone : (freezeCleanMem m.nextBlock hidden0 m).blocks b = none := by
        simp [freezeCleanMem, hh, hmb]
      rw [frameOutside_of_allowed (by simp [hnone])]
      simp [cleanPMem, hideBlocks, hh, hmb]
    | some blk =>
      have hsome : (freezeCleanMem m.nextBlock hidden0 m).blocks b =
          some (freezeCleanBlock m.nextBlock blk) := by
        simp [freezeCleanMem, hh, hmb]
      rw [frameOutside_of_not_allowed (by simp [hsome]), hsome]
      simp [cleanPMem, hideBlocks, hh, hmb]

/-- Generic adequacy wrapper under `shadowQueryExt = restrictExt pureQueryExt queryExtSyms`. -/
private theorem shadow_pure_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 ms0 : Mem} {os0 os : OSState}
    {fnName : String} {S : FnSpec} {args : List Val} {ss : RunState}
    {bBuiltin : BlockId} {G' : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hGlL : Libpsl.LookupSafety.Globals prog G')
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G' bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G' (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hG_ok : ∀ b blk, G' b = some blk → ms0.blocks b = some blk)
    (hf : Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)
      none prog.tags fnName = some S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv ms0 os fnName args = some ss)
    (g : S.ghost)
    (hSpre : S.pre g args PMem.empty)
    (hSro : S.ro g args (frameOutside ms0 (fun b => (ms0.blocks b).isNone)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig shadowQueryExt ss ∧
    ∀ ret ms' os', Star (Step prog strictPointerConfig shadowQueryExt) ss (.returned ret ms' os') →
      RetPost S g args (frameOutside ms0 (fun b => (ms0.blocks b).isNone)) ret ms' := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ queryExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver shadowQueryExt obs Q) G'
        (Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags) n :=
    fun obs Q hnr => psl_all47_pure_tableValid init pureQueryExt_is_pure
      (fun hm => hnr (List.mem_append_right _ hm)) hGlL hGlLS hGlP
  have hco : coerceCallArgs ms0 S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy ms0 htyped.1 hparamKind htyped.2
  let F0 := frameOutside ms0 (fun b => (ms0.blocks b).isNone)
  have hH : Holds ms0 PMem.empty F0 := holds_frameOutside (fun _ _ hb => by cases hb)
  have hGSub : PMem.Sub G' F0 := sub_frameOutside (fun b blk hb => by
    have hmb := hG_ok b blk hb
    exact ⟨hmb, by simp [hmb]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  exact tableValid_adequacy (cfg := strictPointerConfig) (ext := shadowQueryExt) (G := G')
    (Γ := Libpsl.PslSafety.Γ (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags)
    (f := fnName) (S := S) reserved hundefR hΓR hf hd rfl hco hSpre hSro hH hGSub hret

/-- Solo shadow execution of any of the 8 `concurrentReadContracts` in `freezeCleanMem` is safe
under `shadowQueryExt`, and any simulated return satisfies the original public API postcondition
in `finishMem`. -/
private theorem concurrent_read_entry_solo_safe {ι : Type} {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {baseView : ApiView} {handle : Val}
    {requests : ι → ConcurrentReadRequest} {os : ι → OSState} {views : ι → ApiView}
    {bBuiltin : BlockId} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hviews : ConcurrentViewsPrivate baseView views os)
    (htls : ConcurrentTLSPrivate prog m0 m handle requests os)
    (hviewBuilt : ∀ x, baseView.builtin x ↔ x = bBuiltin)
    (hG_ok : ∀ b blk, G b = some blk →
      m.blocks b = some blk ∧ ¬ (∃ j : ι, ConcurrentTLSCell (os j) b))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (i : ι) (hentry : ConcurrentReadEntry prog (views i) m handle (requests i))
    {ss : RunState}
    (hcs : callState prog gEnv
        (freezeCleanMem m.nextBlock (fun r => ∃ j : ι, ConcurrentTLSCell (os j) r) m)
        (os i) (requests i).contract.fnName (requests i).args = some ss) :
    Safe prog strictPointerConfig shadowQueryExt ss ∧
    ∀ ret_s ms' os_s' π' hidden_i finishMem,
      Star (Step prog strictPointerConfig shadowQueryExt) ss (.returned ret_s ms' os_s') →
      PoolMemSim m.nextBlock π' hidden_i ms' finishMem →
      (requests i).contract.post prog.tags (fun _ => False) (views i) m
        (requests i).args (mapVal π' ret_s) finishMem (views i) := by
  let hidden0 : BlockId → Prop := fun r => ∃ j : ι, ConcurrentTLSCell (os j) r
  let ms0 : Mem := freezeCleanMem m.nextBlock hidden0 m
  let mClean : Mem := hideBlocks hidden0 m
  let F0 : PMem := frameOutside ms0 (fun b => (ms0.blocks b).isNone)
  have hF0Eq : cleanPMem m.nextBlock mClean.blocks = F0 :=
    cleanPMem_hideBlocks_eq_frameOutside hidden0 m
  have hmCleanDom : ∀ b blk, mClean.blocks b = some blk → b < m.nextBlock := by
    intro b blk hb
    dsimp only [mClean, hideBlocks] at hb
    split at hb
    · cases hb
    · exact lt_nextBlock_of_some hb
  let G' : PMem := cleanPMem m.nextBlock G
  obtain ⟨hGlL', hGlLS', hGlP'⟩ := globals_freezeClean (N := m.nextBlock) hGlL hGlLS hGlP
  have hG'_ok : ∀ b blk, G' b = some blk → ms0.blocks b = some blk := by
    intro b blk hGb
    simp only [G', cleanPMem, Option.map_eq_some_iff] at hGb
    obtain ⟨blk0, hGb0, rfl⟩ := hGb
    obtain ⟨hmb0, hnh0⟩ := hG_ok b blk0 hGb0
    simp [ms0, freezeCleanMem, hidden0, hnh0, hmb0]
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hviBuilt : ∀ x, (views i).builtin x ↔ x = bBuiltin := fun x => by
    rw [(hviews i).1]; exact hviewBuilt x
  have hctxF0 : ∀ pb po, .ptr pb po = handle →
      contextValid prog.tags (views i) m (.ptr pb po) →
      Libpsl.PslSafety.QueryCtxOk prog.tags bBuiltin pb po F0 := by
    intro pb po hEqH hctx
    have hctxClean : contextValid prog.tags (views i) mClean (.ptr pb po) := by
      rcases hctx with hbi | hload
      · exact .inl hbi
      · refine .inr (loadedContextValid_of_sources_kept (fun b blk hsrc hmb => ?_) hload)
        have hnh : ¬ hidden0 b := fun ⟨j, hj⟩ => by
          rw [hEqH] at hsrc
          rcases hsrc with hcb | hlb
          · exact htls.2.2.2.2 j b hj (.inr (.inr (.inl hcb)))
          · exact htls.2.2.2.2 j b hj (.inr (.inr (.inr (.inl hlb))))
        simp [mClean, hideBlocks, hnh, hmb]
    have hokClean : Libpsl.PslSafety.QueryCtxOk prog.tags bBuiltin pb po mClean.blocks :=
      queryCtxOk_of_contextValid init hviBuilt (fun _ _ hb _ => hb)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb => hb) hctxClean
    rw [← hF0Eq]
    exact queryCtxOk_freezeClean hmCleanDom hokClean
  have hstrF0 : ∀ b o, .ptr b o ∈ (requests i).args → CString m (.ptr b o) →
      ∃ sn, Libpsl.PslSafety.PslCStr prog.tags F0 b (.int .i8) o.toInt sn := by
    intro b o hargMem hcsStr
    have hnh : ¬ hidden0 b := fun ⟨j, hj⟩ =>
      htls.2.2.2.2 j b hj (.inr (.inr (.inr (.inr (.inr ⟨i, .ptr b o, hargMem, rfl⟩)))))
    have hcsClean : CString mClean (.ptr b o) :=
      cString_of_block_kept (fun blk hb => by simp [mClean, hideBlocks, hnh, hb]) hcsStr
    obtain ⟨sn, hstrClean⟩ := pslCStr_of_cString (tags := prog.tags) (F := mClean.blocks)
      (fun _ hb => hb) hcsClean
    exact ⟨sn, hF0Eq ▸ pslCStr_freezeClean hstrClean⟩
  obtain ⟨hmem, hhead, _, hpre, htyped⟩ := hentry
  simp only [concurrentReadContracts, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlen := htyped.1
  rcases hmem with h | h | h | h | h | h | h | h
  · -- 1. `psl_suffix_count`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_count_contract, pslTU_fn_psl_suffix_count] at hlen)
    have hpre' : pv = .null ∨ contextValid prog.tags (views i) m pv := by
      simpa [psl_suffix_count_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_count_contract, pslTU_fn_psl_suffix_count]))
    have hGex : ∃ g : BlockId × Int64,
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).pre g [pv] PMem.empty ∧
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).ro g [pv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨(0, 0), ⟨.inl rfl, rfl⟩, fun hne => absurd rfl hne⟩
      · have hEqH : Val.ptr pb po = handle := by simpa using hhead
        exact ⟨(pb, po), ⟨.inr rfl, rfl⟩, fun _ => hctxF0 pb po hEqH (hpre'.resolve_left (by simp))⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.countSpec, Libpsl.PslSafety.pslP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_suffix_count_contract, mapVal]
  · -- 2. `psl_suffix_exception_count`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_exception_count_contract, pslTU_fn_psl_suffix_exception_count] at hlen)
    have hpre' : pv = .null ∨ contextValid prog.tags (views i) m pv := by
      simpa [psl_suffix_exception_count_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_exception_count_contract, pslTU_fn_psl_suffix_exception_count]))
    have hGex : ∃ g : BlockId × Int64,
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).pre g [pv] PMem.empty ∧
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).ro g [pv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨(0, 0), ⟨.inl rfl, rfl⟩, fun hne => absurd rfl hne⟩
      · have hEqH : Val.ptr pb po = handle := by simpa using hhead
        exact ⟨(pb, po), ⟨.inr rfl, rfl⟩, fun _ => hctxF0 pb po hEqH (hpre'.resolve_left (by simp))⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.countSpec, Libpsl.PslSafety.pslP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_suffix_exception_count_contract, mapVal]
  · -- 3. `psl_suffix_wildcard_count`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | _⟩ <;>
      try (simp [psl_suffix_wildcard_count_contract, pslTU_fn_psl_suffix_wildcard_count] at hlen)
    have hpre' : pv = .null ∨ contextValid prog.tags (views i) m pv := by
      simpa [psl_suffix_wildcard_count_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_suffix_wildcard_count_contract, pslTU_fn_psl_suffix_wildcard_count]))
    have hGex : ∃ g : BlockId × Int64,
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).pre g [pv] PMem.empty ∧
        (Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)).ro g [pv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · exact ⟨(0, 0), ⟨.inl rfl, rfl⟩, fun hne => absurd rfl hne⟩
      · have hEqH : Val.ptr pb po = handle := by simpa using hhead
        exact ⟨(pb, po), ⟨.inr rfl, rfl⟩, fun _ => hctxF0 pb po hEqH (hpre'.resolve_left (by simp))⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.countSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.countSpec, Libpsl.PslSafety.pslP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_suffix_wildcard_count_contract, mapVal]
  · -- 4. `psl_is_public_suffix`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix] at hlen)
    have hpre' : (pv = .null ∨ contextValid prog.tags (views i) m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_is_public_suffix_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix_contract, pslTU_fn_psl_is_public_suffix]))
    have hGex : ∃ g : Libpsl.PslSafety.PslG,
        (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).pre g [pv, dv] PMem.empty ∧
        (Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).ro g [pv, dv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · rcases hdv with rfl | ⟨b, o, rfl⟩
        · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun h _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
            ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun h _ => absurd rfl h⟩
      · rcases hdv with rfl | ⟨b, o, rfl⟩
        · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
            fun _ h => absurd rfl h⟩
        · have hEqH : Val.ptr pb po = handle := by simpa using hhead
          obtain ⟨sn, hstr⟩ := hstrF0 b o (by simp) (hpre'.2.resolve_left (by simp))
          exact ⟨⟨pb, po, b, o.toInt, sn⟩,
            ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ => ⟨hctxF0 pb po hEqH (hpre'.1.resolve_left (by simp)), hstr, trivial⟩⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.publicSuffixSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags)
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.publicSuffixSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_is_public_suffix_contract, mapVal]
  · -- 5. `psl_is_public_suffix2`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | ⟨tv, _ | _⟩⟩⟩ <;>
      try (simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2] at hlen)
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    obtain ⟨tyv, rfl⟩ := valHasCTy_i32_cases (htyped.2 (.int .i32) tv (by simp [psl_is_public_suffix2_contract, pslTU_fn_psl_is_public_suffix2]))
    have hpre' : (pv = .null ∨ contextValid prog.tags (views i) m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_is_public_suffix2_contract] using hpre
    have hGex : ∃ g : Libpsl.PslSafety.PslG,
        (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).pre g [pv, dv, .int .i32 tyv] PMem.empty ∧
        (Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).ro g [pv, dv, .int .i32 tyv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · rcases hdv with rfl | ⟨b, o, rfl⟩
        · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, tyv, rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun h _ => absurd rfl h⟩
        · exact ⟨⟨0, 0, b, o.toInt, 0⟩,
            ⟨⟨.null, .ptr b o, tyv, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun h _ => absurd rfl h⟩
      · rcases hdv with rfl | ⟨b, o, rfl⟩
        · exact ⟨⟨pb, po, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, tyv, rfl, .inr rfl, .inl rfl⟩, rfl⟩,
            fun _ h => absurd rfl h⟩
        · have hEqH : Val.ptr pb po = handle := by simpa using hhead
          obtain ⟨sn, hstr⟩ := hstrF0 b o (by simp) (hpre'.2.resolve_left (by simp))
          exact ⟨⟨pb, po, b, o.toInt, sn⟩,
            ⟨⟨.ptr pb po, .ptr b o, tyv, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ => ⟨hctxF0 pb po hEqH (hpre'.1.resolve_left (by simp)), hstr, trivial⟩⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.publicSuffix2Spec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags)
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.publicSuffix2Spec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_is_public_suffix2_contract, mapVal]
  · -- 6. `psl_unregistrable_domain`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain] at hlen)
    have hpre' : (pv = .null ∨ contextValid prog.tags (views i) m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_unregistrable_domain_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_unregistrable_domain_contract, pslTU_fn_psl_unregistrable_domain]))
    rcases hdv with rfl | ⟨b, o, rfl⟩
    · obtain ⟨hsafe, hres⟩ := domain_null_adequacy (.inl rfl) init hpv htyped hcs
      refine ⟨hsafe, fun ret_s ms' os_s' π' hidden_i finishMem hstar _ => ?_⟩
      obtain ⟨_, rfl, _⟩ := hres ret_s ms' os_s' hstar
      simp [psl_unregistrable_domain_contract, mapVal]
    · obtain ⟨sn, hstr⟩ := hstrF0 b o (by simp) (hpre'.2.resolve_left (by simp))
      let S := Libpsl.PslSafety.unregistrableDomainSpec
        (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags
      have hGex : ∃ g : Libpsl.PslSafety.PslG, g.b = b ∧ g.o = o.toInt ∧ g.n = sn ∧
          S.pre g [pv, .ptr b o] PMem.empty ∧ S.ro g [pv, .ptr b o] F0 := by
        rcases hpv with rfl | ⟨pb, po, rfl⟩
        · exact ⟨⟨0, 0, b, o.toInt, sn⟩, rfl, rfl, rfl,
            ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun h _ => absurd rfl h⟩
        · have hEqH : Val.ptr pb po = handle := by simpa using hhead
          exact ⟨⟨pb, po, b, o.toInt, sn⟩, rfl, rfl, rfl,
            ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ => ⟨hctxF0 pb po hEqH (hpre'.1.resolve_left (by simp)), hstr, trivial⟩⟩
      obtain ⟨g, hgb, hgo, hgn, hSpre, hSro⟩ := hGex
      obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
        (S := S) rfl (by rw [hpt.2.2.1]; rfl) rfl
        (by simp [S, Libpsl.PslSafety.unregistrableDomainSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
        htyped hcs g hSpre hSro
        (fun rv _ m' ⟨hrv, _⟩ => .inr ⟨rv, castVal_ptr_self (by
          rcases hrv with rfl | ⟨j, rfl, _⟩
          · exact .inl rfl
          · exact .inr ⟨_, _, rfl⟩)⟩)
      refine ⟨hsafe, fun ret_s ms' os_s' π' hidden_i finishMem hstar hsim => ?_⟩
      obtain ⟨rv, h', ⟨hrv, _⟩, hH', hcast⟩ := hres ret_s ms' os_s' hstar
      have hrvPtr : rv = .null ∨ ∃ b' o', rv = .ptr b' o' := by
        rcases hrv with rfl | ⟨j, rfl, _⟩
        · exact .inl rfl
        · exact .inr ⟨_, _, rfl⟩
      have hcast' : castVal ms' Libpsl.PslSafety.strP rv = some ret_s := hcast
      rw [castVal_ptr_self hrvPtr] at hcast'
      have hretEq : ret_s = rv := (Option.some.inj hcast').symm
      subst hretEq
      rw [hgb, hgo, hgn] at hrv
      rcases hrv with rfl | ⟨j, rfl, hj⟩
      · simp [psl_unregistrable_domain_contract, mapVal]
      · have htail : C99.Logic.FStr F0 b (o.toInt + j) (sn - j) := hstr.fstr.tail (by omega) (by omega)
        have hcsS : CString ms' (.ptr b (Int64.ofInt (o.toInt + j))) := cString_of_fstr hH' htail
        have hcsR : CString finishMem (mapVal π' (.ptr b (Int64.ofInt (o.toInt + j)))) :=
          hsim.cString_of_sim hcsS
        simpa [psl_unregistrable_domain_contract] using Or.inr hcsR
  · -- 7. `psl_registrable_domain`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | ⟨dv, _ | _⟩⟩ <;>
      try (simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain] at hlen)
    have hpre' : (pv = .null ∨ contextValid prog.tags (views i) m pv) ∧ (dv = .null ∨ CString m dv) := by
      simpa [psl_registrable_domain_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain]))
    have hdv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP dv (by simp [psl_registrable_domain_contract, pslTU_fn_psl_registrable_domain]))
    rcases hdv with rfl | ⟨b, o, rfl⟩
    · obtain ⟨hsafe, hres⟩ := domain_null_adequacy (.inr rfl) init hpv htyped hcs
      refine ⟨hsafe, fun ret_s ms' os_s' π' hidden_i finishMem hstar _ => ?_⟩
      obtain ⟨_, rfl, _⟩ := hres ret_s ms' os_s' hstar
      simp [psl_registrable_domain_contract, mapVal]
    · obtain ⟨sn, hstr⟩ := hstrF0 b o (by simp) (hpre'.2.resolve_left (by simp))
      let S := Libpsl.PslSafety.registrableDomainSpec
        (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags
      have hGex : ∃ g : Libpsl.PslSafety.PslG, g.b = b ∧ g.o = o.toInt ∧ g.n = sn ∧
          S.pre g [pv, .ptr b o] PMem.empty ∧ S.ro g [pv, .ptr b o] F0 := by
        rcases hpv with rfl | ⟨pb, po, rfl⟩
        · exact ⟨⟨0, 0, b, o.toInt, sn⟩, rfl, rfl, rfl,
            ⟨⟨.null, .ptr b o, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun h _ => absurd rfl h⟩
        · have hEqH : Val.ptr pb po = handle := by simpa using hhead
          exact ⟨⟨pb, po, b, o.toInt, sn⟩, rfl, rfl, rfl,
            ⟨⟨.ptr pb po, .ptr b o, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
            fun _ _ => ⟨hctxF0 pb po hEqH (hpre'.1.resolve_left (by simp)), hstr, trivial⟩⟩
      obtain ⟨g, hgb, hgo, hgn, hSpre, hSro⟩ := hGex
      obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
        (S := S) rfl (by rw [hpt.2.2.1]; rfl) rfl
        (by simp [S, Libpsl.PslSafety.registrableDomainSpec, Libpsl.PslSafety.unregistrableDomainSpec,
          Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
        htyped hcs g hSpre hSro
        (fun rv _ m' ⟨hrv, _⟩ => .inr ⟨rv, castVal_ptr_self (by
          rcases hrv with rfl | ⟨j, rfl, _⟩
          · exact .inl rfl
          · exact .inr ⟨_, _, rfl⟩)⟩)
      refine ⟨hsafe, fun ret_s ms' os_s' π' hidden_i finishMem hstar hsim => ?_⟩
      obtain ⟨rv, h', ⟨hrv, _⟩, hH', hcast⟩ := hres ret_s ms' os_s' hstar
      have hrvPtr : rv = .null ∨ ∃ b' o', rv = .ptr b' o' := by
        rcases hrv with rfl | ⟨j, rfl, _⟩
        · exact .inl rfl
        · exact .inr ⟨_, _, rfl⟩
      have hcast' : castVal ms' Libpsl.PslSafety.strP rv = some ret_s := hcast
      rw [castVal_ptr_self hrvPtr] at hcast'
      have hretEq : ret_s = rv := (Option.some.inj hcast').symm
      subst hretEq
      rw [hgb, hgo, hgn] at hrv
      rcases hrv with rfl | ⟨j, rfl, hj⟩
      · simp [psl_registrable_domain_contract, mapVal]
      · have htail : C99.Logic.FStr F0 b (o.toInt + j) (sn - j) := hstr.fstr.tail (by omega) (by omega)
        have hcsS : CString ms' (.ptr b (Int64.ofInt (o.toInt + j))) := cString_of_fstr hH' htail
        have hcsR : CString finishMem (mapVal π' (.ptr b (Int64.ofInt (o.toInt + j)))) :=
          hsim.cString_of_sim hcsS
        simpa [psl_registrable_domain_contract] using Or.inr hcsR
  · -- 8. `psl_is_cookie_domain_acceptable`
    rcases hReq : requests i with ⟨c, args⟩
    rw [hReq] at h hhead hpre htyped hlen hcs hstrF0; dsimp only at h hhead hpre htyped hlen hcs hstrF0; subst h
    rcases args with _ | ⟨pv, _ | ⟨hv, _ | ⟨cv, _ | _⟩⟩⟩ <;>
      try (simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable] at hlen)
    have hpre' : (pv = .null ∨ contextValid prog.tags (views i) m pv) ∧
        (hv = .null ∨ CString m hv) ∧ (cv = .null ∨ CString m cv) := by
      simpa [psl_is_cookie_domain_acceptable_contract] using hpre
    have hpv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.pslP pv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hhv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP hv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hcv := valHasCTy_ptr_cases (htyped.2 Libpsl.PslSafety.strP cv (by simp [psl_is_cookie_domain_acceptable_contract, pslTU_fn_psl_is_cookie_domain_acceptable]))
    have hGex : ∃ g : Libpsl.PslSafety.CookieG,
        (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).pre g [pv, hv, cv] PMem.empty ∧
        (Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags).ro g [pv, hv, cv] F0 := by
      rcases hpv with rfl | ⟨pb, po, rfl⟩
      · rcases hhv with rfl | ⟨bh, oh, rfl⟩
        · rcases hcv with rfl | ⟨bc, oc, rfl⟩
          · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.null, .null, .null, rfl, .inl rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
          · exact ⟨⟨0, 0, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .null, .ptr bc oc, rfl, .inl rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
        · rcases hcv with rfl | ⟨bc, oc, rfl⟩
          · exact ⟨⟨0, 0, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.null, .ptr bh oh, .null, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
          · exact ⟨⟨0, 0, bh, oh.toInt, 0, bc, oc.toInt, 0⟩, ⟨⟨.null, .ptr bh oh, .ptr bc oc, rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun h _ _ => absurd rfl h⟩
      · rcases hhv with rfl | ⟨bh, oh, rfl⟩
        · rcases hcv with rfl | ⟨bc, oc, rfl⟩
          · exact ⟨⟨pb, po, 0, 0, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .null, .null, rfl, .inr rfl, .inl rfl, .inl rfl⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
          · exact ⟨⟨pb, po, 0, 0, 0, bc, oc.toInt, 0⟩, ⟨⟨.ptr pb po, .null, .ptr bc oc, rfl, .inr rfl, .inl rfl, .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩, fun _ h _ => absurd rfl h⟩
        · rcases hcv with rfl | ⟨bc, oc, rfl⟩
          · exact ⟨⟨pb, po, bh, oh.toInt, 0, 0, 0, 0⟩, ⟨⟨.ptr pb po, .ptr bh oh, .null, rfl, .inr rfl, .inr (by rw [int64_ofInt_toInt_self]), .inl rfl⟩, rfl⟩, fun _ _ h => absurd rfl h⟩
          · have hEqH : Val.ptr pb po = handle := by simpa using hhead
            obtain ⟨nh, hstrH⟩ := hstrF0 bh oh (by simp) (hpre'.2.1.resolve_left (by simp))
            obtain ⟨nc, hstrC⟩ := hstrF0 bc oc (by simp) (hpre'.2.2.resolve_left (by simp))
            exact ⟨⟨pb, po, bh, oh.toInt, nh, bc, oc.toInt, nc⟩,
              ⟨⟨.ptr pb po, .ptr bh oh, .ptr bc oc, rfl, .inr rfl,
                .inr (by rw [int64_ofInt_toInt_self]), .inr (by rw [int64_ofInt_toInt_self])⟩, rfl⟩,
              fun _ _ _ => ⟨hctxF0 pb po hEqH (hpre'.1.resolve_left (by simp)), hstrH, hstrC, trivial⟩⟩
    obtain ⟨g, hSpre, hSro⟩ := hGex
    obtain ⟨hsafe, hres⟩ := shadow_pure_adequacy init hGlL' hGlLS' hGlP' hG'_ok
      (S := Libpsl.PslSafety.cookieSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) none prog.tags)
      rfl (by rw [hpt.2.2.1]; rfl) rfl
      (by simp [Libpsl.PslSafety.cookieSpec, Libpsl.PslSafety.pslP, Libpsl.PslSafety.strP, CTy.unqual])
      htyped hcs g hSpre hSro
      (fun rv _ _ ⟨⟨x, hrv⟩, _⟩ => by subst hrv; exact .inr ⟨_, castVal_int_self (k := .i32) x rfl⟩)
    refine ⟨hsafe, fun ret_s ms' os_s' π' _ _ hstar _ => ?_⟩
    obtain ⟨rv, _, ⟨⟨x, rfl⟩, _⟩, _, hcast⟩ := hres ret_s ms' os_s' hstar
    have hcast' : castVal ms' (.int .i32) (.int .i32 x) = some ret_s := hcast
    rw [castVal_int_self (k := .i32) x rfl] at hcast'; cases hcast'
    simp [psl_is_cookie_domain_acceptable_contract, mapVal]

/-! ## 5. Complete Concurrent Reader / Join Theorem (`Goal.concurrent_read_safety`) -/

/-- Complete concurrent reader / post-join free safety for `libpsl`. -/
theorem concurrent_read_safety : Libpsl.Spec.Goal.concurrent_read_safety := by
  intro globBase staticBase strBase errnoBase p gEnv m0 os0 isOpen init
  obtain ⟨view, hview⟩ := apiViewBound_of_initProg init isOpen
  refine ⟨view, hview, fun ext hRT n _ m handle requests os views start hpub hviews htls hstart => ?_⟩
  obtain ⟨hhist, hhandleKind⟩ := hpub
  obtain ⟨hkept, he4⟩ := api_history_globals_and_errno init hRT hview hhist
  refine ⟨hkept, fun finish hstar => ?_⟩
  let hidden0 : BlockId → Prop := fun r => ∃ j : Fin n, ConcurrentTLSCell (os j) r
  have hhid0Lt : ∀ r, hidden0 r → r < m.nextBlock := fun r ⟨j, hj⟩ => by
    obtain ⟨blk, hmb, _⟩ := htls.1 j r hj
    exact lt_nextBlock_of_some hmb
  have herrnoHid : ∀ i : Fin n, hidden0 (os i).errnoBlk := fun i => ⟨i, .inl rfl⟩
  obtain ⟨henvIn, hglobalIn⟩ := initProg_envs_lt_nextBlock init hview hkept he4
  have hargsIn : ∀ i : Fin n, ∀ a ∈ (requests i).args, ValIn (· < m.nextBlock) a := fun i =>
    concurrent_read_entry_args_lt_nextBlock hview (hviews i).1 hkept (hstart.2 i).1
  obtain ⟨bBuiltin, G, hviewBuilt, hG_ok, hGlL, hGlLS, hGlP⟩ :=
    init_concurrent_query_globals init hview hkept htls
  have hsolo : ∀ i ss,
      callState p gEnv (freezeCleanMem m.nextBlock hidden0 m) (os i)
        (requests i).contract.fnName (requests i).args = some ss →
      Safe p strictPointerConfig shadowQueryExt ss ∧
      ∀ ret_s ms' os_s' π' hidden_i finishMem,
        Star (Step p strictPointerConfig shadowQueryExt) ss (.returned ret_s ms' os_s') →
        PoolMemSim m.nextBlock π' hidden_i ms' finishMem →
        (requests i).contract.post p.tags (fun _ => False) (views i) m
          (requests i).args (mapVal π' ret_s) finishMem (views i) :=
    fun i _ hcs => concurrent_read_entry_solo_safe init hviews htls hviewBuilt hG_ok
      hGlL hGlLS hGlP i (hstart.2 i).1 hcs
  obtain ⟨hnoUb, hpres, hretSim⟩ := pool_star_sim hRT.coreLibc hRT.strings hglobalIn hhid0Lt
    herrnoHid hstart.1 henvIn hargsIn (fun i => (hstart.2 i).2)
    (fun i ss hcs => (hsolo i ss hcs).1) hstar
  have hsourcesKept : ConcurrentReadSourcesKept p m0 m handle requests finish.memory := by
    intro b blk hsrc hmb
    have hlt : b < m.nextBlock := lt_nextBlock_of_some hmb
    have hnh : ¬ hidden0 b := fun ⟨j, hj⟩ => htls.2.2.2.2 j b hj hsrc
    exact (hpres b hlt hnh).trans hmb
  refine ⟨hnoUb, hsourcesKept, fun i ret_r os_r' hret => ?_, fun _ i ret0 os0' hret0 => ?_⟩
  · obtain ⟨ss, ret_s, ms', os_s', π', hidden_i, hcs, hstarS, rfl, _, hsim⟩ :=
      hretSim i ret_r os_r' hret
    exact (hsolo i ss hcs).2 ret_s ms' os_s' π' hidden_i finish.memory hstarS hsim
  · -- Post-join `psl_free(handle)`
    obtain ⟨_, _, _, _, _, _, _, _, _, hosEq, _⟩ := hretSim i ret0 os0' hret0
    have herrFree : os0'.errnoBlk = (views i).errnoBlock := hosEq.trans (hviews i).2.2.symm
    have hpreFree : psl_free_contract.pre p.tags (fun _ => False) (views i) finish.memory [handle] := by
      simp only [psl_free_contract]
      refine .inr ?_
      rcases hhandleKind with ⟨b, rfl, hbi⟩ | hloadedPub
      · exact .inl ⟨b, rfl, by rw [(hviews i).1]; exact hbi⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hloadValid⟩ := hloadedPub
        refine .inr (loadedContextValid_of_sources_kept (fun b blk hsrc hmb => ?_) hloadValid)
        rcases hsrc with hcb | hlb
        · exact hsourcesKept b blk (.inr (.inr (.inl hcb))) hmb
        · exact hsourcesKept b blk (.inr (.inr (.inr (.inl hlb)))) hmb
    have htypedFree : ArgsWellTyped psl_free_contract.paramTys [handle] := by
      have hptr : ∃ b, handle = .ptr b 0 := by
        rcases hhandleKind with ⟨b, rfl, _⟩ | hloadedPub
        · exact ⟨b, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨b, _, rfl, _⟩, _⟩⟩ := hloadedPub
          exact ⟨b, rfl⟩
      obtain ⟨b, rfl⟩ := hptr
      refine ⟨rfl, fun ty v hm => ?_⟩
      simp [psl_free_contract, pslTU_fn_psl_free] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [ValHasCTy, CTy.unqual]
    have hroFinish : RoGlobalsKept m0 finish.memory := fun b blk hmb0 hk hp =>
      hsourcesKept b blk (.inl ⟨blk, hmb0, hk, hp⟩) (hkept.1 b blk hmb0 hk hp)
    have hpt := VCGen.Call.initProg_progOfTUs init
    have hprotoFree : p.fnProtos "psl_free" =
        some (.void, [.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))], false) := by
      rw [hpt.2.2.1]; rfl
    have hcsEx : ∃ s, callState p gEnv finish.memory os0' "psl_free" [handle] = some s := by
      unfold callState
      rw [hprotoFree]
      exact ⟨_, rfl⟩
    obtain ⟨s, hcsFree⟩ := hcsEx
    obtain ⟨hterm, hpost⟩ := Libpsl.Proof.Handles.psl_free_terminates_safe init hRT hview
      (hviews i).1 hroFinish herrFree hpreFree htypedFree hcsFree
    exact ⟨s, hpreFree, htypedFree, herrFree, hcsFree, hterm,
      fun ret m' os' hrun => (hpost ret m' os' hrun).2.1⟩

end Libpsl.Proof
