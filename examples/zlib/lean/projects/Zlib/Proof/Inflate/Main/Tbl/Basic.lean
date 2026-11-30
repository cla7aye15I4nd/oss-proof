import Zlib.Proof.Inflate.Main.TableStep
import Zlib.Proof.Infback.Modes.Table.Table2

/-!
# `Zlib.Proof.InflateMainTbl` — LENLENS / CODELENS / LEN… of `inflate()`: map and shared lemmas

## Port map (`inflate()` mode ← `inflateBack` lemma it ports; what is new)

| mode (switch item) | ported from | new in `inflate()` |
|---|---|---|
| LENLENS (103..112) | `InfbackModesTable2` (`vc_lens_order_assign`, `vc_tbl_cl_body`, `tbl_cl_loop_W`, `tbl_zero_loop_W`, `vc_have_lt_ncode`, `vc_have_lt_19`), `InfbackModesTable3/6/7/9/11` (`TableCodesCallW`, `ib_codes_pre`/`_post`, `vc_codes_call`, `vc_table_ret_check`) | VC-level loops (`whileLoop` annotations with `IfHead`-based invariants instead of `ModeW`); resumable entry from `InflateStateInv`'s mode-16197 clause (`have ≤ ncode`, `lens[order[j]] ≤ 7`), which must be re-established after every `have++` because `NEEDBITS(3)` may leave; `ret = inflate_table(..)` lands in a register (`IfRetOk`) |
| CODELENS (113..127) | `InfbackModesTable16..30` (decode loop, `TableBitsPrefix`/`PrefOK`, arms `< 16` / 16 / 17 / 18, `RepTailVC`, `vc_lens256_check`, the LENS / DISTS calls, `tbl_tail_A/B`) | resumable entry (mode-16198 clause: `have ≤ nlen + ndist`, `CODES` table valid at `codes`, `lens[i] ≤ 15`); gap G3: `lencode = codes` is not in the frozen clause (carried as `TlG3`); `if (flush == Z_TREES) goto inf_leave` after `mode = LEN_` |
| LEN_ / LEN (128..142) | `InfbackModesLen*` (fast path via `infbackInflateFastSpec`, root / second-level decode loops, literal / EOB / invalid arms) | `RESTORE(); inflate_fast(strm, out); LOAD();` against `FrozenInflateFastPost` (+ gap G8 freshness of `msg`), `if (state->mode == TYPE) state->back = -1;`, `back` bookkeeping, `PULLBYTE` leaves through `inf_leave` |
| LENEXT / DIST / DISTEXT (143..158) | `InfbackModesLen*` (length / distance extra bits, invalid distance) | resumable entries (mode-16201..16203 clauses), `back +=` |
| MATCH (159..168) | `InfbackModesLen*` copy loop | window read (`whave`/`wnext`/`wsize`, `sane`, "too far back" BAD arm), `put - offset` read of this call's output (`IfOutBuf` prefix), `left == 0` leave |
| LIT (169..174) | `InfbackModesLen*` literal write | `left == 0` leave, one-byte `*put++` |

This file: the order table, `state->lens[order[state->have++]] = rhs;` at the VC level
(`tl_vc_lens_order_assign`), and the transport of `InflateStateInv` across writes of the middle of
the state block (`[156, 1384)`: `have`, `next`, `lens`, `work`) with a re-supplied mode clause
(`tlInv_of_mid`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-! ## 1. The mode clause of `InflateStateInv` as a standalone predicate -/

/-- The last conjunct of `InflateStateInv` (mode-indexed clauses), verbatim. -/
def TlModeCl (tags : TypeEnv) (m : Mem) (iw : InflateWitness) : Prop :=
  ∀ mode, readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some mode →
    (mode = 16197 →
      ∃ ncode nlen ndist have_ : Nat,
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "ncode" = some ncode ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "nlen" = some nlen ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "ndist" = some ndist ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "have" = some have_ ∧
        ncode ≤ 19 ∧ 257 ≤ nlen ∧ nlen ≤ 286 ∧ 1 ≤ ndist ∧ ndist ≤ 30 ∧ have_ ≤ ncode ∧
        ∀ j < have_, ∃ v : BitVec 16,
          Sem.readVal tags m iw.stBid
            (Int64.ofNat (168 + 2 * inflateOrder[j]?.getD 0)) (.int .u16) =
            some (.int .u16 v) ∧ v.toNat ≤ 7) ∧
    (mode = 16198 →
      ∃ nlen ndist have_ lenbits count : Nat,
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "nlen" = some nlen ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "ndist" = some ndist ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "have" = some have_ ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "lenbits" = some lenbits ∧
        257 ≤ nlen ∧ nlen ≤ 286 ∧ 1 ≤ ndist ∧ ndist ≤ 30 ∧ have_ ≤ nlen + ndist ∧
        lenbits ≤ 7 ∧
        CodeTableValid tags m (.ptr iw.stBid 1384) lenbits count false ∧ count ≤ 128 ∧
        readField? tags m (.ptr iw.stBid 0) "inflate_state" "distcode" = some (.ptr iw.stBid 1384) ∧
        ∀ i < have_, ∃ v : BitVec 16,
          Sem.readVal tags m iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) = some (.int .u16 v) ∧
          v.toNat ≤ 15) ∧
    (16199 ≤ mode ∧ mode ≤ 16205 →
      ∃ (lcode dcode : Val) (lenbits distbits length_ offset_ extra was : Nat) (back : Int),
        readField? tags m (.ptr iw.stBid 0) "inflate_state" "lencode" = some lcode ∧
        readField? tags m (.ptr iw.stBid 0) "inflate_state" "distcode" = some dcode ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "lenbits" = some lenbits ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "distbits" = some distbits ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "length" = some length_ ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "offset" = some offset_ ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "extra" = some extra ∧
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "was" = some was ∧
        readIntField? tags m (.ptr iw.stBid 0) "inflate_state" "back" = some back ∧
        lenbits ≤ 10 ∧ distbits ≤ 8 ∧
        (∃ lcount, CodeTableValid tags m lcode lenbits lcount false ∧
          (lcode = .ptr iw.stBid 1384 → lcount ≤ 1332)) ∧
        (∃ dcount, CodeTableValid tags m dcode distbits dcount true ∧
          (∀ doff : Nat, doff ≤ 1732 → dcode = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff)) →
            doff + dcount ≤ 1732)) ∧
        (mode = 16201 → 1 ≤ length_ ∧ extra ≤ 15 ∧ length_ + (1 <<< extra) - 1 ≤ 258 ∧
          0 ≤ back ∧ back ≤ 15) ∧
        (mode = 16202 → 1 ≤ length_ ∧ length_ ≤ 258 ∧ was = length_ ∧
          0 ≤ back ∧ back ≤ 30) ∧
        (mode = 16203 → 1 ≤ length_ ∧ length_ ≤ 258 ∧ extra ≤ 15 ∧
          1 ≤ offset_ ∧ offset_ + (1 <<< extra) - 1 ≤ 32768 ∧ length_ ≤ was ∧ was ≤ 258 ∧
          0 ≤ back ∧ back ≤ 45) ∧
        (mode = 16204 → 1 ≤ length_ ∧ length_ ≤ 258 ∧
          1 ≤ offset_ ∧ offset_ ≤ 32768 ∧ length_ ≤ was ∧ was ≤ 258))

theorem tlModeCl_of_inv {ctx : IfCtx} {m : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw) :
    TlModeCl ctx.prog.tags m ctx.iw := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmodes⟩
  exact hmodes

/-! ## 2. `InflateStateInv` across a write of `state[lo, hi)` with `156 ≤ lo`, `hi ≤ 1384` -/

theorem tlInv_of_mid {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hlo : 156 ≤ lo) (hhi : hi ≤ 1384)
    (hhave' : ∃ l, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some l)
    (hnext' : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "next")
    (hmodes' : TlModeCl ctx.prog.tags m' ctx.iw) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, _⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have hd' : ∀ {fd : FieldDesc}, (fd.off + fd.sz ≤ 156 ∨ 1384 ≤ fd.off) →
      (fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) := fun hd => by
    rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 156 ∨ 1384 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf (hd' hd)
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 156 ∨ 1384 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf (hd' hd)
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 156 ∨ 1384 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf (hd' hd)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmodes'⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · simpa [Pn "mode" (by zlib_schema_field_tac) (by decide), Pi "last" (by zlib_schema_field_tac) (by decide)] using hmode
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h12b, h13, h13b, h13c, h14⟩
    obtain ⟨l', hl'⟩ := hhave'
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, l', sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      hl',
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [hnext']; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc,
      by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩

/-! ## 3. The static `order[19]` table -/

theorem tl_order_facts (ctx : IfCtx) {m : Mem} {os : OSState}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os) :
    ∃ blk, m.blocks ctx.b_ord = some blk ∧ blk.size = 38 ∧
      ∀ j < 19, ∃ bv : BitVec 16,
        Sem.readVal ctx.prog.tags m ctx.b_ord (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 bv) ∧
        bv = BitVec.ofInt 16 inflateOrderVals[j]! ∧ bv.toNat < 19 := by
  obtain ⟨b, blk, hst, hm0, _, _, hsz, _, _, hrd⟩ := ctx.h.inflate_statics_prop
  have hb : ctx.b_ord = b := by
    have h := ctx.hord_lu.symm.trans hst
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    exact h.1.2.1
  subst hb
  have hmb : m.blocks ctx.b_ord = some blk :=
    BaseInv.global_block_eq_of_m0_size_ne ctx.h.base hlib.2.2 hm0 (by omega)
  refine ⟨blk, hmb, hsz, fun j hj => ?_⟩
  obtain ⟨bv, h1, h2, h3⟩ := hrd j hj
  exact ⟨bv, (readVal_eq_of_blocks_eq ctx.prog.tags (hmb.trans hm0.symm) _ _).trans h1, h2, h3⟩

/-- `order[j]` (as stored, `u16`) agrees with `inflateOrder[j]` (the invariant's list). -/
theorem tl_ordIdx_eq (j : Nat) (hj : j < 19) :
    (BitVec.ofInt 16 inflateOrderVals[j]!).toNat = inflateOrder[j]?.getD 0 := by
  have h : ∀ j < 19, (BitVec.ofInt 16 inflateOrderVals[j]!).toNat = inflateOrder[j]?.getD 0 := by
    decide
  exact h j hj

/-! ## 4. `state->lens[order[state->have++]] = rhs;` -/

theorem tl_st_readVal_disj {ctx : IfCtx} {m1 m2 : Mem} {lo hi : Nat}
    (hmeta : StBlockMeta m1 ctx.iw.stBid)
    (hmut : MemMutRange m1 m2 ctx.iw.stBid lo hi)
    (off : Nat) (ty : CTy)
    (hbound : off + sizeofTy ctx.prog.tags ty ≤ 8328)
    (hdisj : off + sizeofTy ctx.prog.tags ty ≤ lo ∨ hi ≤ off) :
    Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat off) ty =
      Sem.readVal ctx.prog.tags m1 ctx.iw.stBid (Int64.ofNat off) ty := by
  obtain ⟨stblk, hstb, _, _, hsz, _⟩ := hmeta
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
    (by rw [ho]; omega) (by rw [ho]; omega)

theorem tl_bv32_toNat_lt (x : BitVec 32) : x.toNat < 2 ^ 32 := x.isLt

/-- `state->lens[order[state->have++]] = rhs;` from any `IfCore` state with `have < 19`. -/
theorem tl_vc_lens_order_assign {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {ik : IntKind} {bw : BitVec ik.bits}
    (hc : IfCore ctx rv sf sv s) (hh : sf.shave.toNat < 19)
    (hrhs : ∀ (s2 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      s2.regs = s.regs → "hold" ∉ mv → K (.int ik bw) (.int ik) s2 mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s2 mv mh rhs K)
    (hk : ∀ (o : Nat) (s' : SymState) (m1 : Mem), o < 19 →
      o = (BitVec.ofInt 16 inflateOrderVals[sf.shave.toNat]!).toNat →
      IfCore ctx rv { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } sv s' → s'.os = s.os →
      s'.regs = s.regs → s'.stack = s.stack →
      MemMutRange s.mem m1 ctx.iw.stBid 156 160 →
      MemMutRange m1 s'.mem ctx.iw.stBid (168 + 2 * o) (168 + 2 * o + 2) →
      Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * o)) (.int .u16) =
        some (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.index (.arrow (.var "state") "lens")
        (.index (.var "order") (.incDec .postInc (.arrow (.var "state") "have")))) rhs)) := by
  obtain ⟨oblk, hob, hosz, hord⟩ := tl_order_facts ctx hc.frame.libOk
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have r14 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hc.base.st_meta
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_lens : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lens" =
      some (168, .array (.int .u16) (some 320)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lens" = some _)
  have hfl_have := if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_arrow_mk,
    vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_lens]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual, CTy.decay]
  rw [vcExprR_index_mk, vcExprR_var_mk]
  have hlu_o : (mkIfRegs ctx rv).lookup "order" = none := rfl
  have hlu_os : ctx.stkEnv.lookup "order" = none := rfl
  have hlu_ob : ctx.baseEnv.lookup "order" = some (ctx.b_ord, .array (.const_ (.int .u16)) (some 19)) := by
    simp [IfCtx.baseEnv]
  rw [hlu_o, vcVarCont_none]
  try dsimp only
  rw [hlu_os]
  try dsimp only
  rw [hlu_ob]
  try dsimp only
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual, CTy.decay]
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_have]
  try dsimp only
  unfold vcIncDecPlaceFinish
  try dsimp only
  have h156 : Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofNat 156 := rfl
  rw [h156]
  have hrd_h : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.shave.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact r14
  rw [hrd_h]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.ib_bv_add_small (x := sf.shave.toNat) (c := 1)]
  obtain ⟨m1, hwr1, hrd1, hmut1⟩ :=
    writeVal_st_scalar (m := m) hc.base.st_meta 156 (.int .u32)
      (.int .u32 (BitVec.ofNat 32 (sf.shave.toNat + 1))) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  have hmut1' : MemMutRange m m1 ctx.iw.stBid 156 160 := by
    rw [sizeofTy_int] at hmut1; exact hmut1
  erw [hwr1]
  try dsimp only
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 sf.shave.toNat)) =
      some (.u32, (sf.shave.toNat : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 sf.shave.toNat).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tl_bv32_toNat_lt sf.shave)]
  rw [hv]
  try dsimp only
  have hne_ord : ctx.b_ord ≠ ctx.iw.stBid := fun h => by
    rw [h, hstb] at hob; cases hob; omega
  have hob1 : m1.blocks ctx.b_ord = some oblk := (hmut1'.2.1 _ hne_ord).trans hob
  rw [evalPtrAdd_const_u16 hob1 (by omega)]
  try dsimp only [CTy.unqual]
  obtain ⟨bv, hrdo, hbv_eq, hbv_lt⟩ := hord sf.shave.toNat hh
  have hrdo1 : Sem.readVal ctx.prog.tags m1 ctx.b_ord (Int64.ofNat (2 * sf.shave.toNat)) (.const_ (.int .u16)) =
      some (.int .u16 bv) := by
    rw [← hrdo]; exact (readVal_eq_of_blocks_eq _ (hmut1'.2.1 _ hne_ord) _ _).trans rfl
  refine ⟨rfl, ⟨oblk, hob1⟩, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne_ord.symm, ?_⟩
  rw [hrdo1]
  try dsimp only
  have hv2 : Sem.valAsInt? (.int .u16 bv) = some (.u16, (bv.toNat : Int)) := rfl
  rw [hv2]
  try dsimp only
  have hsa1 : IfStateAt ctx m1 { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } :=
    IfStateAt.write1 (off := 156) (sz := 4) hc.state_at hc.base.st_meta hmut1' hrd1
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc1 := hc.step_st_mut hmut1' hsa1
  obtain ⟨stblk1, hstb1, _, _, hstsz1, _⟩ := hc1.base.st_meta
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [Zlib.Proof.Infback.ib_evalPtrAdd_u16 hstb1 (by decide) (by change 168 + 2 * bv.toNat ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + (bv.toNat : Int) * 2) =
      Int64.ofNat (168 + 2 * bv.toNat) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (bv.toNat : Int) * 2 = ((168 + 2 * bv.toNat : Nat) : Int) by omega]
    exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ _ _ _ rfl (by simp) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have ho2 : (Int64.ofNat (168 + 2 * bv.toNat)).toInt = ((168 + 2 * bv.toNat : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  refine ⟨⟨stblk1, hstb1⟩, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    refine Or.inr (Or.inl ?_)
    rw [ho2, sizeofTy_int]
    change (Int64.ofNat 156).toInt + (4 : Nat) ≤ _
    rw [show (Int64.ofNat 156).toInt = 156 from rfl]; omega, ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m2, hwr2, hrd2, hmut2⟩ :=
    writeVal_st_scalar (m := m1) hc1.base.st_meta
      (168 + 2 * bv.toNat) (.int .u16)
      (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      ⟨4, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; change _ % 2 = 0; omega) rfl ⟨_, rfl⟩
  have hmut2' : MemMutRange m1 m2 ctx.iw.stBid (168 + 2 * bv.toNat) (168 + 2 * bv.toNat + 2) := by
    rw [sizeofTy_int] at hmut2; exact hmut2
  erw [hwr2]
  have hsa2 : IfStateAt ctx m2 { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } :=
    hsa1.of_mut hc1.base.st_meta hmut2' (fun _ _ _ => rfl) (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (by dsimp only; omega) hnd)
  have hc2 := hc1.step_st_mut hmut2' hsa2
  exact hk bv.toNat _ m1 hbv_lt (by rw [hbv_eq]) hc2 rfl rfl rfl hmut1' hmut2' hrd2

end Zlib.Proof.InflateMain.Tbl
