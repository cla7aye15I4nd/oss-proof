import Zlib.Proof.Gzread.Safe

/-! # `gz_load` towards `FrozenCallSafeSpec` (`Zlib.Proof.GzreadLoadSafe`)

Status: infrastructure only; the `vcFnSafe` proof of `gz_load` is not done yet.

## Precondition corrections

All corrections (`GzreadAvail` findings 1-5 and `size > 0`) are now in the frozen `GzLoadPre`,
`FrozenGzLoadPost`, and `GzAvailPre` (`Zlib.Proof.FrozenSpecs`).

## Proof plan for `gz_load` (body `Zlib/Code/gzread.c.lean:20-48`)

* specs: `gzLoadSpecs` (`read` safe, `strerror`, `gz_error` core), packaged with
  `FrozenCallSafeSpec.of_vcFnSafe_osLocalEffect` (`hpre_str` from `OsStrerrorValid.nonStack`).
* prologue: `state->again = 0` (`vcExprDiscard_assign_arrow_gzState`), `errno = 0`
  (`vcExprDiscard_assign_errno` + `vcAssignPlaceFinish_errno_i32`), `*have = 0`.
* loop (`doWhileLoop`, loop index 0): invariant = prologue facts + `*have = hv ≤ len`,
  bytes `[buf, buf + hv)` concrete, accumulated `OSLocalEffect` on
  `[(gzBid, again), (hb, hoff, 4), (bufBlk, bufOff, len)]`, `errno` encoded, budget
  `hv = 0 → budget unchanged`, `0 < hv → budget strictly smaller`; measure `len - hv`
  (`gz_load_meas_lt`, `gz_load_step_le` in `GzreadAvail`), which strictly drops on the only
  back edge (`ret > 0`).  In term mode the invariant also carries `readBudget.isSome` (the
  `toTermSpec` precondition of `read`, `ReadPost.readBudget_isSome`).
* `read` call: `vcCallArgs_read` / `coerceCallArgs_read` below, footprint
  `OSLocalEffect.of_readPost`, `errno` readable afterwards via `readVal_errno_of_encoded`.
* error path: `vcExprR_paren_var_errno` (twice, `BLOCKED`), then
  `vcExprR_call_strerror_errno` inside the `gz_error` argument list,
  `gzErrorCorePre_after_strerror`, `OSLocalEffect.of_strerrorPost`,
  `LibGlobalsOk.of_strerrorPost`, `OsStrerrorValid.of_strerrorPost`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 2. The `read(state->fd, buf + *have, get)` call -/

theorem coerceCallArgs_read (m : Mem) (fd : BitVec IntKind.i32.bits) (b : BlockId) (off : Int64)
    (g : BitVec IntKind.u32.bits) (pty : CTy) :
    Sem.coerceCallArgs m [.int .i32, .ptr .void, .int .u64] false
      [(.int .i32 fd, .int .i32), (.ptr b off, pty), (.int .u32 g, .int .u32)] =
      some [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  rfl

/-- The coerced `read` count is `get` itself (zero extension). -/
theorem read_cnt_toNat (g : BitVec 32) : (BitVec.ofInt 64 (g.toNat : Int)).toNat = g.toNat := by
  have := g.isLt
  rw [BitVec.toNat_ofInt]; omega

/-- Generic `read` call obligation: once the three arguments have been evaluated to
`fd`, `.ptr b off` and the `unsigned` count `g`, the VC is the contract precondition plus the
continuation for every post state. -/
theorem vcCall_read_finish {c : CallContract}
    {sArgs : SymState} {fd : BitVec 32} {b : BlockId} {off : Int64} {g : BitVec 32} {pty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hpt : c.paramTys = [.int .i32, .ptr .void, .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre sArgs.mem sArgs.os [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))])
    (hk : ∀ rv m' os', c.post sArgs.mem sArgs.os
        [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] rv m' os' →
      K rv c.retTy { sArgs with mem := m', os := os' } [] []) :
    (match Sem.coerceCallArgs sArgs.mem c.paramTys c.variadic
        [(.int .i32 fd, .int .i32), (.ptr b off, pty), (.int .u32 g, .int .u32)] with
      | some coerced =>
        c.pre sArgs.mem sArgs.os coerced ∧
        ∀ rv m' os', c.post sArgs.mem sArgs.os coerced rv m' os' →
          K rv c.retTy { sArgs with mem := m', os := os' } [] []
      | none => False) := by
  rw [hpt, hva]; erw [coerceCallArgs_read]
  exact ⟨hpre, hk⟩

/-- `ReadPre` for the `gz_load` call `read(fd, buf + hv, get)` with `get ≤ len - hv` inside a
writable buffer of `len` bytes. -/
theorem readPre_of_writable {m : Mem} {os : OSState} {fd : BitVec 32} {b : BlockId} {off : Int64}
    {blk : Block} {cnt : BitVec 64}
    (herr : ValidErrno m os) (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hin : Mem.inBounds blk off cnt.toNat = true) :
    ReadPre m os [.int .i32 fd, .ptr b off, .int .u64 cnt] :=
  ⟨herr, fd, b, off, cnt, rfl, by simp [Libc.validWritableRange, hb, hrw, hin]⟩

/-! ## 3. Invariant transport across a byte-concrete write into one `rw` block -/

/-- `GzStateInvBase` (mode `GZ_READ`) survives an update of a single `rw` block `b` outside
`gz_state`, `path`, `msg` and the inflate stream blocks (e.g. `read` into the `in` / `out` buffer or
a user buffer), as long as the update keeps the block metadata and never turns a concrete byte
into a non-concrete one.  Blocks other than `b` only need to be preserved when they are owned by
the handle or read-only globals (so `errno`, stack slots and user blocks may change freely). -/
theorem gzStateInvBase_of_concrete_write {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {gw : GzWitness} {b : BlockId}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hb_gz : b ≠ gw.gzBid) (hb_path : b ≠ gw.pathBid) (hb_msg : gw.msg? ≠ some b)
    (hb_strm : b ∉ GzWitness.streamOwnedList gw.stream?)
    (hb_rw : ∀ blk, m.blocks b = some blk → blk.perm = .rw)
    (hother : ∀ x, x ≠ b → (x ∈ gw.ownedList ∨ ∃ blk, m.blocks x = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      m'.blocks x = m.blocks x)
    (hblk : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, (∃ u : UInt8, blk.bytes i = .byte u) → ∃ u : UInt8, blk'.bytes i = .byte u) :
    GzStateInvBase tP cX cI tags gEnv m' gw := by
  have hroG : ∀ x blk, m.blocks x = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks x = m.blocks x :=
    fun x blk hx hk hp => hother x (fun heq => by subst heq; rw [hb_rw blk hx] at hp; cases hp) (Or.inr ⟨blk, hx, hk, hp⟩)
  have hgz := hother _ (Ne.symm hb_gz) (Or.inl (by simp [GzWitness.ownedList]))
  have hpa := hother _ (Ne.symm hb_path) (Or.inl (by simp [GzWitness.ownedList]))
  rcases hinv with ⟨hnd, hgzb, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  have hm7 : mode = 7247 := by rw [f1] at hmode; cases hmode; rfl
  subst hm7
  have hRF : ∀ (off : Int64) (st fld : String), readField? tags m' (.ptr gw.gzBid off) st fld = readField? tags m (.ptr gw.gzBid off) st fld :=
    fun _ _ _ => readField?_congr_block tags hgz
  have hRI : ∀ (off : Int64) (st fld : String), readIntField? tags m' (.ptr gw.gzBid off) st fld = readIntField? tags m (.ptr gw.gzBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block tags hgz
  have hRN : ∀ (off : Int64) (st fld : String), readNatField? tags m' (.ptr gw.gzBid off) st fld = readNatField? tags m (.ptr gw.gzBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block tags hgz
  refine ⟨hnd, ?_, ?_, ?_, 7247, fd, size, want, direct, again, past, level, strategy, skip, err, xHave, xPos,
    by rw [hRI]; exact f1, by rw [hRI]; exact f2, by rw [hRN]; exact f3, by rw [hRN]; exact f4, by rw [hRI]; exact f5,
    by rw [hRI]; exact f6, by rw [hRI]; exact f7, by rw [hRI]; exact f8, by rw [hRI]; exact f9, by rw [hRI]; exact f10,
    by rw [hRI]; exact f11, by rw [hRN]; exact f12, by rw [hRI]; exact f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, fun h => absurd h (by decide), ?_, ?_, fun ⟨_, h⟩ => absurd h (by decide)⟩
  · obtain ⟨blk, h1, h2⟩ := hgzb; exact ⟨blk, hgz.trans h1, h2⟩
  · obtain ⟨plen, ⟨blk, h1, h2⟩, h3, h4⟩ := hpath
    exact ⟨plen, ⟨blk, hpa.trans h1, h2⟩, by rwa [strlenAt_of_blocks_eq hpa], by rw [hRF]; exact h4⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; dsimp only; rw [hRF]; exact hmsg
    | some mb =>
      rw [hmg] at hmsg; dsimp only
      have hmb := hother mb (fun heq => hb_msg (by rw [hmg, heq])) (Or.inl (by simp [GzWitness.ownedList, hmg]))
      obtain ⟨mlen, ⟨blk, h1, h2⟩, h3, h4⟩ := hmsg
      exact ⟨mlen, ⟨blk, hmb.trans h1, h2⟩, by rwa [strlenAt_of_blocks_eq hmb], by rw [hRF]; exact h4⟩
  · intro _
    obtain ⟨junk, how, start, eof, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hmr rfl
    exact ⟨junk, how, start, eof, by rw [hRI]; exact h1, by rw [hRI]; exact h2, by rw [hRI]; exact h3,
      by rw [hRI]; exact h4, h5, h6, h7, h8, fun h => by rw [hRN]; exact h9 h, fun h => by rw [hRN]; exact h10 h⟩
  · intro h0
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hsz0 h0
    exact ⟨a1, a2, a3, a4, a5, by rw [hRN]; exact a6, a7, a8⟩
  · intro hc
    obtain ⟨hd, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f,
      hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hiw, hacc, hhead, ⟨smsg, hsm_f, hsm_ok⟩,
      ⟨nextIn, availIn, hni_f, hav_f, hni_ok⟩, hrx⟩ := hread hc
    -- transport a buffer block (`in` or `out`) through the update
    have hown : ∀ x, x = inBid ∨ x = outBid → x ∈ gw.ownedList := fun x hx => by
      rcases hx with rfl | rfl <;> simp [GzWitness.ownedList, hinw, houtw]
    have htr : ∀ x xblk, (x = inBid ∨ x = outBid) → m.blocks x = some xblk → ∃ xblk', m'.blocks x = some xblk' ∧ BlockMetaEq xblk xblk' ∧
        ∀ i, (∃ u : UInt8, xblk.bytes i = .byte u) → ∃ u : UInt8, xblk'.bytes i = .byte u := fun x xblk hxo hx => by
      by_cases hxb : x = b
      · subst hxb; exact hblk xblk hx
      · exact ⟨xblk, (hother x hxb (Or.inl (hown x hxo))).trans hx, BlockMetaEq.refl _, fun _ h => h⟩
    obtain ⟨inBlk', hin', hinM, hinB⟩ := htr inBid inBlk (Or.inl rfl) hin_m
    obtain ⟨outBlk', hout', houtM, houtB⟩ := htr outBid outBlk (Or.inr rfl) hout_m
    have hiwp : ∀ x ∈ iw.ownedList, m'.blocks x = m.blocks x := fun x hx => hother x (fun heq => hb_strm (by
      rw [← heq, hstrw]; exact hx)) (Or.inl (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hx]))
    refine ⟨hd, inBid, outBid, iw, inBlk', outBlk', hinw, houtw, hstrw, hin', hinM.2.2.2.1.trans hin_k,
      hinM.2.2.1.trans hin_p, hinM.1.symm ▸ hin_sz, hinM.2.1.symm ▸ hin_al, by rw [hRF]; exact hin_f,
      hout', houtM.2.2.2.1.trans hout_k, houtM.2.2.1.trans hout_p, houtM.1.symm ▸ hout_sz, houtM.2.1.symm ▸ hout_al,
      by rw [hRF]; exact hout_f,
      InflateStateInv.congr_blocks rfl hiwp ⟨hRF _ _ _, hRF _ _ _, hRF _ _ _, hRF _ _ _⟩ hroG hiw,
      ⟨by rw [hRN]; exact hacc.1, by rw [hRN]; exact hacc.2.1, by rw [hRN]; exact hacc.2.2.1, by rw [hRI]; exact hacc.2.2.2⟩,
      by rw [readField?_congr_block tags (hiwp iw.stBid (by simp [InflateWitness.ownedList]))]; exact hhead,
      ⟨smsg, by rw [hRF]; exact hsm_f, hsm_ok.imp id fun ⟨mb, mblk, heq, hbm, hbk, hbp, ml, hml⟩ =>
        ⟨mb, mblk, heq, (hroG mb mblk hbm hbk hbp).trans hbm, hbk, hbp, ml, by rwa [strlenAt_of_blocks_eq (hroG mb mblk hbm hbk hbp)]⟩⟩,
      ⟨nextIn, availIn, by rw [hRF]; exact hni_f, by rw [hRN]; exact hav_f,
        hni_ok.imp id fun ⟨o, h1, h2, h3⟩ => ⟨o, h1, h2, fun j hj => hinB _ (h3 j hj)⟩⟩,
      fun hx => ?_⟩
    obtain ⟨hle, hor⟩ := hrx hx
    exact ⟨hle, hor.imp id fun ⟨xOff, h1, h2, h3⟩ => ⟨xOff, by rw [hRF]; exact h1, h2, fun j hj => houtB _ (h3 j hj)⟩⟩

/-! ## 4. `gz_state` mutation including `again` -/

/-- `gzStateInvBase_of_gz_mut` (`Zlib.Proof.GzreadBase`) generalised to updates that also write
`state->again` (offset 76), as `gz_load` does. -/
theorem gzStateInvBase_of_gz_mut_again {tP : Bool} {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState} {gw : GzWitness}
    {mr : List (BlockId × Nat × Nat)} {clearMsg : Bool} {past' skip' err' xPos' again' : Int} {wantN xHaveN : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : GzStateInvBase tP true true prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) (fun _ => False) (fun b => clearMsg = true ∧ gw.msg? = some b))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk) (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hdisj_fixed : ∀ r ∈ mr, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 76 ≤ r.2.1) ∧ (r.2.2 ≤ 80 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1))
    (hwant_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "want" = some wantN)
    (hpast_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "past" = some past')
    (hskip_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some skip')
    (herr_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "err" = some err')
    (hxhave_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveN)
    (hxpos_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos')
    (hagain_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "again" = some again')
    (hag_eof : ∀ eof', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "eof" = some eof' → eof' ≠ 0 →
      again' = 0 ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hag_sz0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → again' = 0)
    (heof_f' : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ∃ eof', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "eof" = some eof')
    (hmsg_ok : if clearMsg = true then readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      else (∀ r ∈ mr, r.2.2 ≤ 128 ∨ 136 ≤ r.2.1) ∧ (gw.msg?.isSome = true → err' ≠ -4))
    (hwant_lo' : 8 ≤ wantN) (hwant_hi' : wantN < 2 ^ 31)
    (hsize_or' : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz = 0 ∨ sz = wantN)
    (hbnds' : 0 ≤ skip' ∧ xPos' + skip' ≤ 2 ^ 63 - 1 ∧ 0 ≤ xPos' + (xHaveN : Int) ∧ (if tP then xPos' + (xHaveN : Int) ≤ 2 ^ 63 - 1 else xPos' + (xHaveN : Int) ≤ 2 ^ 63) ∧
      (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 → 0 ≤ xPos'))
    (hsz0_ok : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → xHaveN = 0 ∧ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hread_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ((∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
      xHaveN ≤ 2 * sz ∧ (xHaveN = 0 ∨ ∀ outBid outBlk, gw.out? = some outBid → m.blocks outBid = some outBlk →
        ∃ xOff, readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
          xOff + xHaveN ≤ 2 * sz ∧ ∀ j < xHaveN, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u))
    (hwrite_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
      xHaveN = 0 ∧ (∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∧ (∀ r ∈ mr, r.2.2 ≤ 8 ∨ 16 ≤ r.2.1))
    (herr_rng' : -5 ≤ err' ∧ err' ≤ 0 := by decide) :
    GzStateInvBase tP true true prog.tags gEnv m' (if clearMsg then { gw with msg? := none } else gw) := by
  rcases hinv with ⟨hnd, ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.gzBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hnt : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock mr x := fun x hne ⟨r, hr, hrx⟩ => hne (hrx.symm.trans (honly r hr))
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
    intro b blk hmb hbk hbp
    have hng : b ≠ gw.gzBid := fun heq => by subst heq; rw [hgz_m] at hmb; cases hmb; rw [hgz_k] at hbk; cases hbk
    have hnf : ¬ (clearMsg = true ∧ gw.msg? = some b) := fun hf => by obtain ⟨_, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hmb] at hfb; cases hfb; rw [hbk] at hfk; cases hfk
    have hne : b ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _, _, hep, _⟩ := hlib.2.2.errnoValid; rw [heb] at hmb; cases hmb; rw [hep] at hbp; cases hbp
    exact heff.2.2.2.2.1 b (by simp [hmb]) (hnt b hng) id hnf hne (fun _ => hstr_eq)
  have hgz_blk' : HeapRwBlock m' gw.gzBid 248 8 := by
    by_cases htb : TouchesBlock mr gw.gzBid
    · obtain ⟨blk', hb', hm', _⟩ := heff.2.2.2.2.2.1 gw.gzBid gzBlk hgz_m hgz_ne_err (Or.inl htb) hgz_not_msg (fun _ => hstr_eq)
      exact ⟨blk', hb', hm'.2.2.2.1.trans hgz_k, hm'.2.2.1.trans hgz_p, hm'.1.symm ▸ hgz_sz, hm'.2.1.symm ▸ hgz_al⟩
    · exact ⟨gzBlk, (heff.2.2.2.2.1 gw.gzBid (by simp [hgz_m]) htb id hgz_not_msg hgz_ne_err (fun _ => hstr_eq)).trans hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩
  have hpres_gz : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hst_pres : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun _ _ hf hd => readField?_strm_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hother_pres : ∀ b, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? → (m.blocks b).isSome = true → m'.blocks b = m.blocks b := fun b hb hbm => by
    obtain ⟨hmg, hng, hnm⟩ := gw_owned_other_ne hnd hb
    exact heff.2.2.2.2.1 b hbm (hnt b hng) id (fun ⟨_, h⟩ => hnm h) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh b hmg).2) (fun _ => hstr_eq)
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hpath_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.pathBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp)
  have hpb_eq : m'.blocks gw.pathBid = m.blocks gw.pathBid :=
    heff.2.2.2.2.1 gw.pathBid (by simp [hpb_m]) (hnt _ hpath_ne_gz) id hpath_not_msg (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => hstr_eq)
  have hpath_f' : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [hpres_gz "path" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact hpath_f
  let gw' : GzWitness := { gw with msg? := if clearMsg then none else gw.msg? }
  have hgw'_eq : (if clearMsg then { gw with msg? := none } else gw) = gw' := by cases clearMsg <;> cases gw <;> rfl
  rw [hgw'_eq]
  have hnd' : gw'.ownedList.Nodup := by rw [← hgw'_eq]; cases clearMsg; exact hnd; exact gw_nodup_clear_msg hnd
  have hmsg' : match gw'.msg? with
      | none => readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      | some mb => ∃ mlen, HeapRwBlock m' mb (mlen + 1) 1 ∧ m'.strlenAt mb 0 = some mlen ∧ readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) := by
    dsimp only [gw']; cases clearMsg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmsg_ok ⊢
      cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg_m; rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmsg_m
      | some mb =>
        rw [hmg] at hmsg_m; obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, hmsz, hmal⟩, hmlen, hmf⟩ := hmsg_m
        have hmb_ng : mb ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
        have hmb_eq : m'.blocks mb = m.blocks mb := heff.2.2.2.2.1 mb (by simp [hmb]) (hnt mb hmb_ng) id (fun ⟨hc, _⟩ => by cases hc) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmg])).2) (fun _ => hstr_eq)
        exact ⟨mlen, ⟨mblk, hmb_eq.trans hmb, hmk, hmp, hmsz, hmal⟩, by rwa [strlenAt_of_blocks_eq hmb_eq], by rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmf⟩
    · simp only [↓reduceIte] at hmsg_ok ⊢; exact hmsg_ok
  refine ⟨hnd', hgz_blk', ⟨plen, ⟨pblk, hpb_eq.trans hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, by rwa [strlenAt_of_blocks_eq hpb_eq], hpath_f'⟩, hmsg',
    mode, fd, size, wantN, direct, again', past', level, strat, skip', err', xHaveN, xPos',
    ?_, ?_, ?_, hwant_f', ?_, hagain_f', hpast_f', ?_, ?_, hskip_f', herr_f', hxhave_f', hxpos_f',
    b1, ?_, hwant_lo', hwant_hi', hsize_or' size f3, hbnds'.1, hbnds'.2.1, hbnds'.2.2.1, hbnds'.2.2.2.1, fun hm_w => hbnds'.2.2.2.2 (hm_w ▸ f1), ?_, ?_, ?_, ?_, ?_⟩
  · unfold readIntField?; rw [hpres_gz "mode" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f1
  · unfold readIntField?; rw [hpres_gz "fd" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f2
  · unfold readNatField?; rw [hpres_gz "size" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f3
  · unfold readIntField?; rw [hpres_gz "direct" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact f5
  · unfold readIntField?; rw [hpres_gz "level" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact f8
  · unfold readIntField?; rw [hpres_gz "strategy" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact f9
  · dsimp only [gw']; refine ⟨?_, herr_rng'⟩; cases clearMsg; simpa using hmsg_ok.2; simp
  · intro hm_r
    obtain ⟨junk, how, start, eof0, hj, hh, hst, _, hst0, hjb, hs0h, hsph, hhow1_0, _⟩ := hmr hm_r
    obtain ⟨eof', heof'⟩ := heof_f' (hm_r ▸ f1)
    have hreach : (how = 1 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) := by
      rcases Nat.eq_zero_or_pos size with rfl | hsz_pos
      · exact fun _ => (hsz0_ok f3).2
      · rcases (hread_ok size f3 hsz_pos (hm_r ▸ f1)).1 with hav_disj | hav0
        · have hav_eq : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
              readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" := by
            unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]
          exact fun hh1 => by rw [hav_eq]; exact hhow1_0 hh1
        · exact fun _ => hav0
    refine ⟨junk, how, start, eof', ?_, ?_, ?_, heof', hst0, hjb, hs0h, hsph, hreach, hag_eof eof' heof'⟩
    · unfold readIntField?; rw [hpres_gz "junk" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hj
    · unfold readIntField?; rw [hpres_gz "how" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hh
    · unfold readIntField?; rw [hpres_gz "start" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact hst
  · intro hm_w; obtain ⟨rst, hrst⟩ := hmw hm_w; refine ⟨rst, ?_⟩
    unfold readIntField?; rw [hpres_gz "reset" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact hrst
  · intro hsz; subst hsz; obtain ⟨h1, h2, h3, _, _, _, h7, h8⟩ := hsz0 rfl; obtain ⟨hxh0, hav0⟩ := hsz0_ok f3
    exact ⟨h1, h2, h3, hxh0, hag_sz0 f3, hav0, h7, h8⟩
  · rintro ⟨hsz_pos, hm_r⟩
    obtain ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f,
      hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hiw, hacc, hhead, ⟨smsg, hsmsg_f, hsmsg_ok⟩, ⟨nextIn, availIn, hni_f, havi_f, hni_ok⟩, _⟩ := hread ⟨hsz_pos, hm_r⟩
    obtain ⟨hav_ok, hxh_le, hxh_next⟩ := hread_ok size f3 hsz_pos (hm_r ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hiw_eq' : ∀ b ∈ iw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbi, _, _⟩ := hiw.owned_heap b hb; simp [hbi])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      InflateStateInv.congr_blocks rfl hiw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide)⟩ hroG hiw,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      by rw [readField?_congr_block prog.tags (hiw_eq' iw.stBid (List.Mem.head _))]; exact hhead,
      ⟨smsg, by rw [hst_hi "msg" _ (by gz_schema_field_tac) (by decide)]; exact hsmsg_f,
        hsmsg_ok.imp id fun ⟨mb, mblk, heq, hbm, hbk, hbp, ml, hml⟩ => ⟨mb, mblk, heq, (hroG mb mblk hbm hbk hbp).trans hbm, hbk, hbp, ml, by rwa [strlenAt_of_blocks_eq (hroG mb mblk hbm hbk hbp)]⟩⟩,
      ?_, fun _ => ⟨hxh_le, hxh_next.imp id fun hx => hx outBid outBlk houtw hout_m⟩⟩
    · have hni' : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn := by
        rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2.1; dsimp only; omega)]; exact hni_f
      rcases hav_ok with hav_disj | hav0
      · exact ⟨nextIn, availIn, hni', by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi_f, hni_ok⟩
      · exact ⟨nextIn, 0, hni', hav0, Or.inl ⟨rfl, hni_ok.elim And.right fun ⟨o, heq, hle, _⟩ => Or.inr ⟨o, by omega, heq⟩⟩⟩
  · rintro ⟨hsz_pos, hm_w⟩
    obtain ⟨hd_b, _, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hwi, hdir1, hdir0⟩ := hwrite ⟨hsz_pos, hm_w⟩
    obtain ⟨hxh0, hav_disj, hxn_disj⟩ := hwrite_ok size f3 hsz_pos (hm_w ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, hxh0, inBid, inBlk, hinw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      fun _ => let ⟨ni, avi, hni, havi, hok⟩ := hwi rfl; ⟨ni, avi,
        by rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2.1; dsimp only; omega)]; exact hni,
        by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi, hok⟩,
      fun hd1 => hdir1 hd1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytes, hslk_d⟩ := hdir0 hd0
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hdw_eq' : ∀ b ∈ dw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbd, _, _⟩ := hdw.owned_heap b hb; simp [hbd])
    have hxnext' : readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) := by
      rw [readField?_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
        (fun r hr _ => by have := hxn_disj r hr; have hv8 : (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))).toInt.toNat = 8 := rfl; rw [hv8, sizeofTy_ptr]; omega)]; exact hxnext
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      DeflateStateInv.congr_blocks hdw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide),
         hst_hi "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdw,
      by rw [readField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hgzhd,
      ⟨wrap_v, by rw [readIntField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hwrap_f, hwrap_nz⟩,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      hxnext', by rw [hst_hi "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
      by unfold readNatField?; rw [hst_hi "avail_out" _ (by gz_schema_field_tac) (by decide)]; exact havo, hle1, hle2, hbytes, hslk_d.congr_block (hdw_eq' dw.stBid (.head _))⟩

/-! ## 5. Splitting a footprint: `gz_state` block versus the rest -/

/-- `base` with block `b` taken from `src` (used to split an `OSLocalEffect` into the `gz_state`
part and the buffer part). -/
def overlayBlock (base src : Mem) (b : BlockId) (hle : src.nextBlock ≤ base.nextBlock) : Mem where
  blocks := fun x => if x = b then src.blocks b else base.blocks x
  nextBlock := base.nextBlock
  fresh := fun x hx => by
    by_cases hxb : x = b
    · subst hxb; simp only [↓reduceIte]; exact src.fresh _ (Nat.le_trans hle hx)
    · simp only [hxb, ↓reduceIte]; exact base.fresh x hx

theorem overlayBlock_self {base src : Mem} {b : BlockId} {hle : src.nextBlock ≤ base.nextBlock} :
    (overlayBlock base src b hle).blocks b = src.blocks b := by simp [overlayBlock]

theorem overlayBlock_ne {base src : Mem} {b x : BlockId} {hle : src.nextBlock ≤ base.nextBlock} (hx : x ≠ b) :
    (overlayBlock base src b hle).blocks x = base.blocks x := by simp [overlayBlock, hx]

/-- The `gz_state` half of an `OSLocalEffect` without mutated blocks or frees: restoring the old
`gz_state` block in the final memory, the remaining step only touches `gz` ranges. -/
theorem OSLocalEffect.overlay_gz {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {a : BlockId → Prop} {gz : BlockId} {gblk : Block}
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) a (fun _ => False))
    (hg : m.blocks gz = some gblk) (hge : gz ≠ os.errnoBlk) (hgs : os.strerrorBlk ≠ some gz) :
    OSLocalEffect (overlayBlock m' m gz heff.1) m' os' os' (mr.filter (fun r => r.1 = gz))
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  obtain ⟨_, herrEq, _, _, hpres, hmut, _, _, _, _⟩ := heff
  have hg' : ∃ blk', m'.blocks gz = some blk' ∧ BlockMetaEq gblk blk' ∧
      ∀ i, ¬ InMutRanges mr gz i → blk'.bytes i = gblk.bytes i := by
    by_cases ht : TouchesBlock mr gz
    · obtain ⟨blk', h1, h2, h3⟩ := hmut gz gblk hg hge (Or.inl ht) id (fun h => absurd h hgs)
      exact ⟨blk', h1, h2, h3 id⟩
    · exact ⟨gblk, (hpres gz (by simp [hg]) ht id id hge (fun h => absurd h hgs)).trans hg, BlockMetaEq.refl _,
        fun _ _ => rfl⟩
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hg'
  have hin : ∀ i, InMutRanges (mr.filter (fun r => r.1 = gz)) gz i ↔ InMutRanges mr gz i := fun i =>
    ⟨fun ⟨r, hr, h1, h2⟩ => ⟨r, (List.mem_filter.mp hr).1, h1, h2⟩,
     fun ⟨r, hr, h1, h2⟩ => ⟨r, List.mem_filter.mpr ⟨hr, by simpa using h1⟩, h1, h2⟩⟩
  have htouch : ∀ x, TouchesBlock (mr.filter (fun r => r.1 = gz)) x → x = gz := fun x ⟨r, hr, hrx⟩ => by
    have := (List.mem_filter.mp hr).2; simp only [decide_eq_true_eq] at this; rw [← hrx, this]
  refine ⟨Nat.le_refl _, rfl, id, Or.inl rfl, fun x hx hnt _ _ _ _ => ?_, fun x blk hx _ htm _ _ => ?_,
    fun eblk he _ _ => ?_, fun _ hf => hf.elim, fun x blk hx hx' => ?_, fun x blk hx hx' => ?_⟩
  · by_cases hxg : x = gz
    · subst hxg; rw [overlayBlock_self, hg, hb']
      have hblk_eq : blk' = gblk := by
        cases blk'; cases gblk
        obtain ⟨h1, h2, h3, h4, h5⟩ := hmeta
        simp only at h1 h2 h3 h4 h5
        subst h1 h2 h3 h4 h5
        congr 1
        · funext i; exact hbytes i (fun hi => hnt ⟨_, ((hin i).mpr hi).choose_spec.1, ((hin i).mpr hi).choose_spec.2.1⟩)
      rw [hblk_eq]
    · rw [overlayBlock_ne hxg]
  · have hxg : x = gz := htm.elim (htouch x) False.elim
    subst hxg; rw [overlayBlock_self, hg] at hx; cases hx
    exact ⟨blk', hb', hmeta, fun _ i hi => hbytes i (fun h => hi ((hin i).mpr h))⟩
  · have hne : os'.errnoBlk ≠ gz := by rw [herrEq]; exact Ne.symm hge
    exact ⟨eblk, by rw [overlayBlock_ne hne] at he; exact he, BlockMetaEq.refl _, fun hc _ _ => hc⟩
  · by_cases hxg : x = gz
    · subst hxg; rw [hb'] at hx'; cases hx'
    · rw [overlayBlock_ne hxg] at hx; rw [hx] at hx'; cases hx'
  · by_cases hxg : x = gz
    · subst hxg; rw [overlayBlock_self, hg] at hx; cases hx
    · rw [overlayBlock_ne hxg] at hx; rw [hx] at hx'; cases hx'

/-- Splitting the `gz_load` footprint (ranges in `gz_state`, the `have` cell `hb`, and the buffer
block `bb`, no frees/allocations, `strerror` unchanged): the intermediate memory `m1` (the final
memory with the old `gz_state` block) satisfies the invariant (`read` keeps bytes concrete), and
`m1 → m'` only touches `gz_state` ranges. -/
theorem gzLoad_split {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {mr : List (BlockId × Nat × Nat)}
    {a : BlockId → Prop} {hb bb : BlockId}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os')
    (hinv : GzStateInvBase false true true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hstrv : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList))
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) a (fun _ => False))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk)
    (hmr : ∀ r ∈ mr, r.1 = gw.gzBid ∨ r.1 = hb ∨ r.1 = bb)
    (hhb : hb = gw.gzBid ∨ (hb ∉ gw.ownedList ∧ ∀ blk, m.blocks hb = some blk → blk.perm = .rw))
    (hbb_gz : bb ≠ gw.gzBid) (hbb_path : bb ≠ gw.pathBid) (hbb_msg : gw.msg? ≠ some bb)
    (hbb_strm : bb ∉ GzWitness.streamOwnedList gw.stream?)
    (hbb_rw : ∀ blk, m.blocks bb = some blk → blk.perm = .rw)
    (hbb_conc : ∀ blk, m.blocks bb = some blk → ∃ blk', m'.blocks bb = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, (∃ u : UInt8, blk.bytes i = .byte u) → ∃ u : UInt8, blk'.bytes i = .byte u) :
    ∃ m1 : Mem, GzStateInvBase false true true prog.tags gEnv m1 gw ∧
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 ∧
      OSLocalEffect m1 m' os' os' (mr.filter (fun r => r.1 = gw.gzBid)) (fun _ => False) (fun _ => False) (fun _ => False) ∧
      LibGlobalsOk prog gEnv m0 os0 m1 os' ∧ m1.blocks gw.gzBid = m.blocks gw.gzBid ∧
      (∀ x, x ≠ gw.gzBid → m1.blocks x = m'.blocks x) := by
  have hgz_mem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw.gzBid hgz_mem
  have hge : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_mem).2
  have hgs : os.strerrorBlk ≠ some gw.gzBid := fun h => (hstrv _ h).1 hgz_mem
  refine ⟨overlayBlock m' m gw.gzBid heff.1, ?_, ?_, OSLocalEffect.overlay_gz heff hgb hge hgs, ?_, overlayBlock_self,
    fun x hx => overlayBlock_ne hx⟩
  · refine gzStateInvBase_of_concrete_write hinv hmode hbb_gz hbb_path hbb_msg hbb_strm hbb_rw
      (fun x hxb hx => ?_) (fun blk hblk => ?_)
    · by_cases hxg : x = gw.gzBid
      · subst hxg; exact overlayBlock_self
      · rw [overlayBlock_ne hxg]
        have hxhb : x ≠ hb := by
          intro heq; subst heq
          rcases hhb with h1 | ⟨hno, hrw⟩
          · exact hxg h1
          · rcases hx with hx | ⟨blk, hb1, _, hp⟩
            · exact hno hx
            · rw [hrw blk hb1] at hp; cases hp
        have hnt : ¬ TouchesBlock mr x := fun ⟨r, hr, hrx⟩ => by
          rcases hmr r hr with h1 | h1 | h1 <;> rw [hrx] at h1
          · exact hxg h1
          · exact hxhb h1
          · exact hxb h1
        have hxe : x ≠ os.errnoBlk := by
          rcases hx with hx | ⟨blk, hb1, hk, hp⟩
          · rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hx).2
          · intro heq; subst heq; obtain ⟨eb, he, _, _, hep, _⟩ := hlib.2.2.errnoValid
            rw [he] at hb1; cases hb1; rw [hep] at hp; cases hp
        have hsome : (m.blocks x).isSome = true := by
          rcases hx with hx | ⟨blk, hb1, _⟩
          · obtain ⟨blk, hb1, _⟩ := hinv.owned_heap x hx; simp [hb1]
          · simp [hb1]
        exact heff.2.2.2.2.1 x hsome hnt id id hxe (fun _ => hstr_eq)
    · rw [overlayBlock_ne hbb_gz]; exact hbb_conc blk hblk
  · rw [readIntField?_congr_block prog.tags overlayBlock_self]; exact hmode
  · obtain ⟨hinit, hro, hbase⟩ := hlib'
    obtain ⟨eb, he, hrest⟩ := hbase.errnoValid
    have hge' : os'.errnoBlk ≠ gw.gzBid := by rw [heff.2.1]; exact Ne.symm hge
    refine ⟨hinit, hro, fun x hm0 hne => ?_, hbase.errnoBlkEq, ⟨eb, by rw [overlayBlock_ne hge']; exact he, hrest⟩,
      fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
    by_cases hxg : x = gw.gzBid
    · subst hxg; have := Option.isNone_iff_eq_none.mp (hfresh _ hgz_mem).1; rw [this] at hm0; cases hm0
    · rw [overlayBlock_ne hxg]; exact hbase.roGlobals x hm0 hne

end Zlib.Proof
