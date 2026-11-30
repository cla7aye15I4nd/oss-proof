import Zlib.Proof.Inflate.Main.Term

/-!
# `Zlib.Proof.InflateMainHeadBase` — AST, corrected loop invariant and case-theorem shape for the
gzip/zlib header modes of `inflate()`

* `ifHeadTail`: the annotated `case HEAD:` body (switch items 1..16), bridged to the raw switch
  list by `rfl` (`ifSwitchList_head`).
* `IfLoopInvL`: `IfLoopInv` plus the two loop-carried facts the header modes need and that the
  frozen invariant does not carry (gaps G9, G10 below).
* `IfInvStep`: the missing shared lemma "`InflateStateInv` survives scalar writes of the header
  fields" (G11), carried as an explicit hypothesis.

## Gap list (continued from `InflateMainEnv`; G9/G10 are the shared numbers there)

* G9 (shared, now an `IfHead` field in `InflateMainTerm`): loop-carry `mode ≠ BAD → ret = 0`.
  Here: clause `ret0` of `IfLoopInvL`.
* G11 (missing shared lemma): `InflateStateInv` survives the header-mode scalar stores
  (`mode`, `wbits`, `check`, `dmax`, `flags`, `length`).  Stated as `IfInvStep`, PROVED in
  `InflateMainHeadInv` (`ifInvStep_holds`).
* G12 (`IfLoopInv` / `IfHeadContract`, real for every `head != NULL` branch): (a) nothing
  loop-carries `state->head = head0` (`inflate()` never stores it; clause `head0` of
  `IfLoopInvL` carries `sf.head = ctx.head0`); (b) `IfHeadContract` is stated at `mIn` only:
  the loop needs it at the current memory (the header cell is only written by `inflate()`'s own
  `done/text/time/xflags/os/extra_len/hcrc` stores and the NULL stores to `extra/name/comment`);
  (c) its EXTRA clause `length ≤ extra_len ≤ 65535` is only given when the call *starts* in
  EXTRA; reaching EXTRA from EXLEN inside the loop needs it re-established (`length = extra_len
  = hold & 0xffff` there), i.e. it must be loop-carried, not an entry fact.  The case theorems
  here assume `head0 = NULL` (`HeadEntry.head0`), so every `head != NULL` arm is dead.
* G13 (`IfLoopInv`, real for HEAD's ghost `noInput`): nothing says that at HEAD no input was
  consumed yet; with `bits0 = 0` but `have < in` and `bits` up to 39, `NbAgree` from
  `vc_needbits` cannot show `have' < in` after `NEEDBITS(16)`.  Fix: loop-carry
  `mode = HEAD → have = in` (HEAD is never re-entered; `LOAD()` gives `have = avail_in`).
  Clause `headIn` of `IfLoopInvL`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. Annotated `case HEAD:` body -/

/-- `do { body } while (0);` with the trivial annotation. -/
def ifDw0 (ss : List AnnStmt) : AnnStmt :=
  .doWhileLoop (.block ss) (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- `BITS(n)` = `((unsigned)hold & ((1U << (n)) - 1))`. -/
def hdBitsE (n : Int) : CExpr :=
  .paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.paren (.lit n)))) (.lit 1))))

/-- `NEEDBITS(n)` for a literal `n`. -/
def ifNeedAnn (ctx : IfCtx) (strict : Bool) (n : Nat) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit n))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInv ctx strict (fun _ => n)) ifNeedbitsMeas ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ifInitBitsAnn : AnnStmt :=
  ifDw0 [ .expr (.assign .eq (.var "hold") (.lit 0)), .expr (.assign .eq (.var "bits") (.lit 0)) ]

def ifDropAnn (n : Int) : AnnStmt :=
  ifDw0 [ .expr (.assign .shrEq (.var "hold") (.paren (.lit n))),
          .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.lit n)))) ]

def hdSetMode (name : String) : CExpr := .assign .eq (.arrow (.var "state") "mode") (.var name)

def ifMsg (str : String) : CExpr :=
  .assign .eq (.arrow (.var "strm") "msg") (.cast (.ptr (.const_ (.int .i8))) (.strLit str))

/-- `strm->msg = "..."; state->mode = BAD; break;` -/
def ifBadBlock (str : String) : AnnStmt :=
  .block [ .expr (ifMsg str), .expr (hdSetMode "BAD"), .breakStmt ]

/-- `CRC2(state->check, hold)`. -/
def ifCrc2Ann : AnnStmt :=
  ifDw0 [
    .expr (.assign .eq (.index (.var "hbuf") (.lit 0)) (.cast (.int .u8) (.paren (.var "hold")))),
    .expr (.assign .eq (.index (.var "hbuf") (.lit 1))
      (.cast (.int .u8) (.paren (.binary .shr (.paren (.var "hold")) (.lit 8))))),
    .expr (.assign .eq (.arrow (.var "state") "check")
      (.call (.var "crc32") [.arrow (.var "state") "check", .var "hbuf", .lit 2])) ]

/-- `if (state->wrap == 0) { state->mode = TYPEDO; break; }` -/
def ifHeadWrap0 : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "wrap") (.lit 0))
    (.block [ .expr (hdSetMode "TYPEDO"), .breakStmt ]) none

/-- The gzip-magic arm. -/
def ifHeadGzip : AnnStmt :=
  .ifStmt (.logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 2)))
      (.binary .eq (.var "hold") (.lit 35615 .i32 .none .hex)))
    (.block [
      .ifStmt (.binary .eq (.arrow (.var "state") "wbits") (.lit 0))
        (.expr (.assign .eq (.arrow (.var "state") "wbits") (.lit 15))) none,
      .expr (.assign .eq (.arrow (.var "state") "check")
        (.call (.var "crc32") [.lit 0 .i64 .L, .lit 0, .lit 0])),
      ifCrc2Ann,
      ifInitBitsAnn,
      .expr (hdSetMode "FLAGS"),
      .breakStmt ]) none

/-- `if (state->head != Z_NULL) state->head->done = -1;` -/
def ifHeadDone : AnnStmt :=
  .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
    (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "done") (.unary .neg (.lit 1)))) none

/-- The zlib header check `!(wrap & 1) || ((BITS(8) << 8) + (hold >> 8)) % 31`. -/
def ifHeadCheckC : CExpr :=
  .logOr (.unary .logNot (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 1))))
    (.binary .mod
      (.paren (.binary .add (.paren (.binary .shl (hdBitsE 8) (.lit 8)))
        (.paren (.binary .shr (.var "hold") (.lit 8)))))
      (.lit 31))

def ifHeadWinC : CExpr :=
  .logOr (.binary .gt (.var "len") (.lit 15))
    (.paren (.logAnd (.binary .ne (.arrow (.var "state") "wbits") (.lit 0))
      (.binary .gt (.var "len") (.arrow (.var "state") "wbits"))))

/-- The zlib-header part after the `head` store (items 5..16). -/
def ifHeadZlib : List AnnStmt :=
  [ .ifStmt ifHeadCheckC (ifBadBlock "incorrect header check") none,
    .ifStmt (.binary .ne (hdBitsE 4) (.lit 8)) (ifBadBlock "unknown compression method") none,
    ifDropAnn 4,
    .expr (.assign .eq (.var "len") (.binary .add (hdBitsE 4) (.lit 8))),
    .ifStmt ifHeadWinC (ifBadBlock "invalid window size") none,
    .ifStmt (.binary .eq (.arrow (.var "state") "wbits") (.lit 0))
      (.expr (.assign .eq (.arrow (.var "state") "wbits") (.var "len"))) none,
    .expr (.assign .eq (.arrow (.var "state") "dmax") (.binary .shl (.lit 1 .u32 .U) (.var "len"))),
    .expr (.assign .eq (.arrow (.var "state") "flags") (.lit 0)),
    .expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check")
      (.call (.var "adler32") [.lit 0 .i64 .L, .lit 0, .lit 0]))),
    .expr (.assign .eq (.arrow (.var "state") "mode")
      (.cond (.binary .bitAnd (.var "hold") (.lit 512 .i32 .none .hex)) (.var "DICTID") (.var "TYPE"))),
    ifInitBitsAnn,
    .breakStmt ]

/-- Annotated `case HEAD:` body (switch items 1..16). -/
def ifHeadTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  ifHeadWrap0 :: ifNeedAnn ctx strict 16 :: ifHeadGzip :: ifHeadDone :: ifHeadZlib

theorem ifSwitchList_head (ctx : IfCtx) (strict : Bool) :
    ifSwitchList.take 17 = .caseStmt 16180 .nop :: AnnStmt.eraseList (ifHeadTail ctx strict) := rfl

/-! ## 2. Corrected loop invariant (G9, G12a, G13) and the transfer lemma (G11) -/

/-- The six header fields `IfHead.headFix` pins. -/
abbrev hdrFixFields : List String := ["extra", "extra_max", "name", "name_max", "comment", "comm_max"]

/-- `IfHead.headFix` (relaxed form, G15): the six pointer / capacity fields unchanged since entry,
or (for `extra` / `name` / `comment`) now `Z_NULL`. -/
abbrev HdrFix (ctx : IfCtx) (m : Mem) : Prop :=
  ∀ f ∈ (["extra", "extra_max", "name", "name_max", "comment", "comm_max"] : List String),
    readField? ctx.prog.tags m ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f ∨
    ((f = "extra" ∨ f = "name" ∨ f = "comment") ∧
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f = some .null)

/-- G12b (as carried by these proofs): `InflateHeaderReady` at the current memory and
`HdrFix` (`IfHead.headFix`). -/
def IfHeadOk0 (ctx : IfCtx) (m : Mem) : Prop :=
  ctx.head0 = .null ∨
  (InflateHeaderReady ctx.prog.tags (fun b => b ∈ ctx.iw.ownedList) m ctx.head0 ∧ HdrFix ctx m)

/-- The memory facts the header proofs carry: `IfHeadOk0` and the readable totals (G28). -/
def IfHeadOk (ctx : IfCtx) (m : Mem) : Prop := IfHeadOk0 ctx m ∧ IfTotals ctx m

/-- Transport of one `HdrFix` clause along an equality of the current reads. -/
theorem HdrFix.tr {ctx : IfCtx} {m m' : Mem} {f : String}
    (e : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f)
    (h : readField? ctx.prog.tags m ctx.head0 "gz_header_s" f =
        readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f ∨
      ((f = "extra" ∨ f = "name" ∨ f = "comment") ∧
        readField? ctx.prog.tags m ctx.head0 "gz_header_s" f = some .null)) :
    readField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
        readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f ∨
      ((f = "extra" ∨ f = "name" ∨ f = "comment") ∧
        readField? ctx.prog.tags m' ctx.head0 "gz_header_s" f = some .null) := by
  rcases h with h | ⟨a, b⟩
  · exact Or.inl (e.trans h)
  · exact Or.inr ⟨a, e.trans b⟩

/-- Body of the shared `IfLoopInv` at given witnesses. -/
def IfLoopBody (ctx : IfCtx) (n : Nat) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals)
    (s : SymState) : Prop :=
  IfCore ctx rv sf sv s ∧
  InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw ∧
  IfGhost ctx rv sf ∧ IfMsgOk ctx s.mem ∧ n = ifMeas ctx s

/-- The loop invariant of these proofs is exactly the shared `IfLoopInvS` (`InflateMainTerm`). -/
abbrev IfLoopInvL (ctx : IfCtx) (n : Nat) (s : SymState) : Prop := IfLoopInvS ctx n s

theorem IfLoopInvL.toLoopInv {ctx : IfCtx} {n : Nat} {s : SymState} (h : IfLoopInvL ctx n s) :
    IfLoopInv ctx n s := by
  obtain ⟨rv, sf, sv, hh, hn⟩ := h
  exact ⟨rv, sf, sv, hh.core, hh.inv, hh.ghost, hh.msg, hn⟩

theorem Writable.congr_blk {m m' : Mem} {p : Val} {n : Nat} (h : Writable m p n)
    (heq : ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b) : Writable m' p n := by
  obtain ⟨b, off, blk, rfl, hb, hp, hin⟩ := h
  exact ⟨b, off, blk, rfl, (heq b rfl).trans hb, hp, hin⟩

theorem IfHeadOk0.entry (ctx : IfCtx) : IfHeadOk0 ctx ctx.mIn := by
  rcases ctx.hheadC with h0 | ⟨hr, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hr, fun _ _ => Or.inl rfl⟩

/-- Current header blocks are entry header blocks. -/
theorem IfHeadOk.tie {ctx : IfCtx} {m : Mem} {b : BlockId}
    (hfix : HdrFix ctx m)
    (hb : IfHeadBlk ctx.prog.tags m ctx.head0 b) : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b := by
  rcases hb with h1 | ⟨f, hf, p, hp, hpb⟩
  · exact Or.inl h1
  · have hmem : f ∈ (["extra", "extra_max", "name", "name_max", "comment", "comm_max"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp
    rcases hfix f hmem with e | ⟨_, e⟩
    · exact Or.inr ⟨f, hf, p, e.symm.trans hp, hpb⟩
    · rw [e] at hp; cases hp; cases hpb

/-- `IfHeadOk` only depends on the entry header blocks. -/
theorem IfHeadOk0.congr {ctx : IfCtx} {m m' : Mem} (h : IfHeadOk0 ctx m)
    (heq : ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b → (m.blocks b).isSome = true →
      m'.blocks b = m.blocks b) :
    IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨elen, hel⟩, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
    hcp, hcm, hwe, hwn, hwc, d1, d2, d3, d4, d5, d6⟩⟩, hfix⟩
  · exact Or.inl h0
  have htie := fun b (hb : IfHeadBlk ctx.prog.tags m ctx.head0 b) => IfHeadOk.tie hfix hb
  obtain ⟨hb, ho, hblk, hptr, hbb, hbp, hbin, hbal⟩ := htc
  have hhb : m'.blocks hb = m.blocks hb :=
    heq hb (htie hb (Or.inl (by rw [hptr]; rfl))) (by rw [hbb]; rfl)
  have rf : ∀ f, readField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f := fun f => by
    rw [hptr]; exact readField?_congr_block _ hhb
  have rn : ∀ f, readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
      readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" f := fun f => by
    unfold readNatField?; rw [rf]
  have hblkE : ∀ f ∈ (["extra", "name", "comment"] : List String), ∀ p n,
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f = some p → Writable m p n →
      ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b := by
    intro f hf p n hp hw b hb'
    obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := hw
    subst hp1
    simp only [PtrBlock, Option.some.injEq] at hb'
    subst hb'
    exact heq b1 (htie b1 (Or.inr ⟨f, hf, _, hp, rfl⟩)) (by rw [hb1]; rfl)
  have hW : ∀ f ∈ (["extra", "name", "comment"] : List String), ∀ p n,
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f = some p →
      (p = .null ∨ (Writable m p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) →
      (p = .null ∨ (Writable m' p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) :=
    fun f hf p n hp hw => by
      rcases hw with h | ⟨hw, hd⟩
      · exact Or.inl h
      · exact Or.inr ⟨Writable.congr_blk hw (hblkE f hf p n hp hw), hd⟩
  exact Or.inr ⟨⟨⟨hb, ho, hblk, hptr, hhb.trans hbb, hbp, hbin, hbal⟩, hdj, ⟨elen, (rn _).trans hel⟩,
    ⟨ep, emax, np, nmax, cp, cmax, (rf _).trans hep, (rn _).trans hem, (rf _).trans hnp,
      (rn _).trans hnm, (rf _).trans hcp, (rn _).trans hcm,
      hW "extra" (by simp) ep emax hep hwe, hW "name" (by simp) np nmax hnp hwn,
      hW "comment" (by simp) cp cmax hcp hwc, d1, d2, d3, d4, d5, d6⟩⟩,
    fun f hf => HdrFix.tr (rf f) (hfix f hf)⟩

theorem HeaderDisjoint.of_fix {ctx : IfCtx} {m : Mem} {p : Val}
    (hfix : HdrFix ctx m)
    (h : HeaderDisjoint ctx.prog.tags ctx.mIn ctx.head0 p) :
    HeaderDisjoint ctx.prog.tags m ctx.head0 p := by
  have g : ∀ f, f ∈ (["extra", "extra_max", "name", "name_max", "comment", "comm_max"] : List String) →
      (∀ q, readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f = some q → PtrDisjoint q p) →
      ∀ q, readField? ctx.prog.tags m ctx.head0 "gz_header_s" f = some q → PtrDisjoint q p := by
    intro f hf hd q hq
    rcases hfix f hf with e | ⟨_, e⟩
    · exact hd q (e.symm.trans hq)
    · rw [e] at hq; cases hq; intro b hb; cases hb
  exact ⟨h.1, g "extra" (by simp) h.2.1, g "name" (by simp) h.2.2.1, g "comment" (by simp) h.2.2.2⟩

/-- `IfHeadOk` outside EXTRA gives `IfHead.headC` and `IfHead.headFix`. -/
theorem IfHeadOk0.toHead {ctx : IfCtx} {m : Mem} (h : IfHeadOk0 ctx m)
    (hmode : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" ≠ some 16185) :
    IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0 ctx.availIn0
      ctx.availOut0 m ctx.head0 ∧ HdrFix ctx m := by
  rcases h with h0 | ⟨hr, hfix⟩
  · refine ⟨Or.inl h0, fun f _ => Or.inl ?_⟩
    rw [h0]; rfl
  refine ⟨?_, hfix⟩
  rcases ctx.hheadC with h0 | ⟨_, hd1, hd2, hd3, _⟩
  · exact Or.inl h0
  refine Or.inr ⟨hr, HeaderDisjoint.of_fix hfix hd1, ?_, ?_, fun _ _ _ hm => absurd hm hmode⟩
  · rcases hd2 with h | h
    · exact Or.inl h
    · exact Or.inr (HeaderDisjoint.of_fix hfix h)
  · rcases hd3 with h | h
    · exact Or.inl h
    · exact Or.inr (HeaderDisjoint.of_fix hfix h)

theorem IfHeadOk0.ofHead {ctx : IfCtx} {m : Mem}
    (hc : IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0 ctx.availIn0
      ctx.availOut0 m ctx.head0)
    (hfix : HdrFix ctx m) : IfHeadOk0 ctx m := by
  rcases hc with h0 | ⟨hr, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hr, hfix⟩

theorem IfHeadOk.entry (ctx : IfCtx) : IfHeadOk ctx ctx.mIn := ⟨IfHeadOk0.entry ctx, IfTotals.entry ctx⟩

theorem IfHeadOk.congr {ctx : IfCtx} {m m' : Mem} (h : IfHeadOk ctx m)
    (heq : ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b → (m.blocks b).isSome = true →
      m'.blocks b = m.blocks b) (ht : IfTotals ctx m') :
    IfHeadOk ctx m' := ⟨h.1.congr heq, ht⟩

theorem IfHeadOk.toHead {ctx : IfCtx} {m : Mem} (h : IfHeadOk ctx m)
    (hmode : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" ≠ some 16185) :
    IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0 ctx.availIn0
      ctx.availOut0 m ctx.head0 ∧ HdrFix ctx m := h.1.toHead hmode

theorem IfHeadOk.ofHead {ctx : IfCtx} {m : Mem}
    (hc : IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0 ctx.availIn0
      ctx.availOut0 m ctx.head0)
    (hfix : HdrFix ctx m) (ht : IfTotals ctx m) : IfHeadOk ctx m := ⟨IfHeadOk0.ofHead hc hfix, ht⟩

theorem hd_tot_of_eq {ctx : IfCtx} {m m' : Mem} (h : IfTotals ctx m) (e : m' = m) : IfTotals ctx m' :=
  e ▸ h

theorem hd_tot_ne_st {ctx : IfCtx} {m m' : Mem} (h : IfTotals ctx m)
    (hblk : ∀ b, b ≠ ctx.iw.stBid → m'.blocks b = m.blocks b) : IfTotals ctx m' :=
  h.of_sb_eq (hblk _ ctx.sb_ne_st)

theorem IfStateAt.readNat_mode_b {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some sf.mode.toNat := by
  have h1 : readField? ctx.prog.tags m ctx.st "inflate_state" "mode" = some (.int .u32 sf.mode) :=
    (readField?_state_eq (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩)).trans
      (by simpa [Sem.readVal, CTy.unqual] using h _ (List.Mem.tail _ (List.Mem.head _)))
  unfold readNatField?; unfold IfCtx.st at h1; rw [h1]; rfl

theorem notEntry_of_range {m : Nat} (h1 : 16180 ≤ m) (h2 : m ≤ 16209) : ¬ IfEntryMode m := by
  have e1 : M_MEM = 16210 := rfl; have e2 : M_HEAD = 16180 := rfl
  simp only [IfEntryMode, e1, e2]; omega

/-- Out-block / `msg` frame of a header-mode step: transports `IfOutUnch` and `IfMsgC`. -/
def HdOutFr (ctx : IfCtx) (m m' : Mem) : Prop :=
  (∀ b, 0 < ctx.availOut0 → PtrBlock ctx.nextOut0 = some b → m'.blocks b = m.blocks b) ∧
  readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
    readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" ∧
  (∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b)

theorem HdOutFr.refl (ctx : IfCtx) (m : Mem) : HdOutFr ctx m m :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ => rfl⟩

theorem HdOutFr.of_eq {ctx : IfCtx} {m m' : Mem} (e : m' = m) : HdOutFr ctx m m' := by
  subst e; exact HdOutFr.refl ctx _

theorem HdOutFr.trans {ctx : IfCtx} {m1 m2 m3 : Mem} (h1 : HdOutFr ctx m1 m2) (h2 : HdOutFr ctx m2 m3) :
    HdOutFr ctx m1 m3 :=
  ⟨fun b hp hb => (h2.1 b hp hb).trans (h1.1 b hp hb), h2.2.1.trans h1.2.1,
   fun b blk hb hk hp => by
     have e := h1.2.2 b blk hb hk hp
     exact (h2.2.2 b blk (e.trans hb) hk hp).trans e⟩

theorem HdOutFr.ou {ctx : IfCtx} {rv rv' : IfRegs} {m m' : Mem} (h : HdOutFr ctx m m')
    (hu : IfOutUnch ctx rv m) (hl : rv'.left = rv.left) : IfOutUnch ctx rv' m' :=
  fun hl' b hpos hob => (h.1 b hpos hob).trans (hu (by rw [← hl]; exact hl') b hpos hob)

theorem HdOutFr.mc {ctx : IfCtx} {m m' : Mem} (h : HdOutFr ctx m m') (hm : IfMsgC ctx m) :
    IfMsgC ctx m' := hm.congr h.2.1 h.2.2

/-- A step that keeps every block other than the state, the stream and the stack cells. -/
theorem HdOutFr.of_oth {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m' : Mem} (hc : IfCore ctx rv sf sv s)
    (hoth : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ∉ ctx.stkBlks →
      m'.blocks b = s.mem.blocks b)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg") : HdOutFr ctx s.mem m' := by
  refine ⟨fun b hpos hpb => ?_, hrd, fun b blk hb hk hp => ?_⟩
  · have F := ctx.out_foreign hpos b hpb
    have hs : (s.mem.blocks b).isSome = true := by
      rcases hc.out_buf.2.2.1 with h0 | ⟨ob, oo, oblk, hpo, hob, _, _⟩
      · omega
      · rw [hpo] at hpb; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; rw [hob]; rfl
    exact hoth b hs (fun e => F.1 (e ▸ ctx.st_mem_owned)) F.2.1 F.2.2
  · have hst : b ≠ ctx.iw.stBid := by
      obtain ⟨stblk, hstb, hstk, _⟩ := hc.base.st_meta
      intro he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
    refine hoth b (by rw [hb]; rfl) hst ?_ ?_
    · intro he; subst he
      obtain ⟨_, _, blk', hpt, hb', hperm, _⟩ := hc.sb_tc
      cases hpt; rw [hb'] at hb; cases hb; rw [hperm] at hp; cases hp
    · intro hin
      obtain ⟨⟨hbk, hbb, _, _, hbkind⟩, ⟨⟨hblk, hhb, _, _, _, hkind, _⟩, _⟩,
        ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hc.stk_at
      simp only [IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl
      · rw [hbb] at hb; cases hb; rw [hbkind] at hk; cases hk
      · rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk
      · rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk

/-- A step that keeps every block other than the state block. -/
theorem HdOutFr.of_ne_st {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m' : Mem} (hc : IfCore ctx rv sf sv s)
    (hblk : ∀ b, b ≠ ctx.iw.stBid → m'.blocks b = s.mem.blocks b) : HdOutFr ctx s.mem m' :=
  HdOutFr.of_oth hc (fun b _ h1 _ _ => hblk b h1)
    (readField?_congr_block _ (hblk _ ctx.sb_ne_st))

/-- A write into a `gz_header` block. -/
theorem HdOutFr.of_head {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {lo hi : Nat}
    (hmut : MemMutRange m m' hb lo hi) (hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb)
    (hrw : ∀ blk, m.blocks hb = some blk → blk.perm = .rw) : HdOutFr ctx m m' := by
  have H := ctx.hheadBlks hb hhb
  refine ⟨fun b hpos hpb => hmut.2.1 b (fun e => H.2.2.2.1 hpos (e ▸ hpb)),
    readField?_congr_block _ (hmut.2.1 _ (fun e => H.2.1 e.symm)), fun b blk hb' _ hp => ?_⟩
  refine hmut.2.1 b (fun e => ?_)
  subst e
  rw [hrw blk hb'] at hp; cases hp

/-- Building the shared loop invariant from the facts these proofs carry. -/
theorem IfLoopInvL.mk' {ctx : IfCtx} {n : Nat} {s : SymState} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} (hc : IfCore ctx rv sf sv s)
    (hi : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hg : IfGhost ctx rv sf) (hm : IfMsgOk ctx s.mem) (hn : n = ifMeas ctx s)
    (hret : sf.mode.toNat ≠ M_BAD → rv.ret = .int .i32 0) (hhe : sf.head = ctx.head0)
    (hho : IfHeadOk ctx s.mem) (hnx : sf.mode.toNat ≠ 16185)
    (hin : sf.mode.toNat = M_HEAD → rv.have_ = ctx.availIn0)
    (hlf : IfLeaveFacts ctx rv sf s.mem)
    (hent : ¬ IfEntryMode sf.mode.toNat := by
      first | (dsimp only; decide) | decide | exact notEntry_of_range (by omega) (by omega)) :
    IfLoopInvL ctx n s := by
  obtain ⟨hC, hF⟩ := hho.toHead (by rw [hc.state_at.readNat_mode_b]; intro h; exact hnx (Option.some.inj h))
  exact ⟨rv, sf, sv, ⟨hc, hi, hg, hm, hret, hhe, hin, hC, hF, fun h => absurd h hent, hlf⟩, hn⟩

/-- Constraint on the header-mode scalar stores (`mode`, `wbits`, `check`, `dmax`, `flags`,
`length`): everything else unchanged, the new mode is not one of the decode modes with their own
`InflateStateInv` clauses, and `wbits` only moves from `0` to a value in `[8, 15]`. -/
def HdrFieldsStep (sf sf' : IfFields) : Prop :=
  sf' = { sf with mode := sf'.mode, wbits := sf'.wbits, check := sf'.check, dmax := sf'.dmax,
                  flags := sf'.flags, length := sf'.length, total := sf'.total } ∧
  16180 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16211 ∧
  ¬ (16197 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16205) ∧
  (sf'.wbits = sf.wbits ∨ (sf.wbits = 0 ∧ 8 ≤ sf'.wbits.toNat ∧ sf'.wbits.toNat ≤ 15)) ∧
  (16181 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16208 → 8 ≤ sf'.wbits.toNat) ∧
  sf'.mode.toNat ≠ 16180

/-- G11: the shared transfer lemma the header modes need (proved in `InflateMainHeadInv`). -/
def IfInvStep (ctx : IfCtx) : Prop :=
  ∀ (m m' : Mem) (os os' : OSState) (sf sf' : IfFields),
    InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw →
    IfStateAt ctx m sf → IfStateAt ctx m' sf' → HdrFieldsStep sf sf' → IfBase ctx m →
    IfBase ctx m' → IfFrame ctx m os → IfFrame ctx m' os' →
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw

/-! ## 3. Shape of a header-mode case theorem -/

/-- What a case body must deliver: on `break`, the corrected loop invariant at a strictly smaller
measure; on `goto inf_leave`, `IfLeavePost`. -/
structure IfCaseK (ctx : IfCtx) (n : Nat) (k : ContPost) : Prop where
  brk : ∀ s', ifMeas ctx s' < n → IfLoopInvL ctx (ifMeas ctx s') s' → k.onBreak s'
  leave : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s'

/-- Facts available at the `case HEAD:` label (from `IfLoopInvL` with `mode = HEAD`). -/
structure HeadEntry (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) :
    Prop where
  core : IfCore ctx rv sf sv s
  inv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw
  ghost : IfGhost ctx rv sf
  msg : IfMsgOk ctx s.mem
  mode : sf.mode.toNat = M_HEAD
  ret0 : rv.ret = .int .i32 0
  headC : sf.head = ctx.head0
  headOk : IfHeadOk ctx s.mem
  headIn : rv.have_ = ctx.availIn0
  ws : sf.wsize.toNat = ctx.wsize0
  lout : rv.left = rv.out
  ou : IfOutUnch ctx rv s.mem
  mc : IfMsgC ctx s.mem

theorem HeadEntry.of_loopInvL {ctx : IfCtx} {n : Nat} {s : SymState} (h : IfLoopInvL ctx n s)
    (hmode : ∀ sf, (∃ rv sv, IfCore ctx rv sf sv s) → sf.mode.toNat = M_HEAD) :
    ∃ rv sf sv, HeadEntry ctx rv sf sv s ∧ n = ifMeas ctx s := by
  obtain ⟨rv, sf, sv, hh, hn⟩ := h
  have hmo := hmode sf ⟨rv, sv, hh.core⟩
  exact ⟨rv, sf, sv, ⟨hh.core, hh.inv, hh.ghost, hh.msg, hmo, hh.ret0 (by rw [hmo]; decide),
    hh.head_eq, IfHeadOk.ofHead hh.headC hh.headFix hh.lf.2.2, hh.headIn hmo, hh.lf.2.1,
    Classical.byContradiction fun hne => absurd (hh.lf.1.1 hne) (by rw [hmo]; decide),
    hh.lf.1.2.1, hh.lf.1.2.2.1⟩, hn⟩

/-! ## 4. Sequencing helper (local copy of `Infback.ib_seq1`) -/

theorem if_seq1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl : List AnnStmt} (J : SymState → Prop)
    (hno1 : ∀ lbl, AnnStmt.annHasLabel lbl hd = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (h1 : vcStmtGen strict prog cfg contracts baseEnv retTy { k with normal := J } s hd)
    (h2 : ∀ s', J s' → vcStmtListGen strict prog cfg contracts baseEnv retTy k s' tl) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) := by
  have hno1' : ∀ lbl, AnnStmt.annHasLabelList lbl [hd] = false := fun lbl => by
    simp [AnnStmt.annHasLabelList, hno1 lbl]
  have h1' : vcStmtListGen strict prog cfg contracts baseEnv retTy { k with normal := J } s [hd] := by
    cases s; rw [vcStmtListGen_singleton_mk]; exact h1
  exact vcStmtListGen_append (ss1 := [hd]) (ss2 := tl) hno1' hno2 h1' h2

end Zlib.Proof.InflateMain
