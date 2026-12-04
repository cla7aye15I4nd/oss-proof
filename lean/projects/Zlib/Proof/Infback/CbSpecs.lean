import Zlib.Proof.Infback.Ctx
import Zlib.Proof.Infback.CallbacksIn

/-!
# `Zlib.Proof.InfbackCbSpecs` — `in()` / `out()` call specs from the per-call assumption
`SafeUserCallbacksIn` (replacement for `infbackInCallbackSpec` / `infbackOutCallbackSpec`, which
needed the global `hcb`)

Posts no longer claim that every pre-existing block survives a callback. They claim it only for
blocks satisfying `IbCbKeepP` (the stream / state / window blocks, library globals, `errno`, owned
and stream blocks, windows of `inflateBack` streams, blocks outside `userWrite ∪ userIn`, and stack
blocks other than the `in()` out-parameter cell), and that a block the callback creates outside
`userWrite` (resp. `userWrite ∪ userIn` for `in()`) is a read-only global. The `in()` post also
reports that the returned buffer is not in `userWrite`. The metadata of the `in()` out-parameter
cell is an explicit hypothesis `hcell` (not implied by `SafeUserCallbacksIn`, see the hand-off).
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

section
variable {prog : Prog} {m0 : Mem} {v : ClientView} {owned userWrite userIn : BlockSet}
  {userExt : ExtHandler} {sb : BlockId} {soff : Int64} {ibw : InflateBackWitness}

/-- Missing clause of the callback assumption: a callback does not turn an existing block into a
heap block. -/
def HeapStable (userExt : ExtHandler) : Prop :=
  ∀ sym args m os ret m' os', userExt sym args m os (.ok ret m' os') →
    ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.kind = .heap → blk.kind = .heap

/-- Blocks a callback leaves unchanged (except the `in()` out-parameter cell). -/
def IbCbKeepP (tags : TypeEnv) (m0 : Mem) (v : ClientView) (owned userWrite userIn : BlockSet)
    (sb : BlockId) (ibw : InflateBackWitness) (m : Mem) (os : OSState) (b : BlockId) : Prop :=
  b = sb ∨ b = ibw.stBid ∨ b = ibw.winBid ∨ (m0.blocks b).isSome = true ∨ b = os.errnoBlk ∨
  owned b ∨ (∃ key k, (key, k) ∈ v.streams ∧ key.1 = b) ∨
  (∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) ∨
  (∃ key st', (key, .inflateBack) ∈ v.streams ∧ (m.blocks key.1).isSome = true ∧
    (m.blocks st').isSome = true ∧
    readField? tags m (.ptr key.1 key.2) "z_stream_s" "state" = some (.ptr st' 0) ∧
    PtrBlock ((readField? tags m (.ptr st' 0) "inflate_state" "window").getD .null) = some b) ∨
  (¬ userWrite b ∧ ¬ userIn b) ∨ (∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)

theorem IbCbKeepP.congr {tags : TypeEnv} {m1 m2 : Mem} {os : OSState} {b : BlockId}
    (heq : ∀ x, (m1.blocks x).isSome = true → m2.blocks x = m1.blocks x)
    (h : IbCbKeepP tags m0 v owned userWrite userIn sb ibw m1 os b) :
    IbCbKeepP tags m0 v owned userWrite userIn sb ibw m2 os b := by
  have hsm : ∀ x blk, m1.blocks x = some blk → m2.blocks x = some blk :=
    fun x blk hx => (heq x (by simp [hx])).trans hx
  rcases h with h | h | h | h | h | h | h | ⟨blk, hbk, hk⟩ | ⟨key, st', hs', h1, h2, h3, h4⟩ | h |
    ⟨blk, hbk, hk⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨blk, hsm _ _ hbk, hk⟩)))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨key, st', hs', ?_, ?_, ?_, ?_⟩))))))))
    · rw [heq key.1 h1]; exact h1
    · rw [heq st' h2]; exact h2
    · rw [readField?_congr_block tags (heq key.1 h1)]; exact h3
    · rw [readField?_congr_block tags (heq st' h2)]; exact h4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨blk, hsm _ _ hbk, hk⟩)))))))))

theorem IbCbKeepP.stack {tags : TypeEnv} {m : Mem} {os : OSState} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .stack) :
    IbCbKeepP tags m0 v owned userWrite userIn sb ibw m os b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨blk, hb, hk⟩)))))))))

theorem IbCbKeepP.free {tags : TypeEnv} {m : Mem} {os : OSState} {b : BlockId}
    (hw : ¬ userWrite b) (hi : ¬ userIn b) :
    IbCbKeepP tags m0 v owned userWrite userIn sb ibw m os b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hi⟩)))))))))

/-- Preservation across one callback for a kept block. -/
theorem sucIn_keep_pres
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid)
    {sym : String} {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hext : userExt sym args m os (.ok ret m' os'))
    (hrst : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0))
    (hrwin : readField? prog.tags m (.ptr ibw.stBid 0) "inflate_state" "window" =
      some (.ptr ibw.winBid ibw.winOff))
    {b : BlockId} (hsome : (m.blocks b).isSome = true) (htgt : ∀ op noff, args ≠ [op, .ptr b noff])
    (hk : IbCbKeepP prog.tags m0 v owned userWrite userIn sb ibw m os b ∨
      (¬ userWrite b ∧ (args.length = 2 → ¬ userIn b))) :
    m'.blocks b = m.blocks b := by
  have hraw := (hs.2 sym args m os _ hext).2 ret m' os' rfl
  have hfp := hraw.2.2.1
  have hstk := hraw.2.2.2.2.2.2.2.2
  have hnot : ¬ userWrite b → (args.length = 2 → ¬ userIn b) → m'.blocks b = m.blocks b :=
    fun hw hi => hfp.1 b hsome (fun ha => by
      rcases ha.2.2.2 with h | ⟨hl, h⟩ | ⟨op, noff, h⟩
      · exact hw h
      · exact hi hl h
      · exact htgt op noff h)
  rcases hk with (h | h | h | h | h | h | ⟨key, k, h, hkb⟩ | ⟨blk, hb, hgk, hgp⟩ |
      ⟨key, st', hs', _, _, hrs', hpw⟩ | ⟨hw, hi⟩ | ⟨blk, hb, hkd⟩) | ⟨hw, hi⟩
  · subst h; exact hfp.1 _ hsome (fun ha => ha.2.1 (b, soff) .inflateBack hhas rfl)
  · subst h; exact hfp.1 _ hsome (fun ha => ha.1 (Or.inl hown_st))
  · subst h
    refine hfp.1 _ hsome (fun ha => ?_)
    have hw := ha.2.2.1 (sb, soff) hhas
    simp only [hrst, hrwin, Option.getD_some, PtrBlock] at hw
    exact hw rfl
  · exact hfp.1 b hsome (fun ha => ha.1 (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact hfp.1 b hsome (fun ha => ha.1 (Or.inr (Or.inl h)))
  · exact hfp.1 b hsome (fun ha => ha.1 (Or.inl h))
  · exact hfp.1 b hsome (fun ha => ha.2.1 key k h hkb)
  · exact hfp.1 b hsome (fun ha => ha.1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨blk, hb, hgk, hgp⟩)))))
  · refine hfp.1 b hsome (fun ha => ?_)
    have hw := ha.2.2.1 key hs'
    simp only [hrs', Option.getD_some] at hw
    exact hw hpw
  · exact hnot hw (fun _ => hi)
  · rw [(hstk b blk hb hkd).1 htgt, hb]
  · exact hnot hw hi

/-- A block created by a callback outside the callback's write sets is a read-only global. -/
theorem sucIn_new_ro
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    {sym : String} {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hext : userExt sym args m os (.ok ret m' os'))
    {b : BlockId} {blk : Block} (hn : m.blocks b = none) (hsm : m'.blocks b = some blk)
    (htgt : ∀ op noff, args ≠ [op, .ptr b noff])
    (hw : ¬ userWrite b) (hi : args.length = 2 → ¬ userIn b) :
    blk.kind = .global ∧ blk.perm = .ro := by
  have hfp := ((hs.2 sym args m os _ hext).2 ret m' os' rfl).2.2.1
  exact hfp.2 b blk hn hsm (fun ha => by
    rcases ha.2.2.2 with h | ⟨hl, h⟩ | ⟨op, noff, h⟩
    · exact hw h
    · exact hi hl h
    · exact htgt op noff h)

/-! ### `out()` -/

def IbOutPre2 (tags : TypeEnv) (sb : BlockId) (soff : Int64) (ibw : InflateBackWitness)
    (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  (∃ op buf len, args = [op, buf, .int .u32 len]) ∧
  (m.blocks sb).isSome = true ∧
  readField? tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0) ∧
  (m.blocks ibw.stBid).isSome = true ∧
  readField? tags m (.ptr ibw.stBid 0) "inflate_state" "window" = some (.ptr ibw.winBid ibw.winOff)

def IbOutPost2 (tags : TypeEnv) (m0 : Mem) (v : ClientView) (owned userWrite userIn : BlockSet)
    (sb : BlockId) (ibw : InflateBackWitness)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ op buf len r,
    args = [op, buf, .int .u32 len] ∧
    ret = .int .i32 r ∧
    os'.errnoBlk = os.errnoBlk ∧
    os'.strerrorBlk = os.strerrorBlk ∧
    os'.readBudget = os.readBudget ∧
    m.nextBlock ≤ m'.nextBlock ∧
    NoHeapLeak m m' owned ∧
    (∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.kind = .heap → blk.kind = .heap) ∧
    (∀ b, (m.blocks b).isSome = true →
      (IbCbKeepP tags m0 v owned userWrite userIn sb ibw m os b ∨ ¬ userWrite b) →
      m'.blocks b = m.blocks b) ∧
    (∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ userWrite b →
      blk.kind = .global ∧ blk.perm = .ro)

theorem ibOut2_pre_mono {tags : TypeEnv} {m_clean m : Mem} {os : OSState} {args : List Val}
    (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hlt : ∀ b ∈ bs, b < m.nextBlock)
    (hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : IbOutPre2 tags sb soff ibw m_clean os args) :
    IbOutPre2 tags sb soff ibw m os args := by
  rcases hpre with ⟨ha, hsb, hrst, hst, hrw⟩
  have hslot : StackSlotExt bs m_clean m := ⟨hle, habs, hag, hlt, hstk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hag sb (hslot.not_mem_of_isSome hsb)
  have hst_eq : m.blocks ibw.stBid = m_clean.blocks ibw.stBid := hag _ (hslot.not_mem_of_isSome hst)
  exact ⟨ha, hsb_eq ▸ hsb, by rwa [readField?_congr_block tags hsb_eq], hst_eq ▸ hst,
    by rwa [readField?_congr_block tags hst_eq]⟩

theorem ibOut2_post_stack {tags : TypeEnv} {m_clean m m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (bs : List BlockId)
    (_hle : m_clean.nextBlock ≤ m.nextBlock)
    (_habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (_hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (_hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (_hpre : IbOutPre2 tags sb soff ibw m_clean os args)
    (hpost : IbOutPost2 tags m0 v owned userWrite userIn sb ibw m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpost with ⟨_, _, _, _, _, _, _, _, _, hnext, _, _, hpres, _⟩
  have hk : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk :=
    fun b blk hb hkd => by
      exact (hpres b (by simp [hb]) (Or.inl (IbCbKeepP.stack hb hkd))).trans hb
  exact ⟨hnext, fun b _ blk hb hkd => hk b blk hb hkd, fun b blk hb hkd => ⟨blk, hk b blk hb hkd, hkd⟩⟩

theorem ibOut2_post_drop {tags : TypeEnv} {m_clean m m_after : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (_hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : IbOutPre2 tags sb soff ibw m_clean os args)
    (hpost : IbOutPost2 tags m0 v owned userWrite userIn sb ibw m os args rv m_after os') :
    IbOutPost2 tags m0 v owned userWrite userIn sb ibw m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpost with ⟨op, buf, len, r, rfl, rfl, herr, hstr, hbud, hnext, hnhl, hhk, hpres, hnew⟩
  have _ := hpre
  refine ⟨op, buf, len, r, rfl, rfl, herr, hstr, hbud, Nat.le_trans hle hnext, ?_, ?_, ?_, ?_⟩
  · intro b blk hsm hkd
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsm
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsm
      rcases hnhl b blk hsm hkd with h | h
      · exact Or.inl (by rw [← hag b hm]; exact h)
      · exact Or.inr h
  · intro b blk blk' hb hb' hk
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
    rw [dropBlks_blocks_not_mem m_after bs hb_not] at hb'
    exact hhk b blk blk' ((hag b hb_not).trans hb) hb' hk
  · intro b hsome hk
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hsome; cases hsome
    have hkm : IbCbKeepP tags m0 v owned userWrite userIn sb ibw m os b ∨ ¬ userWrite b :=
      hk.imp (IbCbKeepP.congr (fun x hx => hag x (fun hm => by rw [habs x hm] at hx; cases hx))) id
    rw [dropBlks_blocks_not_mem m_after bs hb_not, hpres b (by rw [hag b hb_not]; exact hsome) hkm,
      hag b hb_not]
  · intro b blk hnone hsome hw
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsome
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsome
      exact hnew b blk (by rw [hag b hm]; exact hnone) hsome hw

theorem ibOut2_post_of
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    {sym : String} {op buf : Val} {len : BitVec IntKind.u32.bits} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hpre : IbOutPre2 prog.tags sb soff ibw m os [op, buf, .int .u32 len])
    (he : userExt sym [op, buf, .int .u32 len] m os (.ok ret m' os')) :
    IbOutPost2 prog.tags m0 v owned userWrite userIn sb ibw m os [op, buf, .int .u32 len] ret m' os' := by
  obtain ⟨_, _, hrst, _, hrw⟩ := hpre
  obtain ⟨⟨r, rfl⟩, hbud⟩ := safeUserCallbacks_outFunc hs he
  have hfp := safeUserCallbacks_framePreserved hs he
  have hstk := safeUserCallbacks_stackPost hs he
  have htgt : ∀ b, ∀ op' noff, [op, buf, Val.int .u32 len] ≠ [op', .ptr b noff] :=
    fun _ _ _ h => by simp at h
  have hl2 : ¬ ([op, buf, Val.int .u32 len].length = 2) := by simp
  exact ⟨op, buf, len, r, rfl, rfl, hfp.1, hfp.2.1, hbud, hstk.1, hfp.2.2.2, hheap sym _ m os _ m' os' he,
    fun b hb hk => sucIn_keep_pres hs hhas hown_st he hrst hrw hb (htgt b)
      (hk.imp id (fun hw => ⟨hw, fun h => absurd h hl2⟩)),
    fun b blk hn hsm hw => sucIn_new_ro hs he hn hsm (htgt b) hw (fun h => absurd h hl2)⟩

theorem ibOut2_sound_safe
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ectx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ectx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .i32) ptys false →
      ptys.map Sem.dispatchParameter = ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map Sem.dispatchParameter →
      Sem.coerceCallArgs m [.ptr .void, .ptr (.int .u8), .int .u32] false argVals = some args →
      IbOutPre2 prog.tags sb soff ibw m os args →
      (∀ rv m' os', IbOutPost2 prog.tags m0 v owned userWrite userIn sb ibw m os args rv m' os' →
        SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R
          (.running (.expr (.ret (.rval rv (.int .i32)) fs) ectx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R s := by
  intro s fnTy ptys argVals args fs ectx env blks m os k Q R hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  obtain ⟨⟨op, buf, len, rfl⟩, _⟩ := hpre
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, buf, .int .u32 len] m os .ub := by
    rw [hze]; exact fun hub => (hs.2 sym [op, buf, .int .u32 len] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, buf, .int .u32 len] :=
    (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
  refine SafeUntil.of_call_ext hd hnfn hsig hco' hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (ibOut2_post_of hs hhas hown_st hheap hpre0 he)

theorem ibOut2_sound_term
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ectx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      os.readBudget.isSome = true →
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ectx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .i32) ptys false →
      ptys.map Sem.dispatchParameter = ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map Sem.dispatchParameter →
      Sem.coerceCallArgs m [.ptr .void, .ptr (.int .u8), .int .u32] false argVals = some args →
      IbOutPre2 prog.tags sb soff ibw m os args →
      (∀ rv m' os', IbOutPost2 prog.tags m0 v owned userWrite userIn sb ibw m os args rv m' os' →
        WPTerm prog zlibPointerConfig (zlibExt userExt) Q
          (.running (.expr (.ret (.rval rv (.int .i32)) fs) ectx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig (zlibExt userExt) Q s := by
  intro s fnTy ptys argVals args fs ectx env blks m os k Q hbud_os hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  obtain ⟨⟨op, buf, len, rfl⟩, _⟩ := hpre
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, buf, .int .u32 len] m os .ub := by
    rw [hze]; exact fun hub => (hs.2 sym [op, buf, .int .u32 len] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, buf, .int .u32 len] :=
    (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
  obtain ⟨ret0, m0', os0', hex0⟩ :=
    hs.1 sym [op, buf, .int .u32 len] m os (by simpa using hbud_os) (Or.inr rfl)
  refine WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret0, m0', os0', by rw [hze]; exact hex0⟩ hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (ibOut2_post_of hs hhas hown_st hheap hpre0 he)

def ibOutCbSpec2
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) where
  sym := sym
  paramTys := [.ptr .void, .ptr (.int .u8), .int .u32]
  retTy := .int .i32
  variadic := false
  pre := IbOutPre2 prog.tags sb soff ibw
  post := IbOutPost2 prog.tags m0 v owned userWrite userIn sb ibw
  pre_mono := ibOut2_pre_mono
  post_stack := ibOut2_post_stack
  post_drop := ibOut2_post_drop
  sound_safe := ibOut2_sound_safe hs hhas hown_st hheap sym hnfn hnl hnstd
  sound_term := ibOut2_sound_term hs hhas hown_st hheap sym hnfn hnl hnstd


/-! ### `in()` -/

/-- Missing clause of the callback assumption: `in()` writes its out-parameter cell without
changing the cell's block metadata. -/
def InCellMeta (userExt : ExtHandler) : Prop :=
  ∀ sym op nb noff m os ret m' os', userExt sym [op, .ptr nb noff] m os (.ok ret m' os') →
    ∀ blk, m.blocks nb = some blk → ∃ blk', m'.blocks nb = some blk' ∧ BlockMetaEq blk blk'

def IbInPost2 (tags : TypeEnv) (m0 : Mem) (v : ClientView) (owned userWrite userIn : BlockSet)
    (sb : BlockId) (ibw : InflateBackWitness)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ op nb avail,
    args = [op, .ptr nb 0] ∧
    ret = .int .u32 avail ∧
    os'.errnoBlk = os.errnoBlk ∧
    os'.strerrorBlk = os.strerrorBlk ∧
    m.nextBlock ≤ m'.nextBlock ∧
    NoHeapLeak m m' owned ∧
    (∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.kind = .heap → blk.kind = .heap) ∧
    (∀ b, (m.blocks b).isSome = true → b ≠ nb →
      IbCbKeepP tags m0 v owned userWrite userIn sb ibw m os b → m'.blocks b = m.blocks b) ∧
    (∀ blk, m.blocks nb = some blk → ∃ blk', m'.blocks nb = some blk' ∧ BlockMetaEq blk blk') ∧
    (∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ userWrite b → ¬ userIn b →
      blk.kind = .global ∧ blk.perm = .ro) ∧
    (avail.toNat = 0 ∨ ∃ bs pb po,
      m'.readBytes nb 0 8 = some bs ∧
      Mem.decodePtr bs = some (.ptr pb po) ∧
      Readable m' (.ptr pb po) avail.toNat ∧
      pb ≠ ibw.winBid ∧ pb ≠ sb ∧ pb ≠ ibw.stBid ∧
      (∀ blk, m'.blocks pb = some blk → blk.kind ≠ .stack) ∧ ¬ userWrite pb) ∧
    (∀ k, os.readBudget = some k → ∃ k', os'.readBudget = some k' ∧ (avail.toNat > 0 → k' < k))

theorem ibIn2_pre_mono {tags : TypeEnv} {m_clean m : Mem} {os : OSState} {args : List Val}
    (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hlt : ∀ b ∈ bs, b < m.nextBlock)
    (hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InfbackInPre tags sb soff ibw m_clean os args) :
    InfbackInPre tags sb soff ibw m os args := by
  rcases hpre with ⟨op, nb, rfl, ⟨_, _, nblk, hinj, hnb, hnp, hnin⟩, hsb, hrf_st, hst, hrf_win⟩
  cases hinj
  have hslot : StackSlotExt bs m_clean m := ⟨hle, habs, hag, hlt, hstk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hag sb (hslot.not_mem_of_isSome hsb)
  have hst_eq : m.blocks ibw.stBid = m_clean.blocks ibw.stBid := hag ibw.stBid (hslot.not_mem_of_isSome hst)
  exact ⟨op, nb, rfl, ⟨nb, 0, nblk, rfl, hslot.blocks_eq_of_some hnb, hnp, hnin⟩,
    hsb_eq ▸ hsb, by rwa [readField?_congr_block tags hsb_eq],
    hst_eq ▸ hst, by rwa [readField?_congr_block tags hst_eq]⟩

theorem ibIn2_post_stack {tags : TypeEnv} {m_clean m m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hlt : ∀ b ∈ bs, b < m.nextBlock)
    (hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InfbackInPre tags sb soff ibw m_clean os args)
    (hpost : IbInPost2 tags m0 v owned userWrite userIn sb ibw m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpre with ⟨_, nb0, hargs0, ⟨_, _, nblk0, hinj0, hnb0, _⟩, _⟩
  cases hinj0
  rcases hpost with ⟨op, nb, avail, hargs, _, _, _, hnext, _, _, hpres, hcell, _, _, _⟩
  rw [hargs] at hargs0; injection hargs0 with _ htl; injection htl with hpt; injection hpt with hnb_eq; subst nb0
  have hk : ∀ b blk, b ≠ nb → m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk :=
    fun b blk hne hb hkd => by
      exact (hpres b (by simp [hb]) hne (IbCbKeepP.stack hb hkd)).trans hb
  have hslot : StackSlotExt bs m_clean m := ⟨hle, habs, hag, hlt, hstk⟩
  refine ⟨hnext, fun b hbs blk hb hkd => hk b blk (fun h => ?_) hb hkd, fun b blk hb hkd => ?_⟩
  · subst h; exact hslot.not_mem_of_some hnb0 hbs
  · by_cases hbn : b = nb
    · subst hbn
      obtain ⟨blk', hb', hmeta⟩ := hcell blk hb
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hkd⟩
    · exact ⟨blk, hk b blk hbn hb hkd, hkd⟩

theorem ibIn2_post_drop {tags : TypeEnv} {m_clean m m_after : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InfbackInPre tags sb soff ibw m_clean os args)
    (hpost : IbInPost2 tags m0 v owned userWrite userIn sb ibw m os args rv m_after os') :
    IbInPost2 tags m0 v owned userWrite userIn sb ibw m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨_, nb0, hargs0, ⟨_, _, nblk0, hinj0, hnb0, _⟩, _⟩
  cases hinj0
  rcases hpost with ⟨op, nb, avail, hargs, rfl, herr, hstr, hnext, hnhl, hhk, hpres, hcell, hnew, hbuf, hbud⟩
  rw [hargs] at hargs0; injection hargs0 with _ htl; injection htl with hpt; injection hpt with hnb_eq; subst nb0
  have hnb_not : nb ∉ bs := fun hm => by rw [habs nb hm] at hnb0; cases hnb0
  refine ⟨op, nb, avail, hargs, rfl, herr, hstr, Nat.le_trans hle hnext, ?_, ?_, ?_, ?_, ?_, ?_, hbud⟩
  · intro b blk hsm hkd
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsm
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsm
      rcases hnhl b blk hsm hkd with h | h
      · exact Or.inl (by rw [← hag b hm]; exact h)
      · exact Or.inr h
  · intro b blk blk' hb hb' hk
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
    rw [dropBlks_blocks_not_mem m_after bs hb_not] at hb'
    exact hhk b blk blk' ((hag b hb_not).trans hb) hb' hk
  · intro b hsome hne hk
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hsome; cases hsome
    rw [dropBlks_blocks_not_mem m_after bs hb_not,
      hpres b (by rw [hag b hb_not]; exact hsome) hne
        (IbCbKeepP.congr (fun x hx => hag x (fun hm => by rw [habs x hm] at hx; cases hx)) hk), hag b hb_not]
  · intro blk hb
    rw [dropBlks_blocks_not_mem m_after bs hnb_not]
    exact hcell blk ((hag nb hnb_not).trans hb)
  · intro b blk hnone hsome hw hi
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsome
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsome
      exact hnew b blk (by rw [hag b hm]; exact hnone) hsome hw hi
  · refine hbuf.imp id ?_
    rintro ⟨rbs, pb, po, hrd, hdec, ⟨_, _, pblk, hinj_p, hpblk, hpin, hpconc⟩, hne1, hne2, hne3, hnstk, hnw⟩
    cases hinj_p
    have hpb_not : pb ∉ bs := by
      intro hm
      obtain ⟨sblk, hsblk, hsk⟩ := hstk pb hm
      by_cases hpn : pb = nb
      · subst hpn; exact hnb_not hm
      · exact hnstk sblk ((hpres pb (by simp [hsblk]) hpn (IbCbKeepP.stack hsblk hsk)).trans hsblk) hsk
    have hnb_rd : (dropBlks m_after bs).readBytes nb 0 8 = m_after.readBytes nb 0 8 := by
      unfold Mem.readBytes; rw [dropBlks_blocks_not_mem m_after bs hnb_not]
    have hpb_eq : (dropBlks m_after bs).blocks pb = m_after.blocks pb :=
      dropBlks_blocks_not_mem m_after bs hpb_not
    exact ⟨rbs, pb, po, hnb_rd ▸ hrd, hdec,
      ⟨pb, po, pblk, rfl, hpb_eq ▸ hpblk, hpin, hpconc⟩,
      hne1, hne2, hne3, fun blk hb => hnstk blk (hpb_eq ▸ hb), hnw⟩

theorem ibIn2_post_of
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hdisj : DisjointSets userIn userWrite) (hcellA : InCellMeta userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    {sym : String} {m m' : Mem} {os os' : OSState} {args : List Val} {ret : Val}
    (hpre : InfbackInPre prog.tags sb soff ibw m os args)
    (hext : match args with | [op, .ptr nb 0] => userExt sym [op, .ptr nb 0] m os (.ok ret m' os') | _ => False) :
    IbInPost2 prog.tags m0 v owned userWrite userIn sb ibw m os args ret m' os' := by
  rcases hpre with ⟨op, nb, rfl, ⟨_, _, nblk, hinj, hnb, _⟩, hsb, hrf_st, hst, hrf_win⟩
  cases hinj
  have he : userExt sym [op, .ptr nb 0] m os (.ok ret m' os') := hext
  have hraw := (hs.2 sym _ m os _ he).2 ret m' os' rfl
  obtain ⟨avail, rfl, hbuf, hbud, _⟩ := hraw.2.2.2.2.2.1 op nb 0 rfl
  have hfp := hraw.2.2.1
  have hnext := hraw.2.2.2.2.2.2.2.1
  have htgt : ∀ b, b ≠ nb → ∀ op' noff, [op, Val.ptr nb 0] ≠ [op', .ptr b noff] :=
    fun b hne _ _ h => by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at h
      exact hne h.2.1.symm
  have hsb' : m'.blocks sb = m.blocks sb := hfp.1 sb hsb (fun ha => ha.2.1 (sb, soff) .inflateBack hhas rfl)
  have hst' : m'.blocks ibw.stBid = m.blocks ibw.stBid := hfp.1 _ hst (fun ha => ha.1 (Or.inl hown_st))
  refine ⟨op, nb, avail, rfl, rfl, hraw.1, hraw.2.1, hnext, hraw.2.2.2.1, hheap sym _ m os _ m' os' he,
    fun b hb hne hk => sucIn_keep_pres hs hhas hown_st he hrf_st hrf_win hb (htgt b hne) (Or.inl hk),
    fun blk hb => hcellA sym op nb 0 m os _ m' os' he blk hb,
    fun b blk hn hsm hw hi => sucIn_new_ro hs he hn hsm
      (htgt b (fun h => by subst h; rw [hnb] at hn; cases hn)) hw (fun _ => hi),
    hbuf.imp id ?_, hbud⟩
  rintro ⟨bs, pb, po, hrd, hdec, hrd_pb, hnprot, hnv, hwin, hnstk, hin⟩
  have hrf_st' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0) := by
    rwa [readField?_congr_block prog.tags hsb']
  have hrf_win' : readField? prog.tags m' (.ptr ibw.stBid 0) "inflate_state" "window" =
      some (.ptr ibw.winBid ibw.winOff) := by
    rwa [readField?_congr_block prog.tags hst']
  have hne_win : pb ≠ ibw.winBid := by
    intro heq; subst heq
    have hw := hwin (sb, soff) hhas
    simp [hrf_st', hrf_win', PtrBlock] at hw
  have hne_sb : pb ≠ sb := fun heq => hnv (sb, soff) .inflateBack hhas heq.symm
  have hne_st : pb ≠ ibw.stBid := fun heq => hnprot (Or.inl (heq ▸ hown_st))
  exact ⟨bs, pb, po, hrd, hdec, hrd_pb, hne_win, hne_sb, hne_st, hnstk, fun hw => hdisj pb ⟨hin, hw⟩⟩

theorem ibIn2_sound_safe
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hdisj : DisjointSets userIn userWrite) (hcellA : InCellMeta userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ectx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ectx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .u32) ptys false →
      ptys.map Sem.dispatchParameter = ([.ptr .void, .ptr inNextPtrTy] : List CTy).map Sem.dispatchParameter →
      Sem.coerceCallArgs m [.ptr .void, .ptr inNextPtrTy] false argVals = some args →
      InfbackInPre prog.tags sb soff ibw m os args →
      (∀ rv m' os', IbInPost2 prog.tags m0 v owned userWrite userIn sb ibw m os args rv m' os' →
        SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R
          (.running (.expr (.ret (.rval rv (.int .u32)) fs) ectx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R s := by
  intro s fnTy ptys argVals args fs ectx env blks m os k Q R hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  rcases hpre with ⟨op, nb, rfl, _⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, .ptr nb 0] m os .ub := by
    rw [hze]; exact fun hub => (hs.2 sym [op, .ptr nb 0] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, .ptr nb 0] :=
    (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
  refine SafeUntil.of_call_ext hd hnfn hsig hco' hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (ibIn2_post_of hs hdisj hcellA hhas hown_st hheap hpre0 he)

theorem ibIn2_sound_term
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hdisj : DisjointSets userIn userWrite) (hcellA : InCellMeta userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ectx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      os.readBudget.isSome = true →
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ectx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .u32) ptys false →
      ptys.map Sem.dispatchParameter = ([.ptr .void, .ptr inNextPtrTy] : List CTy).map Sem.dispatchParameter →
      Sem.coerceCallArgs m [.ptr .void, .ptr inNextPtrTy] false argVals = some args →
      InfbackInPre prog.tags sb soff ibw m os args →
      (∀ rv m' os', IbInPost2 prog.tags m0 v owned userWrite userIn sb ibw m os args rv m' os' →
        WPTerm prog zlibPointerConfig (zlibExt userExt) Q
          (.running (.expr (.ret (.rval rv (.int .u32)) fs) ectx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig (zlibExt userExt) Q s := by
  intro s fnTy ptys argVals args fs ectx env blks m os k Q hbud hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  rcases hpre with ⟨op, nb, rfl, _⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, .ptr nb 0] m os .ub := by
    rw [hze]; exact fun hub => (hs.2 sym [op, .ptr nb 0] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, .ptr nb 0] :=
    (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
  obtain ⟨ret0, m0', os0', hex0⟩ := hs.1 sym [op, .ptr nb 0] m os (by simpa using hbud) (Or.inl rfl)
  refine WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret0, m0', os0', by rw [hze]; exact hex0⟩ hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (ibIn2_post_of hs hdisj hcellA hhas hown_st hheap hpre0 he)

def ibInCbSpec2
    (hs : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hdisj : DisjointSets userIn userWrite) (hcellA : InCellMeta userExt)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) (hheap : HeapStable userExt)
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false) :
    VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) where
  sym := sym
  paramTys := [.ptr .void, .ptr inNextPtrTy]
  retTy := .int .u32
  variadic := false
  pre := InfbackInPre prog.tags sb soff ibw
  post := IbInPost2 prog.tags m0 v owned userWrite userIn sb ibw
  pre_mono := ibIn2_pre_mono
  post_stack := ibIn2_post_stack
  post_drop := ibIn2_post_drop
  sound_safe := ibIn2_sound_safe hs hdisj hcellA hhas hown_st hheap sym hnfn hnl hnstd
  sound_term := ibIn2_sound_term hs hdisj hcellA hhas hown_st hheap sym hnfn hnl hnstd

end

end Zlib.Proof.Infback
