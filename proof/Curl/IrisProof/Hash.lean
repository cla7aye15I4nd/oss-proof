import Logic.Auto
import Curl.Code.All.Lib__hash
import Curl.IrisProof.Hash.Core

/-! # `curl/lib/hash.c` Public API Proofs (`Curl.IrisProof.Hash`)

Verifies all 8 public functions (`fns[15]!..fns[22]!`) of `Curl.Code.All.Lib__hash.tu`:
`Curl_hash_add2`, `Curl_hash_add`, `Curl_hash_delete`, `Curl_hash_pick`,
`Curl_hash_destroy`, `Curl_hash_clean`, `Curl_hash_count`, and
`Curl_hash_clean_with_criterium`, completing all 23 functions of `lib/hash.c`. -/

namespace Curl.IrisProof.Hash

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Curl.Code.All.Lib__hash Curl.IrisProof.Strdup Curl.IrisProof.Slist
open Logic.Interface (AbsVal)

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Shared Dispatch & Zipper Specializations -/

def hashFnFor (htype : Nat) : FnDef := if htype = 0 then tu.fns[2]! else tu.fns[4]!
def compFnFor (htype : Nat) : FnDef := if htype = 0 then tu.fns[6]! else tu.fns[5]!

private theorem localsFit_i32 {prog : Program} {fn : FnDef} (h : ∀ y ∈ fn.locals, y.isAddressTaken = false ∨ y.ty = .int .i32) :
    Logic.Soundness.localsFit prog.tags fn.locals := by
  unfold Logic.Soundness.localsFit; rw [List.all_eq_true]; intro d hd; rcases h d hd with h1 | h1 <;> simp [h1, sizeofTy, ptrDiffLimit, IntKind.bytes, IntKind.bits]
private theorem hashFnFor_callable {prog : Program} (hp : HashProg prog) {htype : Nat} (h2 : htype < 2) :
    CallableFn prog (hashFnFor htype).sym (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false (hashFnFor htype) := by
  rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl
  · exact ⟨rfl, hp.hFn ⟨2, by decide⟩, Logic.Soundness.localsFit_of_none_taken (by decide), rfl, rfl, rfl⟩
  · exact ⟨rfl, hp.hFn ⟨4, by decide⟩, localsFit_i32 (by decide), rfl, rfl, rfl⟩
private theorem compFnFor_callable {prog : Program} (hp : HashProg prog) {htype : Nat} (h2 : htype < 2) :
    CallableFn prog (compFnFor htype).sym (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false (compFnFor htype) := by
  rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl
  · exact ⟨rfl, hp.hFn ⟨6, by decide⟩, Logic.Soundness.localsFit_of_none_taken (by decide), rfl, rfl, rfl⟩
  · exact ⟨rfl, hp.hFn ⟨5, by decide⟩, localsFit_i32 (by decide), rfl, rfl, rfl⟩
private theorem hashFuncsBytes_hash_dec {htype : Nat} (h : htype < 2) :
    Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (htype * 16 + k) .undef) = some (.fnPtr (hashFnFor htype).sym hashFnTy) := by
  rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl; exact hashFuncsBytes_dec0; exact hashFuncsBytes_dec16
private theorem hashFuncsBytes_comp_dec {htype : Nat} (h : htype < 2) :
    Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (htype * 16 + 8 + k) .undef) = some (.fnPtr (compFnFor htype).sym compFnTy) := by
  rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl; exact hashFuncsBytes_dec8; exact hashFuncsBytes_dec24

private def hashDispatchSpec (prog : Program) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (loK hiK : Nat) (kbs : List UInt8) (slots seed : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr bk offk loK hiK, .int .u64 kbs.length, .int .u64 slots]⌝ ∗ stackFuel 1 ∗ hashSeedGlobal prog.tags seed ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
  post _ rv := iprop(∃ res : Nat, ⌜rv = .int .u64 res ∧ res < slots⌝ ∗ stackFuel 1 ∗ hashSeedGlobal prog.tags seed ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
private theorem hashFnFor_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (htype : Nat) (h2 : htype < 2)
    (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (loK hiK : Nat) (kbs : List UInt8) (slots seed : Nat)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) (hsl1 : 1 ≤ slots) (hsl64 : slots < 2 ^ 64) (hty1 : htype = 1 → slots < 2 ^ 31) (hkeyOk : keyOkForType htype kbs) (hbr : ByteRangeOk offk loK hiK kbs.length szk) :
    ⊢ fnHolds (GF := GF) prog ext (hashFnFor htype) (hashDispatchSpec prog M bk offk loK hiK kbs slots seed) := by
  rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl
  · refine fnHolds_frame_conseq (F := iprop(emp)) (hash_str_holds prog ext hp M bk szk offk kbs slots seed hM)
      (fun _ => by dsimp only [hashDispatchSpec, hashStrSpec, keyBytes]; iintro ⟨%ha, Hf, Hs, HM, Hbs⟩; isplitl [Hf Hs HM Hbs]; (· iexists loK, hiK; wp_pure ⟨ha, hsl1, hsl64, hbr⟩; iframe); ipureintro; trivial)
      (fun _ _ => by dsimp only [hashDispatchSpec, hashStrSpec, keyBytes]; iintro ⟨H, -⟩; iexact H)
  · refine fnHolds_frame_conseq (F := iprop(stackFuel 1 ∗ hashSeedGlobal prog.tags seed)) (hash_socket_holds (GF := GF) prog ext hp he M bk szk offk kbs slots hM)
      (fun _ => by dsimp only [hashDispatchSpec, hashSocketSpec, keyBytes]; iintro ⟨%ha, Hf, Hs, HM, Hbs⟩; isplitr [Hf Hs]; (· iexists loK, hiK; wp_pure ⟨ha, hsl1, hty1 rfl, hkeyOk, hbr⟩; iframe); iframe)
      (fun _ _ => by dsimp only [hashDispatchSpec, hashSocketSpec, keyBytes]; iintro ⟨⟨%res, %hr, HM, Hbs⟩, Hf, Hs⟩; iexists res; wp_pure hr; iframe)

private def elemCompSpec (el : ElemInfo) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (loK hiK : Nat) (kbs : List UInt8) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr el.b 32 0 (40 + el.key.length), .int .u64 el.key.length, .ptr bk offk loK hiK, .int .u64 kbs.length]⌝ ∗ lift (c99BlockOwned el.b .libcHeap (40 + el.key.length)) ∗ lift (c99ByteSlice el.b 32 (el.key.map some)) ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
  post _ rv := iprop(∃ eq : Nat, ⌜rv = .int .u64 eq ∧ eq ≤ 1⌝ ∗ lift (c99BlockOwned el.b .libcHeap (40 + el.key.length)) ∗ lift (c99ByteSlice el.b 32 (el.key.map some)) ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
private theorem compFnFor_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (htype : Nat) (h2 : htype < 2)
    (el : ElemInfo) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (loK hiK : Nat) (kbs : List UInt8)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) (hel63 : 40 + el.key.length < 2 ^ 63) (hbrK : ByteRangeOk offk loK hiK kbs.length szk) :
    ⊢ fnHolds (GF := GF) prog ext (compFnFor htype) (elemCompSpec el M bk offk loK hiK kbs) := by
  have hMr : ∀ h, c99BlockOwned el.b .libcHeap (40 + el.key.length) h → c99ReadableBlock el.b (40 + el.key.length) h := fun _ h => c99Writable_readable _ _ _ (c99BlockOwned_writable _ _ _ _ h)
  have hBase : ⊢ fnHolds (GF := GF) prog ext (compFnFor htype) (compareKeySpec (c99BlockOwned el.b .libcHeap (40 + el.key.length)) M el.b (40 + el.key.length) bk szk 32 offk el.key kbs) := by
    rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl
    · exact compare_bytes_holds prog ext hp he _ M el.b (40 + el.key.length) bk szk 32 offk el.key kbs hMr hM
    · exact compare_socket_holds prog ext hp he _ M el.b (40 + el.key.length) bk szk 32 offk el.key kbs hMr hM
  refine fnHolds_frame_conseq (F := iprop(emp)) hBase
    (fun _ => by dsimp only [elemCompSpec, compareKeySpec, keyBytes]; iintro ⟨%ha, H1, H2, H3, H4⟩; isplitl [H1 H2 H3 H4]; (· iexists 0, (40 + el.key.length), loK, hiK; wp_pure ⟨ha, ⟨by omega, by omega, by omega, by omega, hel63⟩, hbrK⟩; iframe); ipureintro; trivial)
    (fun _ _ => by dsimp only [elemCompSpec, compareKeySpec, keyBytes]; iintro ⟨⟨%eq, %heq, ⟨H1, H2⟩, H3, H4⟩, -⟩; iexists eq; wp_pure heq; iframe)

private abbrev hChainZip (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (full rem : List ElemInfo) : IProp GF :=
  Logic.chainZip elemPtr (hashElem prog ext P_ctx V df) full rem
private abbrev bucketZip (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df bTbl idx : Nat) (a : Slot) (pre : List ElemInfo) : IProp GF :=
  Logic.ptrAnchorZip prog.tags elemPtrTy elemPtr (hashElem prog ext P_ctx V df) bTbl ((idx : Int) * 8) a.b a.off a.hi pre
private theorem bucketZip_step {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (hp : HashProg prog) (bTbl idx : Nat) (a : Slot) (pre : List ElemInfo) (e : ElemInfo) (nxt : AbsVal) :
    iprop(bucketZip (GF := GF) prog ext P_ctx V df bTbl idx a pre ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (elemPtr e))) ∗ hashElem prog ext P_ctx V df e nxt)
    ⊢ iprop(lift (c99BlkSizeGe e.b 8) ∗ lift (c99PointsTo prog.tags e.b 0 elemPtrTy (some nxt)) ∗ bucketZip prog ext P_ctx V df bTbl idx ⟨e.b, 0, 0, 8⟩ (pre ++ [e])) :=
  Logic.ptrAnchorZip_step bTbl ((idx : Int) * 8) a.b a.off a.hi e.b 0 8 pre e nxt (hashElem_open_next hp e nxt)

/-- Shared loop-body resource bundles for `add2`, `delete`, `pick`, `clean`, and `clean_with_criterium`. -/
private abbrev add2LoopCtx (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (kbs : List UInt8) (p edtor : AbsVal) (bTbl idx : Nat) (bs : List (List ElemInfo)) (hidx : idx < bs.length) : IProp GF :=
  iprop(stackFuel (df + 2) ∗ P_ctx ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some hi.dtor) ∗ hashDtorValid prog ext P_ctx V df hi.dtor ∗
    lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)) ∗ optElemDtorValid prog ext P_ctx V df edtor ∗ optPayload V p ∗ lift (c99PointsTo prog.tags bTbl ((idx : Int) * 8) elemPtrTy (some (bucketHead (bs[idx]'hidx)))) ∗ slotWand prog ext P_ctx V df bTbl idx bs)
private abbrev delLoopCtx (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (kbs : List UInt8) (bTbl idx : Nat) (bs : List (List ElemInfo)) : IProp GF :=
  iprop(stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ hashDtorSz prog ext P_ctx V df h hi.dtor bs.flatten.length ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)) ∗ slotWand prog ext P_ctx V df bTbl idx bs)
private abbrev pickLoopCtx (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (kbs : List UInt8) (bTbl idx : Nat) (bs : List (List ElemInfo)) (hidx : idx < bs.length) : IProp GF :=
  iprop(stackFuel 2 ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)) ∗ lift (c99PointsTo prog.tags bTbl ((idx : Int) * 8) elemPtrTy (some (bucketHead (bs[idx]'hidx)))) ∗ slotWand prog ext P_ctx V df bTbl idx bs)
private abbrev cleanLoopCtx (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (sz : Nat) : IProp GF :=
  iprop(stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ hashDtorSz prog ext P_ctx V df h dtor sz)
private abbrev critLoopCtx (prog : Program) (ext : ExtFn) (P_ctx U : IProp GF) (V : AbsVal → IProp GF) (df cf : Nat) (user comp : AbsVal) : IProp GF :=
  iprop(stackFuel (max cf (df + 2) + 1) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ U ∗ optCritCompValid prog ext U V cf user comp)

/-! ## `[15]`–`[22]` Public Hash Table API Proofs -/

/-- `[15]` `Curl_hash_add2` & `[16]` `Curl_hash_add`. -/
def hashAdd2Spec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (p edtor : AbsVal) : FnSpec GF where
  pre args := iprop(∃ loK hiK : Nat, ⌜args = [h.toPtr, .ptr bk offk loK hiK, .int .u64 kbs.length, p, edtor] ∧ 40 + kbs.length < 2 ^ 63 ∧ hi.count + 1 < 2 ^ 64 ∧ isPtrOrNull p ∧ keyOkForType hi.htype kbs ∧ ByteRangeOk offk loK hiK kbs.length szk⌝ ∗
    stackFuel (df + 2) ∗ hashAllocGlobals prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ hashInv prog ext P_ctx V df h hi ∗ keyBytes M bk offk kbs ∗ optElemDtorValid prog ext P_ctx V df edtor ∗ optPayload V p)
  post _ rv := iprop(stackFuel (df + 2) ∗ hashAllocGlobals prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ keyBytes M bk offk kbs ∗
    ((⌜rv = .null⌝ ∗ (∃ hi', hashInv prog ext P_ctx V df h hi') ∗ optElemDtorValid prog ext P_ctx V df edtor ∗ optPayload V p) ∨ (⌜rv = p⌝ ∗ ∃ hi', hashInv prog ext P_ctx V df h hi')))
theorem Curl_hash_add2_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (p edtor : AbsVal)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[15]! (hashAdd2Spec prog ext P_ctx V df h hi seed M bk szk offk kbs p edtor) := by
  have hKv := hp.hFn ⟨8, by decide⟩; have hGf := hp.hFn ⟨7, by decide⟩; have hEk := hp.hFn ⟨3, by decide⟩; have hCp := hp.hFn ⟨11, by decide⟩; have hEc := hp.hFn ⟨10, by decide⟩; have hEl := hp.hFn ⟨14, by decide⟩
  have hExtCalloc := hp.hExtCalloc; have hTagF := hp.hTagF; have hTagE := hp.hTagE; have hFlH := hp.flHash; have hFlC := hp.flComp; have hHfLen := hashFuncsBytes_len
  wp_start; dsimp only [hashAllocGlobals, cmallocGlobal, ccallocGlobal, keyBytes]
  iintro ⟨%loK, %hiK, ⟨%ha, %hk63, %hcnt64, %hpOk, %hkeyOk, %hbrK⟩, Hfuel, ⟨Hmal, Hcal, Hfr⟩, Hseed, Hctx, Hinv, ⟨HM, HbsK⟩, Hed, Hpay⟩; subst ha
  icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
  have ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr
  have hHashF := hashFnFor_callable hp hty2; have hCompF := compFnFor_callable hp hty2; have hDecH := hashFuncsBytes_hash_dec hty2; have hDecC := hashFuncsBytes_comp_dec hty2
  wp_straight; wp_call tu.fns[8]! (hash_key_is_valid_holds (GF := GF) prog ext hi.htype kbs.length hty256 (by omega)); iintro %rvV %hrvV; subst hrvV; wp_bind_fuel Hfuel
  cases hdec : (decide (hi.htype = 0) || decide (hi.htype = 1) && decide (kbs.length = 4)) with
  | false => wp_run; iframe; ileft; wp_pure rfl; isplitr [Hed Hpay]; (· iexists hi; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe); iframe
  | true =>
    have htblCast : Logic.Interface.PureEval.evalCast elemPtrPtrTy hi.tablePtr = some hi.tablePtr := by unfold HashInfo.tablePtr; cases hi.table? <;> rfl
    wp_straight
    wp_cut (fun _ => iprop(∃ bTbl bs, ⌜bs.length = hi.slots ∧ bs.flatten.length = hi.count⌝ ∗ ccallocGlobal prog.tags ∗ lift (c99BlkSizeGe h.b h.hi) ∗ hashTableHdr prog h bTbl hi.slots ∗ lift (c99BlockOwned bTbl .libcHeap (hi.slots * 8)) ∗ bucketSlots prog ext P_ctx V df bTbl 0 bs))
      keep [Hcal Hhge Hhtbl Hhsl HtblRes]
    · cases htab : hi.table? with
      | some pTbl => rcases pTbl with ⟨bTbl, bs⟩; simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes] at *; icases HtblRes with ⟨HbOwn, HbGe, Hbsl⟩; wp_run; iexists bTbl, bs; wp_pure ⟨htblLen, rfl⟩; unfold ccallocGlobal; dsimp only [hashTableHdr]; iframe
      | none =>
        simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes]; wp_straight; wp_calloc he.hAlloc
        · wp_run; iframe; ileft; wp_pure rfl; iframe; iexists hi; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe
        · iintro %bTbl HbOwn HbBs; icases bucketSlots_of_calloc (prog := prog) (ext := ext) (P_ctx := P_ctx) (V := V) (df := df) bTbl hi.slots $$ [$HbOwn $HbBs] with ⟨HbOwn, HbGe, Hbsl⟩
          wp_run; iexists bTbl, (List.replicate hi.slots []); wp_pure ⟨List.length_replicate .., by simp⟩; unfold ccallocGlobal; dsimp only [hashTableHdr]; iframe
    iintro ⟨%bTbl, %bs, ⟨%hbsLen, %hbsCnt⟩, Hcal, Hhge, ⟨Hhtbl, Hhsl, HbGe⟩, HbOwn, Hbsl⟩
    wp_straight; wp_call tu.fns[7]! (hash_get_functions_holds (GF := GF) prog ext hp hi.htype hty256); iintro %rvF ⟨%bHf, %hrvF, Hrm⟩; simp only [hty2, ↓reduceIte] at hrvF; subst hrvF; wp_bind_fuel Hfuel
    icases (stackFuel_le_split (n := 2) (m := df + 2) (by omega)).mp $$ Hfuel with ⟨Hfuel2, HfuelD⟩
    ihave #HhashH := hashFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 M bk szk offk loK hiK kbs hi.slots seed hM hsl1 hsl64 hty1 hkeyOk hbrK
    wp_straight; wp_call_hyp (hashFnFor hi.htype) HhashH; iintro %rvIdx ⟨%idx, ⟨%hrvIdx, %hidxLt⟩, Hfuel2, Hseed, HM, HbsK⟩; subst hrvIdx; wp_bind_fuel Hfuel2
    ihave Hfuel : stackFuel (df + 2) $$ [Hfuel2 HfuelD]; (· iapply (stackFuel_le_split (n := 2) (m := df + 2) (by omega)).mpr; iframe)
    have hidxBs : idx < bs.length := by omega
    icases ptrElemArray_focus0 bTbl bs idx hidxBs $$ Hbsl with ⟨HslotPt, Hch, HbslW⟩; wp_straight
    wp_while (fun e => iprop(∃ rem : List ElemInfo, ⌜e.vals "he" = some (bucketHead rem)⌝ ∗ roMemTable prog bHf 32 8 hashFuncsBytes ∗ add2LoopCtx prog ext P_ctx V df h hi M bk offk kbs p edtor bTbl idx bs hidxBs ∗ bucketChain prog ext P_ctx V df rem (bucketHead rem) ∗ hChainZip prog ext P_ctx V df (bs[idx]'hidxBs) rem))
      (fun _ => iprop(add2LoopCtx prog ext P_ctx V df h hi M bk offk kbs p edtor bTbl idx bs hidxBs ∗ ∃ bkt' : List ElemInfo, ⌜bkt'.length = (bs[idx]'hidxBs).length ∧ bucketHead bkt' = bucketHead (bs[idx]'hidxBs)⌝ ∗ bucketChain prog ext P_ctx V df bkt' (bucketHead bkt')))
      keep [Hfuel Hrm Hctx Hhge Hhdt HdtV HM HbsK Hed Hpay HslotPt HbslW Hch]
    · iexists (bs[idx]'hidxBs); wp_pure rfl; ihave Hz0 : hChainZip prog ext P_ctx V df (bs[idx]'hidxBs) (bs[idx]'hidxBs) $$ []; (· iapply Logic.chainZip_init); dsimp only [add2LoopCtx]; iframe
    · iintro ⟨%rem, %hvhe, Hrm, ⟨Hfuel, Hctx, Hhge, Hhdt, HdtV, HM, HbsK, Hed, Hpay, HslotPt, HbslW⟩, Hrem, Hz⟩ IH
      cases rem with
      | nil => dsimp only [bucketHead, Logic.chainHead] at hvhe; icases Logic.chainZip_close (bs[idx]'hidxBs) [] [] rfl rfl $$ [$Hz $Hrem] with ⟨%bkt', %hbkt', Hbkt'⟩; wp_step; wp_run; dsimp only [add2LoopCtx]; iframe; ipureintro; exact hbkt'
      | cons el rest =>
        dsimp only [bucketHead, Logic.chainHead, elemPtr] at hvhe; dsimp only [bucketChain, Logic.linkedChain]; icases Hrem with ⟨%_, Hel, Hrest⟩
        icases hashElem_focus_key el (bucketHead rest) $$ Hel with ⟨%heOk, HeOwn, HeGe, HeNx, HePtr, HeKl, HeKbs, HwEl⟩
        have helLen64 : el.key.length < 2 ^ 64 := by omega
        ihave #HcompH := compFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 el M bk szk offk loK hiK kbs hM heOk.1 hbrK
        wp_step; wp_straight; wp_call tu.fns[3]! (hash_elem_key_holds (GF := GF) prog ext el.b el.key.length heOk.1); iintro %rvK ⟨%hrvK, HeOwn⟩; subst hrvK; wp_bind_fuel Hfuel
        wp_straight; wp_call_hyp (compFnFor hi.htype) HcompH; iintro %rvC ⟨%eq, ⟨%hrvC, %heq1⟩, HeOwn, HeKbs, HM, HbsK⟩; subst hrvC; wp_bind_fuel Hfuel
        by_cases hmatch : eq = 0
        · subst hmatch; wp_straight; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs; ihave Hz' : hChainZip prog ext P_ctx V df (bs[idx]'hidxBs) rest $$ [Hz Hel]; (· iapply Logic.chainZip_step; iframe)
          wp_next IH; iexists rest; wp_pure rfl; dsimp only [add2LoopCtx]; iframe
        · have heqNe : (eq : Int) ≠ 0 := by omega
          ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs; wp_straight; wp_call tu.fns[11]! (hash_elem_clear_ptr_holds (GF := GF) prog ext hp P_ctx V df h hi.dtor el (bucketHead rest))
          iintro %_ ⟨%_, Hfuel, Hctx, Hhge, Hhdt, HdtV, Helem'⟩; wp_bind_fuel Hfuel
          dsimp only [hashElem, hashElemCore, elemCoreFields]; icases Helem' with ⟨⟨%heOk', HeOwn, HeGe, HeNx, HePtr, HeDt, HeKl, HeKbs, HeTail⟩, -, -⟩; icases optElemDtorValid_ok $$ Hed with ⟨%hedOk, Hed⟩; wp_run; let el' : ElemInfo := { el with ptr := p, edtor := edtor }
          ihave Hbkt' : iprop(∃ bkt' : List ElemInfo, ⌜bkt'.length = (bs[idx]'hidxBs).length ∧ bucketHead bkt' = bucketHead (bs[idx]'hidxBs)⌝ ∗ bucketChain prog ext P_ctx V df bkt' (bucketHead bkt')) $$ [Hz HeOwn HeGe HeNx HePtr HeDt HeKl HeKbs HeTail Hed Hpay Hrest]
          · iapply Logic.chainZip_close (bs[idx]'hidxBs) (el :: rest) (el' :: rest) rfl rfl; isplitl [Hz]; · iexact Hz
            dsimp only [bucketChain, Logic.linkedChain, el']; wp_pure rfl; isplitr [Hrest]; (· iapply hashElem_intro (e := el') (nxt := bucketHead rest) heOk'.1 heOk'.2.1 hpOk hedOk; dsimp only [elemCoreFields]; iframe); iexact Hrest
          icases Hbkt' with ⟨%bkt', ⟨%hblen, %hbhd⟩, Hbkt'⟩; rw [← hbhd]; ihave Hbsl' := HbslW $$ %bkt' HslotPt Hbkt'
          have hcntEq : (bs.set idx bkt').flatten.length = hi.count := by have := Logic.flatten_length_set bs idx bkt' hidxBs; omega
          unfold ccallocGlobal; iframe; iright; wp_pure rfl; iexists ⟨hi.slots, hi.htype, hi.dtor, some (bTbl, bs.set idx bkt')⟩
          iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 (by omega) (by simp [hbsLen]) ⟨ho, hlo, hhi, hhi63⟩; rw [hcntEq]; dsimp only [hashFields, HashInfo.count]; iframe
    iintro ⟨⟨Hfuel, Hctx, Hhge, Hhdt, HdtV, HM, HbsK, Hed, Hpay, HslotPt, HbslW⟩, ⟨%bkt', ⟨%hblen, %hbhd⟩, Hbkt'⟩⟩
    icases optElemDtorValid_ok $$ Hed with ⟨%hedOk, Hed⟩; icases (stackFuel_le_split (n := 2) (m := df + 2) (by omega)).mp $$ Hfuel with ⟨Hfuel2, HfuelD⟩
    wp_straight; wp_call tu.fns[10]! (hash_elem_create_holds (GF := GF) prog ext hp he P_ctx V df M bk szk offk loK hiK kbs p edtor hM hk63 hpOk hbrK); iintro %rvE ⟨Hfuel2, Hmal, HM, HbsK, HresE⟩
    icases HresE with (⟨%hrvNull, Hed, Hpay⟩ | ⟨%bNew, %hrvPtr, HnewEl⟩)
    · subst hrvNull; wp_bind_fuel Hfuel2; ihave Hfuel : stackFuel (df + 2) $$ [Hfuel2 HfuelD]; (· iapply (stackFuel_le_split (n := 2) (m := df + 2) (by omega)).mpr; iframe)
      wp_run; rw [← hbhd]; ihave Hbsl' := HbslW $$ %bkt' HslotPt Hbkt'; have hcntEq : (bs.set idx bkt').flatten.length = hi.count := by have := Logic.flatten_length_set bs idx bkt' hidxBs; omega
      unfold ccallocGlobal; iframe; ileft; wp_pure rfl; isplitr [Hed Hpay]; (· iexists ⟨hi.slots, hi.htype, hi.dtor, some (bTbl, bs.set idx bkt')⟩; iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 (by omega) (by simp [hbsLen]) ⟨ho, hlo, hhi, hhi63⟩; rw [hcntEq]; dsimp only [hashFields, HashInfo.count]; iframe); iframe
    · subst hrvPtr; wp_bind_fuel Hfuel2; ihave Hfuel : stackFuel (df + 2) $$ [Hfuel2 HfuelD]; (· iapply (stackFuel_le_split (n := 2) (m := df + 2) (by omega)).mpr; iframe)
      let newEl : ElemInfo := { b := bNew, key := kbs, ptr := p, edtor := edtor }; let slotS : Slot := ⟨bTbl, (idx : Int) * 8, 0, hi.slots * 8⟩
      dsimp only [hashElem, hashElemCore, elemCoreFields]; icases HnewEl with ⟨⟨%hneOk, HnOwn, HnGe, HnNx, HnPtr, HnDt, HnKl, HnKbs, HnTail⟩, HnDtV, HnPay⟩
      icases lift_blkSizeGe_dup $$ HnGe with ⟨HnGe2, HnGe⟩; icases lift_blkSizeGe_dup $$ HbGe with ⟨HbGe2, HbGe⟩; rw [← hbhd]
      have hso : slotS.ok 8 := ⟨by dsimp [slotS]; omega, by dsimp [slotS]; omega, by dsimp [slotS]; omega, hsl63⟩
      wp_straight; wp_call tu.fns[14]! (hash_elem_link_holds (GF := GF) prog ext h slotS newEl (bucketHead bkt') .null hi.count ⟨ho, hlo, hhi, hhi63⟩ hso hcnt64 (isPtrOrNull_bucketHead bkt'))
      iintro %_ ⟨%_, Hhge, Hhsz, HbGe2, HslotPt, -, HnNx⟩; wp_bind_fuel Hfuel; wp_run
      ihave Hbsl' : bucketSlots prog ext P_ctx V df bTbl 0 (bs.set idx (newEl :: bkt')) $$ [HbslW HslotPt HnOwn HnGe HnNx HnPtr HnDt HnKl HnKbs HnTail HnDtV HnPay Hbkt']
      · ihave HslotPt' : lift (c99PointsTo prog.tags bTbl ((idx : Int) * 8) elemPtrTy (some (bucketHead (newEl :: bkt')))) $$ [HslotPt]; · (dsimp only [slotS, bucketHead, Logic.chainHead, newEl, elemPtr]; iexact HslotPt)
        iapply HbslW $$ %(newEl :: bkt') HslotPt'; dsimp only [bucketChain, Logic.linkedChain]; wp_pure rfl
        isplitr [Hbkt']; (· iapply hashElem_intro (e := newEl) (nxt := bucketHead bkt') hk63 (isPtrOrNull_bucketHead bkt') hpOk hneOk.2.2.2; dsimp only [elemCoreFields, newEl]; iframe); iexact Hbkt'
      have hcntEq : (hi.count : Int) + 1 = (bs.set idx (newEl :: bkt')).flatten.length := by have := Logic.flatten_length_set bs idx (newEl :: bkt') hidxBs; simp only [List.length_cons] at this; omega
      rw [hcntEq]; unfold ccallocGlobal; iframe; iright; wp_pure rfl; iexists ⟨hi.slots, hi.htype, hi.dtor, some (bTbl, bs.set idx (newEl :: bkt'))⟩
      iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 (by omega) (by simp [hbsLen]) ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe

def hashAddSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (p : AbsVal) : FnSpec GF where
  pre args := iprop(∃ loK hiK : Nat, ⌜args = [h.toPtr, .ptr bk offk loK hiK, .int .u64 kbs.length, p] ∧ 40 + kbs.length < 2 ^ 63 ∧ hi.count + 1 < 2 ^ 64 ∧ isPtrOrNull p ∧ keyOkForType hi.htype kbs ∧ ByteRangeOk offk loK hiK kbs.length szk⌝ ∗
    stackFuel (df + 3) ∗ hashAllocGlobals prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ hashInv prog ext P_ctx V df h hi ∗ keyBytes M bk offk kbs ∗ optPayload V p)
  post _ rv := iprop(stackFuel (df + 3) ∗ hashAllocGlobals prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ keyBytes M bk offk kbs ∗
    ((⌜rv = .null⌝ ∗ (∃ hi', hashInv prog ext P_ctx V df h hi') ∗ optPayload V p) ∨ (⌜rv = p⌝ ∗ ∃ hi', hashInv prog ext P_ctx V df h hi')))
theorem Curl_hash_add_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (p : AbsVal)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[16]! (hashAddSpec prog ext P_ctx V df h hi seed M bk szk offk kbs p) := by
  have hAdd2 := hp.hFn ⟨15, by decide⟩; wp_start; dsimp only [keyBytes]
  iintro ⟨%loK, %hiK, ⟨%ha, %hk63, %hcnt64, %hpOk, %hkeyOk, %hbrK⟩, Hfuel, Hgl, Hseed, Hctx, Hinv, ⟨HM, HbsK⟩, Hpay⟩; subst ha
  wp_straight; wp_call tu.fns[15]! (Curl_hash_add2_holds (GF := GF) prog ext hp he P_ctx V df h hi seed M bk szk offk kbs p .null hM)
  isplitl [Hfuel Hgl Hseed Hctx Hinv HM HbsK Hpay]; (· iexists loK, hiK; wp_pure ⟨rfl, hk63, hcnt64, hpOk, hkeyOk, hbrK⟩; dsimp only [keyBytes, optElemDtorValid]; iframe; ileft; ipureintro; rfl)
  iintro %rv ⟨Hfuel, Hgl, Hseed, Hctx, ⟨HM, HbsK⟩, Hres⟩
  icases Hres with (⟨%hrv, Hinv', -, Hpay⟩ | ⟨%hrv, Hinv'⟩)
  · subst hrv; wp_bind_fuel Hfuel; wp_run; iframe; ileft; wp_pure rfl; iframe
  · subst hrv; wp_bind_fuel Hfuel; wp_run; iframe; iright; ipureintro; rfl

/-- `[17]` `Curl_hash_delete` & `[18]` `Curl_hash_pick`. -/
def hashDeleteSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) : FnSpec GF where
  pre args := iprop(∃ loK hiK : Nat, ⌜args = [h.toPtr, .ptr bk offk loK hiK, .int .u64 kbs.length] ∧ keyOkForType hi.htype kbs ∧ ByteRangeOk offk loK hiK kbs.length szk⌝ ∗ stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ hashInv prog ext P_ctx V df h hi ∗ keyBytes M bk offk kbs)
  post _ rv := iprop(∃ rc : Nat, ⌜rv = .int .i32 rc ∧ rc ≤ 1⌝ ∗ stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ hashSeedGlobal prog.tags seed ∗ P_ctx ∗ (∃ hi', hashInv prog ext P_ctx V df h hi') ∗ keyBytes M bk offk kbs)
theorem Curl_hash_delete_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[17]! (hashDeleteSpec prog ext P_ctx V df h hi seed M bk szk offk kbs) := by
  have hKv := hp.hFn ⟨8, by decide⟩; have hGf := hp.hFn ⟨7, by decide⟩; have hEk := hp.hFn ⟨3, by decide⟩; have hUl := hp.hFn ⟨13, by decide⟩; have hDs := hp.hFn ⟨12, by decide⟩
  have hTagF := hp.hTagF; have hTagE := hp.hTagE; have hFlH := hp.flHash; have hFlC := hp.flComp; have hFlN := hp.flNext; have hHfLen := hashFuncsBytes_len
  wp_start; dsimp only [keyBytes]; iintro ⟨%loK, %hiK, ⟨%ha, %hkeyOk, %hbrK⟩, Hfuel, Hfr, Hseed, Hctx, Hinv, HM, HbsK⟩; subst ha
  icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
  have ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr; have ⟨_, _, _, _, hhiK63⟩ := hbrK
  have hHashF := hashFnFor_callable hp hty2; have hCompF := compFnFor_callable hp hty2; have hDecH := hashFuncsBytes_hash_dec hty2; have hDecC := hashFuncsBytes_comp_dec hty2
  wp_straight; wp_call tu.fns[8]! (hash_key_is_valid_holds (GF := GF) prog ext hi.htype kbs.length hty256 (by omega)); iintro %rvV %hrvV; subst hrvV; wp_bind_fuel Hfuel
  cases hdec : (decide (hi.htype = 0) || decide (hi.htype = 1) && decide (kbs.length = 4)) with
  | false => wp_run; iexists 1; wp_pure ⟨rfl, by omega⟩; iframe; iexists hi; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe
  | true =>
    cases htab : hi.table? with
    | none => simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes]; wp_run; iexists 1; wp_pure ⟨rfl, by omega⟩; iframe; iexists hi; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe
    | some pTbl =>
      rcases pTbl with ⟨bTbl, bs⟩; simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes]; simp only [HashInfo.count, htab] at htblLen hcntLt hsz64; icases HtblRes with ⟨HbOwn, HbGe, Hbsl⟩
      wp_straight; wp_call tu.fns[7]! (hash_get_functions_holds (GF := GF) prog ext hp hi.htype hty256); iintro %rvF ⟨%bHf, %hrvF, Hrm⟩; simp only [hty2, ↓reduceIte] at hrvF; subst hrvF; wp_bind_fuel Hfuel
      icases (stackFuel_le_split (n := 2) (m := df + 3) (by omega)).mp $$ Hfuel with ⟨Hfuel2, HfuelD⟩
      ihave #HhashH := hashFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 M bk szk offk loK hiK kbs hi.slots seed hM hsl1 hsl64 hty1 hkeyOk hbrK
      wp_straight; wp_call_hyp (hashFnFor hi.htype) HhashH; iintro %rvIdx ⟨%idx, ⟨%hrvIdx, %hidxLt⟩, Hfuel2, Hseed, HM, HbsK⟩; subst hrvIdx; wp_bind_fuel Hfuel2
      ihave Hfuel : stackFuel (df + 3) $$ [Hfuel2 HfuelD]; (· iapply (stackFuel_le_split (n := 2) (m := df + 3) (by omega)).mpr; iframe)
      have hidxBs : idx < bs.length := by omega
      icases ptrElemArray_focus0 bTbl bs idx hidxBs $$ Hbsl with ⟨HslotPt, Hch, HbslW⟩; icases lift_blkSizeGe_dup $$ HbGe with ⟨HbGe, Hage0⟩; wp_to_while
      wp_while (fun e => iprop(∃ (a : Slot) (pre rem : List ElemInfo), ⌜pre ++ rem = bs[idx]'hidxBs ∧ e.vals "he_anchor" = some a.toPtr ∧ a.ok 8⌝ ∗ roMemTable prog bHf 32 8 hashFuncsBytes ∗ delLoopCtx prog ext P_ctx V df h hi M bk offk kbs bTbl idx bs ∗
          lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (bucketHead rem))) ∗ bucketChain prog ext P_ctx V df rem (bucketHead rem) ∗ bucketZip prog ext P_ctx V df bTbl idx a pre))
        (fun _ => iprop(delLoopCtx prog ext P_ctx V df h hi M bk offk kbs bTbl idx bs ∗ lift (c99PointsTo prog.tags bTbl ((idx : Int) * 8) elemPtrTy (some (bucketHead (bs[idx]'hidxBs)))) ∗ bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs))))
        keep [Hfuel Hrm Hfr Hctx Hhge Hhdt Hhsz HdtV HM HbsK Hage0 HslotPt Hch HbslW]
      · iexists ⟨bTbl, (idx : Int) * 8, 0, hi.slots * 8⟩, [], (bs[idx]'hidxBs); ihave Hz0 : bucketZip prog ext P_ctx V df bTbl idx ⟨bTbl, (idx : Int) * 8, 0, hi.slots * 8⟩ [] $$ []; (· iapply Logic.ptrAnchorZip_init)
        wp_pure ⟨rfl, rfl, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hsl63⟩⟩; dsimp only [delLoopCtx, hashDtorSz]; iframe
      · iintro ⟨%a, %pre, %rem, ⟨%hsplit, %hva, %hao, %halo, %hahi, %hahi63⟩, Hrm, ⟨Hfuel, Hfr, Hctx, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, HM, HbsK, HbslW⟩, Hage, Hapt, Hrem, Hz⟩ IH
        cases rem with
        | nil =>
          have hbh : bucketHead [] = .null := rfl; rw [hbh]; wp_step; wp_run; rw [← hbh]
          icases Logic.ptrAnchorZip_close bTbl ((idx : Int) * 8) a.b a.off a.hi pre [] $$ [$Hz $Hage $Hapt $Hrem] with ⟨Hsp, Hch⟩; rw [List.append_nil] at hsplit; subst hsplit; rw [List.append_nil]; dsimp only [delLoopCtx, hashDtorSz]; iframe
        | cons el rest =>
          dsimp only [bucketChain, Logic.linkedChain]; icases Hrem with ⟨%_, Hel, Hrest⟩
          icases hashElem_focus_key el (bucketHead rest) $$ Hel with ⟨%heOk, HeOwn, HeGe, HeNx, HePtr, HeKl, HeKbs, HwEl⟩
          ihave Hapt : lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (.ptr el.b 0 0 (40 + el.key.length)))) $$ [Hapt]; · (dsimp only [bucketHead, Logic.chainHead, elemPtr]; iexact Hapt)
          have helLen64 : el.key.length < 2 ^ 64 := by omega
          ihave #HcompH := compFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 el M bk szk offk loK hiK kbs hM heOk.1 hbrK
          wp_step; wp_straight; wp_call tu.fns[3]! (hash_elem_key_holds (GF := GF) prog ext el.b el.key.length heOk.1); iintro %rvK ⟨%hrvK, HeOwn⟩; subst hrvK; wp_bind_fuel Hfuel
          wp_straight; wp_call_hyp (compFnFor hi.htype) HcompH; iintro %rvC ⟨%eq, ⟨%hrvC, %heq1⟩, HeOwn, HeKbs, HM, HbsK⟩; subst hrvC; wp_bind_fuel Hfuel
          by_cases hmatch : eq = 0
          · subst hmatch; wp_straight; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs
            ihave Hapt : lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (elemPtr el))) $$ [Hapt]; (· dsimp only [elemPtr]; iexact Hapt)
            icases bucketZip_step hp bTbl idx a pre el (bucketHead rest) $$ [$Hz $Hage $Hapt $Hel] with ⟨Hage', Hapt', Hz'⟩
            wp_next IH; iexists ⟨el.b, 0, 0, 8⟩, (pre ++ [el]), rest; wp_pure ⟨by simpa [List.append_assoc] using hsplit, rfl, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; decide⟩⟩; dsimp only [delLoopCtx, hashDtorSz]; iframe
          · have heqNe : (eq : Int) ≠ 0 := by omega
            have hcntPos : 1 ≤ bs.flatten.length := by
              have hset := Logic.flatten_length_set bs idx [] hidxBs
              have : 1 ≤ (bs[idx]'hidxBs).length := by rw [← hsplit]; simp; omega
              simp only [List.length_nil, Nat.add_zero] at hset; omega
            icases lift_blkSizeGe_dup $$ HeGe with ⟨HeGe2, HeGe⟩
            wp_straight; wp_call tu.fns[13]! (hash_elem_unlink_holds (GF := GF) prog ext h a el (bucketHead rest) bs.flatten.length ⟨ho, hlo, hhi, hhi63⟩ ⟨hao, halo, hahi, hahi63⟩ hcntPos hcntLt (isPtrOrNull_bucketHead rest))
            iintro %_ ⟨%_, Hhge, Hhsz, Hage, Hapt, -, HeNx⟩; wp_bind_fuel Hfuel; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs
            wp_straight; wp_call tu.fns[12]! (hash_elem_destroy_holds (GF := GF) prog ext hp he P_ctx V df h hi.dtor el (bucketHead rest)); iintro %_ ⟨%_, Hfuel, Hfr, Hctx, Hhge, Hhdt, HdtV⟩; wp_bind_fuel Hfuel; wp_run
            icases Logic.ptrAnchorZip_close bTbl ((idx : Int) * 8) a.b a.off a.hi pre rest $$ [$Hz $Hage $Hapt $Hrest] with ⟨Hsp', Hch'⟩; ihave Hbsl' := HbslW $$ %(pre ++ rest) Hsp' Hch'
            have hcntEq : (bs.flatten.length : Int) - 1 = (bs.set idx (pre ++ rest)).flatten.length := by
              have hset := Logic.flatten_length_set bs idx (pre ++ rest) hidxBs
              have : (bs[idx]'hidxBs).length = pre.length + rest.length + 1 := by rw [← hsplit]; simp; omega
              simp only [List.length_append] at hset; omega
            rw [hcntEq]; iexists 0; wp_pure ⟨rfl, by omega⟩; iframe; iexists ⟨hi.slots, hi.htype, hi.dtor, some (bTbl, bs.set idx (pre ++ rest))⟩
            iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 (by omega) (by simp [htblLen]) ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe
      · iintro ⟨⟨Hfuel, Hfr, Hctx, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, HM, HbsK, HbslW⟩, Hsp, Hch⟩
        wp_run; ihave Hbsl' := HbslW $$ %(bs[idx]'hidxBs) Hsp Hch; rw [List.set_getElem_self]; iexists 1; wp_pure ⟨rfl, by omega⟩; iframe; iexists hi; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe

def hashPickSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) : FnSpec GF where
  pre args := iprop(∃ loK hiK : Nat, ⌜args = [h.toPtr, .ptr bk offk loK hiK, .int .u64 kbs.length] ∧ keyOkForType hi.htype kbs ∧ ByteRangeOk offk loK hiK kbs.length szk⌝ ∗ stackFuel 2 ∗ hashSeedGlobal prog.tags seed ∗ hashInv prog ext P_ctx V df h hi ∗ keyBytes M bk offk kbs)
  post _ rv := iprop(⌜isPtrOrNull rv⌝ ∗ stackFuel 2 ∗ hashSeedGlobal prog.tags seed ∗ hashInv prog ext P_ctx V df h hi ∗ keyBytes M bk offk kbs)
theorem Curl_hash_pick_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h : Slot) (hi : HashInfo) (seed : Nat) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[18]! (hashPickSpec prog ext P_ctx V df h hi seed M bk szk offk kbs) := by
  have hKv := hp.hFn ⟨8, by decide⟩; have hGf := hp.hFn ⟨7, by decide⟩; have hEk := hp.hFn ⟨3, by decide⟩; have hTagF := hp.hTagF; have hFlH := hp.flHash; have hFlC := hp.flComp; have hHfLen := hashFuncsBytes_len
  wp_start; dsimp only [keyBytes]; iintro ⟨%loK, %hiK, ⟨%ha, %hkeyOk, %hbrK⟩, Hfuel, Hseed, Hinv, HM, HbsK⟩; subst ha
  icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
  have ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr; have ⟨_, _, _, _, hhiK63⟩ := hbrK
  have hHashF := hashFnFor_callable hp hty2; have hCompF := compFnFor_callable hp hty2; have hDecH := hashFuncsBytes_hash_dec hty2; have hDecC := hashFuncsBytes_comp_dec hty2
  wp_straight; wp_call tu.fns[8]! (hash_key_is_valid_holds (GF := GF) prog ext hi.htype kbs.length hty256 (by omega)); iintro %rvV %hrvV; subst hrvV; wp_bind_fuel Hfuel
  cases hdec : (decide (hi.htype = 0) || decide (hi.htype = 1) && decide (kbs.length = 4)) with
  | false => wp_run; wp_pure trivial; iframe; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe
  | true =>
    cases htab : hi.table? with
    | none => simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes]; wp_run; wp_pure trivial; iframe; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe
    | some pTbl =>
      rcases pTbl with ⟨bTbl, bs⟩; simp only [HashInfo.tablePtr, HashInfo.count, htab, hashTableRes]; simp only [HashInfo.count, htab] at htblLen hcntLt hsz64; icases HtblRes with ⟨HbOwn, HbGe, Hbsl⟩
      wp_straight; wp_call tu.fns[7]! (hash_get_functions_holds (GF := GF) prog ext hp hi.htype hty256); iintro %rvF ⟨%bHf, %hrvF, Hrm⟩; simp only [hty2, ↓reduceIte] at hrvF; subst hrvF; wp_bind_fuel Hfuel
      ihave #HhashH := hashFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 M bk szk offk loK hiK kbs hi.slots seed hM hsl1 hsl64 hty1 hkeyOk hbrK
      wp_straight; wp_call_hyp (hashFnFor hi.htype) HhashH; iintro %rvIdx ⟨%idx, ⟨%hrvIdx, %hidxLt⟩, Hfuel, Hseed, HM, HbsK⟩; subst hrvIdx; wp_bind_fuel Hfuel
      have hidxBs : idx < bs.length := by omega
      icases ptrElemArray_focus0 bTbl bs idx hidxBs $$ Hbsl with ⟨HslotPt, Hch, HbslW⟩; wp_straight
      wp_while (fun e => iprop(∃ rem : List ElemInfo, ⌜e.vals "he" = some (bucketHead rem)⌝ ∗ roMemTable prog bHf 32 8 hashFuncsBytes ∗ pickLoopCtx prog ext P_ctx V df M bk offk kbs bTbl idx bs hidxBs ∗
          bucketChain prog ext P_ctx V df rem (bucketHead rem) ∗ (bucketChain prog ext P_ctx V df rem (bucketHead rem) -∗ bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs)))))
        (fun _ => iprop(pickLoopCtx prog ext P_ctx V df M bk offk kbs bTbl idx bs hidxBs ∗ bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs))))
        keep [Hfuel Hrm HM HbsK HslotPt HbslW Hch]
      · iexists (bs[idx]'hidxBs); wp_pure rfl; ihave Hw0 : iprop(bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs)) -∗ bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs))) $$ []; (· iintro H; iexact H); dsimp only [pickLoopCtx]; iframe
      · iintro ⟨%rem, %hvhe, Hrm, ⟨Hfuel, HM, HbsK, HslotPt, HbslW⟩, Hrem, Hw⟩ IH
        cases rem with
        | nil => dsimp only [bucketHead, Logic.chainHead] at hvhe; ihave Hch' := Hw $$ Hrem; wp_step; wp_run; dsimp only [pickLoopCtx]; iframe
        | cons el rest =>
          dsimp only [bucketHead, Logic.chainHead, elemPtr] at hvhe; dsimp only [bucketChain, Logic.linkedChain]; icases Hrem with ⟨%_, Hel, Hrest⟩
          icases hashElem_focus_key el (bucketHead rest) $$ Hel with ⟨%heOk, HeOwn, HeGe, HeNx, HePtr, HeKl, HeKbs, HwEl⟩
          have helLen64 : el.key.length < 2 ^ 64 := by omega
          ihave #HcompH := compFnFor_holds (GF := GF) prog ext hp he hi.htype hty2 el M bk szk offk loK hiK kbs hM heOk.1 hbrK
          wp_step; wp_straight; wp_call tu.fns[3]! (hash_elem_key_holds (GF := GF) prog ext el.b el.key.length heOk.1); iintro %rvK ⟨%hrvK, HeOwn⟩; subst hrvK; wp_bind_fuel Hfuel
          wp_straight; wp_call_hyp (compFnFor hi.htype) HcompH; iintro %rvC ⟨%eq, ⟨%hrvC, %heq1⟩, HeOwn, HeKbs, HM, HbsK⟩; subst hrvC; wp_bind_fuel Hfuel
          by_cases hmatch : eq = 0
          · subst hmatch; wp_straight; wp_next IH; iexists rest; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs
            ihave Hw' : iprop(bucketChain prog ext P_ctx V df rest (bucketHead rest) -∗ bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs))) $$ [Hw Hel]; (· iintro Hr; iapply Hw; wp_pure rfl; iframe); wp_pure rfl; dsimp only [pickLoopCtx]; iframe
          · have heqNe : (eq : Int) ≠ 0 := by omega
            have hptrOk := heOk.2.2.1; wp_run; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs; ihave Hch' : bucketChain prog ext P_ctx V df (bs[idx]'hidxBs) (bucketHead (bs[idx]'hidxBs)) $$ [Hw Hel Hrest]; (· iapply Hw; wp_pure rfl; iframe)
            ihave Hbsl' := HbslW $$ %(bs[idx]'hidxBs) HslotPt Hch'; rw [List.set_getElem_self]; wp_pure hptrOk; iframe; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe
      · iintro ⟨⟨Hfuel, HM, HbsK, HslotPt, HbslW⟩, Hch⟩; wp_run; ihave Hbsl' := HbslW $$ %(bs[idx]'hidxBs) HslotPt Hch; rw [List.set_getElem_self]; wp_pure trivial; iframe; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; simp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, htab, hashFields]; iframe

/-- `[20]` `Curl_hash_clean`, `[19]` `Curl_hash_destroy`, `[21]` `Curl_hash_count`. -/
def hashCleanSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h? : Option (Slot × HashInfo)) : FnSpec GF where
  pre args := iprop(⌜args = [match h? with | none => .null | some (h, _) => h.toPtr]⌝ ∗ stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ match h? with | none => iprop(emp) | some (h, hi) => hashInv prog ext P_ctx V df h hi)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel (df + 3) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ match h? with | none => iprop(emp) | some (h, hi) => hashInv prog ext P_ctx V df h { hi with table? := hi.table?.map (fun (bTbl, _) => (bTbl, List.replicate hi.slots [])) })
theorem Curl_hash_clean_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h? : Option (Slot × HashInfo)) : ⊢ fnHolds (GF := GF) prog ext tu.fns[20]! (hashCleanSpec prog ext P_ctx V df h?) := by
  have hUl := hp.hFn ⟨13, by decide⟩; have hDs := hp.hFn ⟨12, by decide⟩; have hTagE := hp.hTagE; have hFlN := hp.flNext
  cases h? with
  | none => wp_start; iintro ⟨%ha, Hfuel, Hfr, Hctx, -⟩; subst ha; wp_run; wp_post
  | some hh =>
    rcases hh with ⟨h, ⟨hslots, hhtype, hdtor, htable?⟩⟩; wp_start; iintro ⟨%ha, Hfuel, Hfr, Hctx, Hinv⟩; subst ha
    icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
    obtain ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr
    cases htable? with
    | none => dsimp only [HashInfo.tablePtr, HashInfo.count] at *; wp_run; wp_pure rfl; iframe; dsimp only [Option.map]; iapply hashInv_intro_none hsl1 hsl63 hty2 hty1 ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe
    | some pTbl =>
      rcases pTbl with ⟨bTbl, bs⟩; dsimp only [HashInfo.tablePtr, HashInfo.count, hashTableRes] at *; icases HtblRes with ⟨HbOwn, HbGe, Hbsl⟩; wp_to_while
      wp_while (fun e => iprop(∃ (i : Nat) (rem : List (List ElemInfo)), ⌜i ≤ hslots ∧ rem.length = hslots - i ∧ rem.flatten.length < 2 ^ 64 ∧ e.vals "i" = some (.int .u64 i)⌝ ∗ cleanLoopCtx prog ext P_ctx V df h hdtor rem.flatten.length ∗ hashTableHdr prog h bTbl hslots ∗ bucketSlots prog ext P_ctx V df bTbl 0 (List.replicate i []) ∗ bucketSlots prog ext P_ctx V df bTbl i rem))
        (fun _ => iprop(cleanLoopCtx prog ext P_ctx V df h hdtor 0 ∗ hashTableHdr prog h bTbl hslots ∗ bucketSlots prog ext P_ctx V df bTbl 0 (List.replicate hslots [])))
        keep [Hfuel Hfr Hctx Hhge Hhtbl Hhdt Hhsl Hhsz HdtV HbGe Hbsl]
      · iexists 0, bs; wp_pure ⟨by omega, by omega, hcntLt, rfl⟩; dsimp only [List.replicate, bucketSlots, ptrElemArray, cleanLoopCtx, hashTableHdr, hashDtorSz]; iframe
      · iintro ⟨%i, %rem, ⟨%hiLe, %hremLen, %hremCnt, %hvi⟩, ⟨Hfuel, Hfr, Hctx, Hhge, Hhdt, Hhsz, HdtV⟩, ⟨Hhtbl, Hhsl, HbGe⟩, Hdone, Hrem⟩ IH
        by_cases hlt : i < hslots
        · cases rem with
          | nil => simp at hremLen; omega
          | cons bkt rem' =>
            dsimp only [bucketSlots, ptrElemArray] at *; icases Hrem with ⟨HptI, HchI, Hrem'⟩; simp only [List.flatten_cons, List.length_append] at hremCnt ⊢
            ihave HptI : lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some (bucketHead bkt))) $$ [HptI]; (· rw [show ((i : Int) * 8) = ((i * 8 : Nat) : Int) by omega]; iexact HptI); wp_step; wp_to_while
            wp_while (fun _ => iprop(∃ cur : List ElemInfo, ⌜cur.length + rem'.flatten.length < 2 ^ 64⌝ ∗ cleanLoopCtx prog ext P_ctx V df h hdtor (cur.length + rem'.flatten.length) ∗ lift (c99BlkSizeGe bTbl (hslots * 8)) ∗ lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some (bucketHead cur))) ∗ bucketChain prog ext P_ctx V df cur (bucketHead cur)))
              (fun _ => iprop(cleanLoopCtx prog ext P_ctx V df h hdtor rem'.flatten.length ∗ lift (c99BlkSizeGe bTbl (hslots * 8)) ∗ lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some .null))))
              keep [Hfuel Hfr Hctx Hhge Hhdt Hhsz HdtV HbGe HptI HchI]
            · iexists bkt; wp_pure hremCnt; dsimp only [cleanLoopCtx, hashDtorSz]; iframe
            · iintro ⟨%cur, %hcurLt, ⟨Hfuel, Hfr, Hctx, Hhge, Hhdt, Hhsz, HdtV⟩, HbGe, HptI, Hcur⟩ IH2
              cases cur with
              | nil => dsimp only [bucketHead, Logic.chainHead, List.length_nil] at *; rw [Nat.zero_add]; wp_step; wp_run; dsimp only [cleanLoopCtx, hashDtorSz]; iframe
              | cons el rest =>
                dsimp only [bucketChain, Logic.linkedChain]; icases Hcur with ⟨%_, Hel, Hrest⟩; icases hashElem_focus_key el (bucketHead rest) $$ Hel with ⟨%heOk, HeOwn, HeGe, HeNx, HePtr, HeKl, HeKbs, HwEl⟩
                ihave HptI : lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some (.ptr el.b 0 0 (40 + el.key.length)))) $$ [HptI]; (· dsimp only [bucketHead, Logic.chainHead, elemPtr]; iexact HptI)
                let aS : Slot := ⟨bTbl, (i : Int) * 8, 0, hslots * 8⟩; icases lift_blkSizeGe_dup $$ HeGe with ⟨HeGe2, HeGe⟩; have haOk : aS.ok 8 := ⟨by dsimp [aS]; omega, by dsimp [aS]; omega, by dsimp [aS]; omega, hsl63⟩
                wp_step; wp_straight; wp_call tu.fns[13]! (hash_elem_unlink_holds (GF := GF) prog ext h aS el (bucketHead rest) ((el :: rest).length + rem'.flatten.length) ⟨ho, hlo, hhi, hhi63⟩ haOk (by simp; omega) hcurLt (isPtrOrNull_bucketHead rest))
                iintro %_ ⟨%_, Hhge, Hhsz, HbGe, HptI, -, HeNx⟩; wp_bind_fuel Hfuel; ihave Hel := HwEl $$ HeOwn HeNx HePtr HeKl HeKbs
                wp_straight; wp_call tu.fns[12]! (hash_elem_destroy_holds (GF := GF) prog ext hp he P_ctx V df h hdtor el (bucketHead rest)); iintro %_ ⟨%_, Hfuel, Hfr, Hctx, Hhge, Hhdt, HdtV⟩; wp_bind_fuel Hfuel; wp_straight; wp_next IH2; iexists rest
                rw [show (((el :: rest).length + rem'.flatten.length : Nat) : Int) - 1 = ((rest.length + rem'.flatten.length : Nat) : Int) by simp; omega]
                wp_pure (by simp only [List.length_cons] at hcurLt; omega); dsimp only [aS, cleanLoopCtx, hashDtorSz]; iframe
            · iintro ⟨⟨Hfuel, Hfr, Hctx, Hhge, Hhdt, Hhsz, HdtV⟩, HbGe, HptI⟩
              ihave Hdone' : bucketSlots prog ext P_ctx V df bTbl 0 (List.replicate (i + 1) []) $$ [Hdone HptI]
              · rw [show List.replicate (i + 1) ([] : List ElemInfo) = List.replicate i [] ++ [[]] by rw [← replicate_add]; rfl]
                iapply ptrElemArray_snoc bTbl i (List.replicate i []) [] (List.length_replicate ..); dsimp only [bucketHead, Logic.chainHead, bucketChain, Logic.linkedChain]; iframe; ipureintro; rfl
              wp_straight; wp_next IH; iexists (i + 1), rem'; wp_pure ⟨by omega, by simp at hremLen; omega, by omega, rfl⟩; dsimp only [cleanLoopCtx, hashTableHdr, hashDtorSz]; iframe
        · have hiEq : i = hslots := by omega
          subst hiEq; cases rem with
          | cons _ _ => simp at hremLen
          | nil => rw [show ([] : List (List ElemInfo)).flatten.length = 0 from rfl]; wp_step; wp_run; dsimp only [cleanLoopCtx, hashTableHdr, hashDtorSz]; iframe
      · iintro ⟨⟨Hfuel, Hfr, Hctx, Hhge, Hhdt, Hhsz, HdtV⟩, ⟨Hhtbl, Hhsl, HbGe⟩, Hbsl⟩; wp_run; wp_pure rfl; iframe; dsimp only [Option.map]
        iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 (by simp) (List.length_replicate ..) ⟨ho, hlo, hhi, hhi63⟩; rw [show (List.replicate hslots ([] : List ElemInfo)).flatten.length = 0 by simp]; dsimp only [hashFields]; iframe

def hashDestroySpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr]⌝ ∗ stackFuel (df + 4) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ hashInv prog ext P_ctx V df h hi)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel (df + 4) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ hashHeader prog.tags h .null hi.dtor 0 0 hi.htype ∗ hashDtorValid prog ext P_ctx V df hi.dtor)
theorem Curl_hash_destroy_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF)
    (df : Nat) (h : Slot) (hi : HashInfo) : ⊢ fnHolds (GF := GF) prog ext tu.fns[19]! (hashDestroySpec prog ext P_ctx V df h hi) := by
  have hClean := hp.hFn ⟨20, by decide⟩; have hExtFree := hp.hExtFree; rcases hi with ⟨hslots, hhtype, hdtor, htable?⟩
  wp_start; iintro ⟨%ha, Hfuel, Hfr, Hctx, Hinv⟩; subst ha
  icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
  obtain ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr
  cases htable? with
  | none => dsimp only [HashInfo.tablePtr, HashInfo.count] at *; wp_run; wp_pure rfl; iframe; unfold hashHeader; wp_pure ⟨⟨ho, hlo, hhi, hhi63⟩, by decide, by decide, hty256⟩; dsimp only [hashFields]; iframe
  | some pTbl =>
    rcases pTbl with ⟨bTbl, bs⟩; dsimp only [HashInfo.tablePtr, HashInfo.count] at *
    wp_straight; wp_call tu.fns[20]! (Curl_hash_clean_holds (GF := GF) prog ext hp he P_ctx V df (some (h, ⟨hslots, hhtype, hdtor, some (bTbl, bs)⟩)))
    isplitl [Hfuel Hfr Hctx Hhge Hhtbl Hhdt Hhsl Hhsz Hhty HdtV HtblRes]; (· wp_pure rfl; iframe; iapply hashInv_intro ⟨hslots, hhtype, hdtor, some (bTbl, bs)⟩ ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ ⟨ho, hlo, hhi, hhi63⟩; dsimp only [HashInfo.tablePtr, HashInfo.count, hashFields]; iframe)
    iintro %_ ⟨%_, Hfuel, Hfr, Hctx, Hinv'⟩; wp_bind_fuel Hfuel; icases hashInv_elim $$ Hinv' with ⟨%_, ⟨%_, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes'⟩
    dsimp only [HashInfo.tablePtr, HashInfo.count, hashTableRes, Option.map] at *; rw [show (List.replicate hslots ([] : List ElemInfo)).flatten.length = 0 by simp]
    icases HtblRes' with ⟨HbOwn, -, Hbsl⟩; ihave Hbs := bucketSlots_empty_to_byteSlice bTbl 0 hslots hsl1 $$ Hbsl
    simp only [Nat.zero_mul, Int.ofNat_zero]; unfold cfreeGlobal at *; wp_straight; wp_free he.hAlloc; wp_run; wp_pure rfl; iframe; unfold hashHeader; wp_pure ⟨⟨ho, hlo, hhi, hhi63⟩, by decide, by decide, hty256⟩; dsimp only [hashFields]; iframe

def hashCountSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr]⌝ ∗ hashInv prog ext P_ctx V df h hi)
  post _ rv := iprop(⌜rv = .int .u64 hi.count⌝ ∗ hashInv prog ext P_ctx V df h hi)
theorem Curl_hash_count_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[21]! (hashCountSpec prog ext P_ctx V df h hi) := by
  wp_start; iintro ⟨%ha, Hinv⟩; subst ha; icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
  obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr; wp_run; wp_pure rfl; iapply hashInv_intro hi hwf ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe

/-- `[22]` `Curl_hash_clean_with_criterium`: removes every element matching `comp(user, ptr)` (or all if `comp == NULL`). -/
def hashCleanCritSpec (prog : Program) (ext : ExtFn) (P_ctx U : IProp GF) (V : AbsVal → IProp GF) (df cf : Nat) (h? : Option (Slot × HashInfo)) (user comp : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [match h? with | none => .null | some (h, _) => h.toPtr, user, comp] ∧ isPtrOrNull user⌝ ∗ critLoopCtx prog ext P_ctx U V df cf user comp ∗ match h? with | none => iprop(emp) | some (h, hi) => hashInv prog ext P_ctx V df h hi)
  post _ rv := iprop(⌜rv = .void⌝ ∗ critLoopCtx prog ext P_ctx U V df cf user comp ∗ match h? with | none => iprop(emp) | some (h, _) => ∃ hi', hashInv prog ext P_ctx V df h hi')
theorem Curl_hash_clean_with_criterium_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx U : IProp GF) (V : AbsVal → IProp GF)
    (df cf : Nat) (h? : Option (Slot × HashInfo)) (user comp : AbsVal) : ⊢ fnHolds (GF := GF) prog ext tu.fns[22]! (hashCleanCritSpec prog ext P_ctx U V df cf h? user comp) := by
  have hUl := hp.hFn ⟨13, by decide⟩; have hDs := hp.hFn ⟨12, by decide⟩; have hTagE := hp.hTagE; have hFlN := hp.flNext
  cases h? with
  | none => wp_start; dsimp only [critLoopCtx]; iintro ⟨⟨%ha, %_⟩, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, -⟩; subst ha; wp_run; wp_post
  | some hh =>
    rcases hh with ⟨h, ⟨hslots, hhtype, hdtor, htable?⟩⟩; wp_start; dsimp only [critLoopCtx]; iintro ⟨⟨%ha, %huOk⟩, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, Hinv⟩; subst ha
    icases hashInv_elim $$ Hinv with ⟨%hwf, ⟨%hhdr, Hhge, Hhtbl, Hhdt, Hhsl, Hhsz, Hhty⟩, HdtV, HtblRes⟩
    obtain ⟨hsl1, hsl63, hty2, hty1, hcntLt, htblLen⟩ := hwf; obtain ⟨⟨ho, hlo, hhi, hhi63⟩, hsl64, hsz64, hty256⟩ := hhdr
    cases htable? with
    | none => dsimp only [HashInfo.tablePtr, HashInfo.count] at *; wp_run; wp_pure rfl; iframe; iexists ⟨hslots, hhtype, hdtor, none⟩; iapply hashInv_intro_none hsl1 hsl63 hty2 hty1 ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe
    | some pTbl =>
      rcases pTbl with ⟨bTbl, bs⟩; dsimp only [HashInfo.tablePtr, HashInfo.count, hashTableRes] at *; icases HtblRes with ⟨HbOwn, HbGe, Hbsl⟩
      have hcfLe : cf + 1 ≤ max cf (df + 2) + 1 := by omega
      have hdfLe : df + 3 ≤ max cf (df + 2) + 1 := by omega
      wp_to_while
      wp_while (fun e => iprop(∃ (i : Nat) (done rem : List (List ElemInfo)), ⌜i ≤ hslots ∧ done.length = i ∧ rem.length = hslots - i ∧ done.flatten.length + rem.flatten.length < 2 ^ 64 ∧ e.vals "i" = some (.int .u64 i)⌝ ∗
          critLoopCtx prog ext P_ctx U V df cf user comp ∗ hashTableHdr prog h bTbl hslots ∗ hashDtorSz prog ext P_ctx V df h hdtor (done.flatten.length + rem.flatten.length) ∗ bucketSlots prog ext P_ctx V df bTbl 0 done ∗ bucketSlots prog ext P_ctx V df bTbl i rem))
        (fun _ => iprop(∃ bs' : List (List ElemInfo), ⌜bs'.length = hslots ∧ bs'.flatten.length < 2 ^ 64⌝ ∗ critLoopCtx prog ext P_ctx U V df cf user comp ∗ hashTableHdr prog h bTbl hslots ∗ hashDtorSz prog ext P_ctx V df h hdtor bs'.flatten.length ∗ bucketSlots prog ext P_ctx V df bTbl 0 bs'))
        keep [Hfuel Hfr Hctx HU Hcomp Hhge Hhtbl Hhdt Hhsl Hhsz HdtV HbGe Hbsl]
      · iexists 0, [], bs; rw [show ([] : List (List ElemInfo)).flatten.length + bs.flatten.length = bs.flatten.length from Nat.zero_add _]; dsimp only [bucketSlots, ptrElemArray, critLoopCtx, hashTableHdr, hashDtorSz]; wp_pure ⟨by omega, rfl, by omega, hcntLt, rfl⟩; iframe
      · iintro ⟨%i, %done, %rem, ⟨%hiLe, %hdoneLen, %hremLen, %hcntB, %hvi⟩, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, ⟨Hhtbl, Hhsl, HbGe⟩, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, Hdone, Hrem⟩ IH
        by_cases hlt : i < hslots
        · cases rem with
          | nil => simp at hremLen; omega
          | cons bkt rem' =>
            dsimp only [bucketSlots, ptrElemArray] at *; icases Hrem with ⟨HptI, HchI, Hrem'⟩; simp only [List.flatten_cons, List.length_append] at hcntB ⊢
            ihave HptI : lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some (bucketHead bkt))) $$ [HptI]; (· rw [show ((i : Int) * 8) = ((i * 8 : Nat) : Int) by omega]; iexact HptI)
            icases lift_blkSizeGe_dup $$ HbGe with ⟨HbGe, Hage0⟩; wp_step; wp_to_while
            wp_while (fun e => iprop(∃ (a : Slot) (pre cur : List ElemInfo), ⌜done.flatten.length + pre.length + cur.length + rem'.flatten.length < 2 ^ 64 ∧ e.vals "he_anchor" = some a.toPtr ∧ a.ok 8⌝ ∗
                critLoopCtx prog ext P_ctx U V df cf user comp ∗ hashDtorSz prog ext P_ctx V df h hdtor (done.flatten.length + pre.length + cur.length + rem'.flatten.length) ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (bucketHead cur))) ∗ bucketChain prog ext P_ctx V df cur (bucketHead cur) ∗ bucketZip prog ext P_ctx V df bTbl i a pre))
              (fun _ => iprop(∃ pre : List ElemInfo, ⌜done.flatten.length + pre.length + rem'.flatten.length < 2 ^ 64⌝ ∗ critLoopCtx prog ext P_ctx U V df cf user comp ∗ hashDtorSz prog ext P_ctx V df h hdtor (done.flatten.length + pre.length + rem'.flatten.length) ∗ lift (c99PointsTo prog.tags bTbl ((i : Int) * 8) elemPtrTy (some (bucketHead pre))) ∗ bucketChain prog ext P_ctx V df pre (bucketHead pre)))
              keep [Hfuel Hfr Hctx HU Hcomp Hhge Hhdt Hhsz HdtV Hage0 HptI HchI]
            · iexists ⟨bTbl, (i : Int) * 8, 0, hslots * 8⟩, [], bkt; dsimp only [List.length_nil, Nat.add_zero]; rw [show done.flatten.length + bkt.length + rem'.flatten.length = done.flatten.length + (bkt.length + rem'.flatten.length) by omega]
              ihave Hz0 : bucketZip prog ext P_ctx V df bTbl i ⟨bTbl, (i : Int) * 8, 0, hslots * 8⟩ [] $$ []; (· iapply Logic.ptrAnchorZip_init)
              wp_pure ⟨by omega, rfl, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hsl63⟩⟩; dsimp only [critLoopCtx, hashDtorSz]; iframe
            · iintro ⟨%a, %pre, %cur, ⟨%hcurLt, %hva, %hao, %halo, %hahi, %hahi63⟩, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, Hage, Hapt, Hcur, Hz⟩ IH2
              cases cur with
              | nil =>
                dsimp only [List.length_nil, Nat.add_zero] at *; have hbh : bucketHead [] = .null := rfl; rw [hbh]; wp_step; wp_run; rw [← hbh]
                icases Logic.ptrAnchorZip_close bTbl ((i : Int) * 8) a.b a.off a.hi pre [] $$ [$Hz $Hage $Hapt $Hcur] with ⟨Hsp, Hch⟩; rw [List.append_nil]; iexists pre; wp_pure hcurLt; dsimp only [critLoopCtx, hashDtorSz]; iframe
              | cons el rest =>
                dsimp only [bucketChain, Logic.linkedChain]; icases Hcur with ⟨%_, Hel, Hrest⟩; icases hashElem_focus_ptr el (bucketHead rest) $$ Hel with ⟨%heOk, HeGe, HeNx, HePtr, HePay, HwEl⟩
                ihave Hapt : lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (.ptr el.b 0 0 (40 + el.key.length)))) $$ [Hapt]; (· dsimp only [bucketHead, Logic.chainHead, elemPtr]; iexact Hapt); wp_step; wp_straight
                wp_cut (fun e => iprop(∃ del : Nat, ⌜del ≤ 1 ∧ e.vals "__t8" = some (.int .i32 del) ∧ e.vals "he_anchor" = some a.toPtr⌝ ∗ stackFuel (max cf (df + 2) + 1) ∗ U ∗ optCritCompValid prog ext U V cf user comp ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (elemPtr el))) ∗ lift (c99BlkSizeGe el.b (40 + el.key.length)) ∗ fieldPt prog.tags el.b 0 0 (40 + el.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some el.ptr) ∗ optPayload V el.ptr))
                  keep [Hfuel HU Hcomp Hage Hapt HeGe HePtr HePay]
                · dsimp only [optCritCompValid]; icases Hcomp with (%hnull | ⟨%cFn, ⟨%hceq, %hcfC⟩, #HcFn⟩)
                  · subst hnull; wp_run; iexists 1; wp_pure ⟨by omega, rfl, hva⟩; dsimp only [elemPtr]; iframe; ileft; ipureintro; rfl
                  · subst hceq; have hptrOk := heOk.2.2.1; icases (stackFuel_le_split hcfLe).mp $$ Hfuel with ⟨HfuelC, HfuelRem⟩
                    wp_straight; wp_call_hyp cFn HcFn; isplitl [HfuelC HU HePay]; (· iexists el.ptr; wp_pure ⟨rfl, hptrOk⟩; dsimp only [optPayload]; iframe)
                    iintro %rvC ⟨%p', %r, ⟨%hpEq, %hrvC, %hrRng⟩, HfuelC, HU, HePay⟩; have hpp : p' = el.ptr := by injection hpEq with _ h2; injection h2 with h3; exact h3.symm
                    subst hpp hrvC; wp_bind_fuel HfuelC; ihave Hfuel : stackFuel (max cf (df + 2) + 1) $$ [HfuelC HfuelRem]; (· iapply (stackFuel_le_split hcfLe).mpr; iframe); have ⟨hrLo, hrHi⟩ := i32_inRange_bounds hrRng
                    by_cases hr0 : r = 0
                    · subst hr0; wp_run; iexists 0; wp_pure ⟨by omega, rfl, hva⟩; dsimp only [elemPtr, optPayload]; iframe; iright; iexists cFn; wp_pure ⟨rfl, hcfC⟩; imodintro; iexact HcFn
                    · wp_run; iexists 1; wp_pure ⟨by omega, rfl, hva⟩; dsimp only [elemPtr, optPayload]; iframe; iright; iexists cFn; wp_pure ⟨rfl, hcfC⟩; imodintro; iexact HcFn
                iintro ⟨%del, ⟨%hdel1, %hv8, %hva⟩, Hfuel, HU, Hcomp, Hage, Hapt, HeGe, HePtr, HePay⟩
                by_cases hdel0 : del = 0
                · subst hdel0; dsimp only [elemPtr]; wp_straight; ihave Hel := HwEl $$ HeNx HePtr HePay; rw [show AbsVal.ptr el.b 0 0 (40 + el.key.length) = elemPtr el from rfl]; icases bucketZip_step hp bTbl i a pre el (bucketHead rest) $$ [$Hz $Hage $Hapt $Hel] with ⟨Hage', Hapt', Hz'⟩
                  wp_next IH2; iexists ⟨el.b, 0, 0, 8⟩, (pre ++ [el]), rest
                  have hszEq : done.flatten.length + pre.length + (el :: rest).length + rem'.flatten.length = done.flatten.length + (pre ++ [el]).length + rest.length + rem'.flatten.length := by simp; omega
                  rw [hszEq] at hcurLt; rw [hszEq]; wp_pure ⟨hcurLt, rfl, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; decide⟩⟩; dsimp only [critLoopCtx, hashDtorSz]; iframe
                · have hdelNe : (del : Int) ≠ 0 := by omega
                  let tot := done.flatten.length + pre.length + (el :: rest).length + rem'.flatten.length
                  ihave Hapt : lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (.ptr el.b 0 0 (40 + el.key.length)))) $$ [Hapt]; (· dsimp only [elemPtr]; iexact Hapt)
                  icases lift_blkSizeGe_dup $$ HeGe with ⟨HeGe2, HeGe⟩; icases (stackFuel_le_split hdfLe).mp $$ Hfuel with ⟨HfuelD, HfuelRem⟩
                  wp_straight; wp_call tu.fns[13]! (hash_elem_unlink_holds (GF := GF) prog ext h a el (bucketHead rest) tot ⟨ho, hlo, hhi, hhi63⟩ ⟨hao, halo, hahi, hahi63⟩ (by simp [tot]; omega) hcurLt (isPtrOrNull_bucketHead rest))
                  iintro %_ ⟨%_, Hhge, Hhsz, Hage, Hapt, -, HeNx⟩; wp_bind_fuel HfuelD; ihave Hel := HwEl $$ HeNx HePtr HePay
                  wp_straight; wp_call tu.fns[12]! (hash_elem_destroy_holds (GF := GF) prog ext hp he P_ctx V df h hdtor el (bucketHead rest)); iintro %_ ⟨%_, HfuelD, Hfr, Hctx, Hhge, Hhdt, HdtV⟩; wp_bind_fuel HfuelD
                  ihave Hfuel : stackFuel (max cf (df + 2) + 1) $$ [HfuelD HfuelRem]; (· iapply (stackFuel_le_split hdfLe).mpr; iframe); wp_straight; wp_next IH2; iexists a, pre, rest
                  rw [show (tot : Int) - 1 = ((done.flatten.length + pre.length + rest.length + rem'.flatten.length : Nat) : Int) by simp [tot]; omega]
                  wp_pure ⟨by simp only [List.length_cons] at hcurLt; omega, hva, ⟨hao, halo, hahi, hahi63⟩⟩; dsimp only [critLoopCtx, hashDtorSz]; iframe
            · iintro ⟨%pre, %hcnt2, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, Hsp, Hch⟩
              ihave Hdone' : bucketSlots prog ext P_ctx V df bTbl 0 (done ++ [pre]) $$ [Hdone Hsp Hch]; (· iapply ptrElemArray_snoc bTbl i done pre hdoneLen; iframe)
              have htotEq : done.flatten.length + pre.length + rem'.flatten.length = (done ++ [pre]).flatten.length + rem'.flatten.length := by simp
              rw [htotEq] at hcnt2; rw [htotEq]; wp_straight; wp_next IH; iexists (i + 1), (done ++ [pre]), rem'; wp_pure ⟨by omega, by simp [hdoneLen], by simp at hremLen; omega, hcnt2, rfl⟩; dsimp only [critLoopCtx, hashTableHdr, hashDtorSz]; iframe
        · have hiEq : i = hslots := by omega
          subst hiEq; cases rem with
          | cons _ _ => simp at hremLen
          | nil => rw [show ([] : List (List ElemInfo)).flatten.length = 0 from rfl, Nat.add_zero] at hcntB ⊢; wp_step; wp_run; iexists done; wp_pure ⟨hdoneLen, hcntB⟩; dsimp only [critLoopCtx, hashTableHdr, hashDtorSz]; iframe
      · iintro ⟨%bs', ⟨%hbsLen, %hbsCnt⟩, ⟨Hfuel, Hfr, Hctx, HU, Hcomp⟩, ⟨Hhtbl, Hhsl, HbGe⟩, ⟨Hhge, Hhdt, Hhsz, HdtV⟩, Hbsl⟩
        wp_run; wp_pure rfl; iframe; iexists ⟨hslots, hhtype, hdtor, some (bTbl, bs')⟩; iapply hashInv_intro_some hsl1 hsl63 hty2 hty1 hbsCnt hbsLen ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe

end
end Curl.IrisProof.Hash
