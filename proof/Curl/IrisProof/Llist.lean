import Logic.Auto
import Curl.Code.All.Lib__llist

/-!
# `curl/lib/llist.c` on the Iris-based logic (`Curl.IrisProof.Llist`)

Verifies all 12 functions of `Curl.Code.All.Lib__llist.tu` with a doubly-linked list segment
invariant (`llistSeg` / `llistInv`) and higher-order destructor specification `void (*dtor)(void *, void *)`:
* `Curl_llist_init`, `llist_insert_next` (static), `Curl_llist_append`, `Curl_node_take_elem`,
  `node_uremove` (static), `Curl_node_remove`, `Curl_llist_destroy`, `Curl_llist_head`,
  `Curl_llist_count`, `Curl_node_elem`, `Curl_node_next`, `Curl_node_llist`.
-/

namespace Curl.IrisProof.Llist
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Lib__llist
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Doubly-linked list representation -/

abbrev llistTy : CTy := .ptr (.structTy "Curl_llist")
abbrev nodePtrTy : CTy := .ptr (.structTy "Curl_llist_node")
abbrev llistDtorTy : CTy := .fnPtr .void [.ptr .void, .ptr .void] false

/-- Address tuple `(b, off, lo, hi)` of a `struct Curl_llist` or `struct Curl_llist_node`. -/
structure Slot where
  b : Nat
  off : Int
  lo : Nat
  hi : Nat

abbrev Slot.toPtr (s : Slot) : AbsVal := .ptr s.b s.off s.lo s.hi

def headPtr : List (Slot × AbsVal) → AbsVal
  | [] => .null | (e, _) :: _ => e.toPtr

def lastPtr : List (Slot × AbsVal) → AbsVal
  | [] => .null | [(e, _)] => e.toPtr | _ :: rest => lastPtr rest

@[c_vc] private theorem evalCast_ptr_headPtr {ty : CTy} (xs : List (Slot × AbsVal)) :
    Interface.PureEval.evalCast (.ptr ty) (headPtr xs) = some (headPtr xs) :=
  evalCast_ptr_of_isPtrOrNull (by cases xs <;> trivial)

@[c_vc] private theorem evalCast_ptr_lastPtr {ty : CTy} (xs : List (Slot × AbsVal)) :
    Interface.PureEval.evalCast (.ptr ty) (lastPtr xs) = some (lastPtr xs) :=
  evalCast_ptr_of_isPtrOrNull (by
    induction xs with | nil => trivial | cons _ tl ih => cases tl with | nil => trivial | cons _ _ => exact ih)

private theorem list_ne_nil_snoc {α : Type} (x : α) (xs : List α) : ∃ init last, x :: xs = init ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih => obtain ⟨init, last, h⟩ := ih y; exact ⟨x :: init, last, by simp [h]⟩

private theorem headPtr_append_of_ne_nil {xs ys : List (Slot × AbsVal)} (h : xs ≠ []) :
    headPtr (xs ++ ys) = headPtr xs := by cases xs with | nil => exact absurd rfl h | cons _ _ => rfl

private theorem lastPtr_append_of_ne_nil {xs ys : List (Slot × AbsVal)} (h : ys ≠ []) :
    lastPtr (xs ++ ys) = lastPtr ys := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => cases tl with
    | nil => cases ys with | nil => exact absurd rfl h | cons _ _ => rfl
    | cons _ _ => simpa [List.cons_append, lastPtr] using ih

private theorem lastPtr_append_singleton (xs : List (Slot × AbsVal)) (x : Slot × AbsVal) :
    lastPtr (xs ++ [x]) = x.1.toPtr := lastPtr_append_of_ne_nil (by simp)

/-- Optional live pointer (`NULL` or `.ptr` with `c99LivePtr`) for `CURL_UNCONST(p)`. -/
def optLivePtr (p : AbsVal) : IProp GF :=
  iprop(⌜p = .null⌝ ∨ (⌜∃ b o lo hi, p = .ptr b o lo hi⌝ ∗ lift (c99LivePtr p)))

/-- Full ownership of all 4 fields of a `struct Curl_llist_node` at slot `e`. -/
def nodeRaw (tags : TypeEnv) (e : Slot) (l? p? pr? nx? : Option AbsVal) : IProp GF :=
  iprop(⌜e.off < (e.hi : Int)⌝ ∗ lift (c99LivePtr e.toPtr) ∗
    fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_list" llistTy l? ∗
    fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_ptr" (.ptr .void) p? ∗
    fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_prev" nodePtrTy pr? ∗
    fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_next" nodePtrTy nx?)

/-- Initialized `struct Curl_llist_node` at `e` linked into `lPtr`. -/
def nodePt (tags : TypeEnv) (e : Slot) (lPtr p pr nx : AbsVal) : IProp GF :=
  iprop(⌜isPtrOrNull p⌝ ∗ nodeRaw tags e (some lPtr) (some p) (some pr) (some nx))

/-- Doubly-linked list segment `xs` with incoming `prevIn`, outgoing tail `lastOut`, and successor `nextOut`. -/
def llistSeg (tags : TypeEnv) (lPtr : AbsVal) : List (Slot × AbsVal) → AbsVal → AbsVal → AbsVal → IProp GF
  | [], prevIn, lastOut, _ => iprop(⌜lastOut = prevIn⌝)
  | (e, p) :: rest, prevIn, lastOut, nextOut =>
      let nx := match rest with | [] => nextOut | (e', _) :: _ => e'.toPtr
      iprop(nodePt tags e lPtr p prevIn nx ∗ llistSeg tags lPtr rest e.toPtr lastOut nextOut)

/-- Representation invariant of `struct Curl_llist` at `l` with destructor `dtor` and nodes `xs`. -/
def llistInv (tags : TypeEnv) (l : Slot) (dtor : AbsVal) (xs : List (Slot × AbsVal)) : IProp GF :=
  iprop(⌜isFnPtrOrNull llistDtorTy dtor ∧ xs.length < 2 ^ 64⌝ ∗ lift (c99LivePtr l.toPtr) ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_head" nodePtrTy (some (headPtr xs)) ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_tail" nodePtrTy (some (lastPtr xs)) ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_dtor" llistDtorTy (some dtor) ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_size" (.int .u64) (some (.int .u64 xs.length)) ∗
    llistSeg tags l.toPtr xs .null (lastPtr xs) .null)

def listSep (P : Slot → AbsVal → IProp GF) : List (Slot × AbsVal) → IProp GF
  | [] => iprop(⌜True⌝) | (e, p) :: rest => iprop(P e p ∗ listSep P rest)

/-- Higher-order specification of `void dtor(void *user, void *ptr)`. -/
def dtorFnSpec (tags : TypeEnv) (user : AbsVal) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(∃ (e : Slot) (p : AbsVal), ⌜args = [user, p]⌝ ∗
    nodeRaw tags e (some .null) (some .null) (some .null) (some .null) ∗ P_elem e p ∗ P_ctx)
  post _ rv := iprop(⌜rv = .void⌝ ∗ P_ctx)

/-- Destructor validity: `dtor = NULL` or a callable program function obeying `dtorFnSpec`. -/
def dtorValid (prog : Program) (ext : ExtFn) (dtor user : AbsVal)
    (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF) : IProp GF :=
  iprop(⌜dtor = .null⌝ ∨ ∃ dtorFn : Core.FnDef,
    ⌜dtor = .fnPtr dtorFn.sym llistDtorTy ∧ CallableFn prog dtorFn.sym .void [.ptr .void, .ptr .void] false dtorFn⌝ ∗
    fnHolds prog ext dtorFn (dtorFnSpec prog.tags user P_elem P_ctx))

/-- Resource returned after `node_uremove`: `⌜dtor ≠ .null⌝` if `dtor` ran, else unlinked node + payload. -/
def dtorPost (tags : TypeEnv) (dtor : AbsVal) (e : Slot) (p : AbsVal) (P_elem : Slot → AbsVal → IProp GF) : IProp GF :=
  iprop(⌜dtor ≠ .null⌝ ∨ (⌜dtor = .null⌝ ∗ nodeRaw tags e (some .null) (some .null) (some .null) (some .null) ∗ P_elem e p))

/-! ## Segment algebra lemmas -/

private theorem nodePt_intro {tags : TypeEnv} {e : Slot} {lPtr p pr nx : AbsVal}
    (hp : isPtrOrNull p) (ho : e.off < (e.hi : Int)) :
    iprop(lift (c99LivePtr e.toPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_list" llistTy (some lPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_ptr" (.ptr .void) (some p) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_prev" nodePtrTy (some pr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_next" nodePtrTy (some nx))
    ⊢ nodePt (GF := GF) tags e lPtr p pr nx := by
  iintro ⟨Hl, Hli, Hp, Hpr, Hnx⟩; dsimp only [nodePt, nodeRaw]; wp_post

private theorem nodePt_ne_addr {tags : TypeEnv} {e1 e2 : Slot} {l1 l2 p1 p2 pr1 pr2 nx1 nx2 : AbsVal} :
    iprop(nodePt (GF := GF) tags e1 l1 p1 pr1 nx1 ∗ nodePt tags e2 l2 p2 pr2 nx2)
    ⊢ iprop(⌜¬(e1.b = e2.b ∧ e1.off = e2.off)⌝ ∗ nodePt tags e1 l1 p1 pr1 nx1 ∗ nodePt tags e2 l2 p2 pr2 nx2) := by
  unfold nodePt nodeRaw
  iintro ⟨⟨%hp1, %ho1, Hl1, Hli1, Hp1, Hpr1, Hnx1⟩, ⟨%hp2, %ho2, Hl2, Hli2, Hp2, Hpr2, Hnx2⟩⟩
  icases fieldPt_ne_addr $$ [$Hli1 $Hli2] with ⟨%hne, Hli1, Hli2⟩
  isplitr; · (ipureintro; rintro ⟨hb, ho⟩; rcases hne with h | h <;> exact h (by assumption))
  isplitl [Hl1 Hli1 Hp1 Hpr1 Hnx1] <;> wp_post

private theorem llistSeg_cons_elim {tags : TypeEnv} {lPtr prevIn lastOut nextOut p : AbsVal}
    {e : Slot} {rest : List (Slot × AbsVal)} :
    llistSeg (GF := GF) tags lPtr ((e, p) :: rest) prevIn lastOut nextOut
    ⊢ iprop(nodePt tags e lPtr p prevIn (match rest with | [] => nextOut | (e', _) :: _ => e'.toPtr) ∗
        llistSeg tags lPtr rest e.toPtr lastOut nextOut) := by dsimp only [llistSeg]; iintro H; iexact H

private theorem llistSeg_nil_elim {tags : TypeEnv} {lPtr prevIn lastOut nextOut : AbsVal} :
    llistSeg (GF := GF) tags lPtr [] prevIn lastOut nextOut ⊢ iprop(⌜lastOut = prevIn⌝) := by
  dsimp only [llistSeg]; iintro H; iexact H

private theorem llistSeg_append (tags : TypeEnv) (lPtr : AbsVal) :
    ∀ (xs ys : List (Slot × AbsVal)) (prevIn lastOut nextOut : AbsVal),
      let midNext := match ys with | [] => nextOut | (e, _) :: _ => e.toPtr
      llistSeg (GF := GF) tags lPtr (xs ++ ys) prevIn lastOut nextOut ⊣⊢
        iprop(∃ mid, llistSeg tags lPtr xs prevIn mid midNext ∗ llistSeg tags lPtr ys mid lastOut nextOut)
  | [], ys, prevIn, lastOut, nextOut => by
    dsimp only [List.nil_append, llistSeg]
    exact ⟨by iintro H; iexists prevIn; wp_post, by iintro ⟨%_, %heq, H⟩; subst heq; iexact H⟩
  | (e, p) :: rest, ys, prevIn, lastOut, nextOut => by
    have hnx : (match rest ++ ys with | [] => nextOut | (e', _) :: _ => e'.toPtr) =
        (match rest with | [] => (match ys with | [] => nextOut | (e', _) :: _ => e'.toPtr) | (e', _) :: _ => e'.toPtr) := by
      cases rest <;> rfl
    have ih := llistSeg_append tags lPtr rest ys e.toPtr lastOut nextOut
    dsimp only [List.cons_append, llistSeg]; rw [hnx]
    exact ⟨by iintro ⟨Hn, Hr⟩; icases ih.mp $$ Hr with ⟨%mid, H1, H2⟩; iexists mid; isplitl [Hn H1] <;> iframe,
      by iintro ⟨%mid, ⟨Hn, H1⟩, H2⟩; isplitl [Hn]; · iexact Hn
         iapply ih.mpr; iexists mid; iframe⟩

private theorem llistSeg_snoc (tags : TypeEnv) (lPtr : AbsVal) (xs : List (Slot × AbsVal))
    (e : Slot) (p prevIn lastOut nextOut : AbsVal) :
    llistSeg (GF := GF) tags lPtr (xs ++ [(e, p)]) prevIn lastOut nextOut ⊣⊢
      iprop(⌜lastOut = e.toPtr⌝ ∗ ∃ prevE, llistSeg tags lPtr xs prevIn prevE e.toPtr ∗ nodePt tags e lPtr p prevE nextOut) := by
  have h := llistSeg_append (GF := GF) tags lPtr xs [(e, p)] prevIn lastOut nextOut; dsimp only [llistSeg] at h
  exact ⟨by iintro H; icases h.mp $$ H with ⟨%mid, H1, Hn, %hl⟩; isplitr; · (ipureintro; exact hl)
            iexists mid; iframe,
    by iintro ⟨%hl, %mid, H1, Hn⟩; iapply h.mpr; iexists mid; isplitl [H1]; · iexact H1
       isplitl [Hn]; · iexact Hn
       ipureintro; exact hl⟩

private theorem llistSeg_cons_intro {tags : TypeEnv} {lPtr prevIn lastOut nextOut p : AbsVal}
    {e : Slot} {rest : List (Slot × AbsVal)} (hp : isPtrOrNull p) (ho : e.off < (e.hi : Int)) :
    iprop(lift (c99LivePtr e.toPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_list" llistTy (some lPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_ptr" (.ptr .void) (some p) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_prev" nodePtrTy (some prevIn) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_next" nodePtrTy
        (some (match rest with | [] => nextOut | (e', _) :: _ => e'.toPtr)) ∗
      llistSeg tags lPtr rest e.toPtr lastOut nextOut)
    ⊢ llistSeg (GF := GF) tags lPtr ((e, p) :: rest) prevIn lastOut nextOut := by
  iintro ⟨H1, H2, H3, H4, H5, Hr⟩; dsimp only [llistSeg]; isplitl [H1 H2 H3 H4 H5]; · (iapply nodePt_intro hp ho; iframe)
  iexact Hr

private theorem llistSeg_snoc_intro {tags : TypeEnv} {lPtr prevIn prevE nextOut p : AbsVal}
    {xs : List (Slot × AbsVal)} {e : Slot} (hp : isPtrOrNull p) (ho : e.off < (e.hi : Int)) :
    iprop(llistSeg (GF := GF) tags lPtr xs prevIn prevE e.toPtr ∗ lift (c99LivePtr e.toPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_list" llistTy (some lPtr) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_ptr" (.ptr .void) (some p) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_prev" nodePtrTy (some prevE) ∗
      fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" "_next" nodePtrTy (some nextOut))
    ⊢ llistSeg (GF := GF) tags lPtr (xs ++ [(e, p)]) prevIn e.toPtr nextOut := by
  iintro ⟨Hxs, H1, H2, H3, H4, H5⟩; iapply (llistSeg_snoc tags lPtr xs e p prevIn e.toPtr nextOut).mpr
  isplitr; · (ipureintro; rfl)
  iexists prevE; iframe; iapply nodePt_intro hp ho; iframe

private theorem listSep_append (P : Slot → AbsVal → IProp GF) :
    ∀ xs ys, listSep P (xs ++ ys) ⊣⊢ iprop(listSep P xs ∗ listSep P ys)
  | [], ys => by dsimp only [List.nil_append, listSep]; exact ⟨by iintro H; wp_post, by iintro ⟨%_, H⟩; iexact H⟩
  | (e, p) :: rest, ys => by
    dsimp only [List.cons_append, listSep]; have ih := listSep_append P rest ys
    exact ⟨by iintro ⟨H, Hr⟩; icases ih.mp $$ Hr with ⟨H1, H2⟩; isplitl [H H1] <;> iframe,
      by iintro ⟨⟨H, H1⟩, H2⟩; isplitl [H]; · iexact H
         iapply ih.mpr; iframe⟩

/-! ## Specifications -/

def llistInitSpec (tags : TypeEnv) (l : Slot) (dtor : AbsVal) : FnSpec GF where
  pre args := iprop(∃ (h0 t0 d0 s0 : Option AbsVal),
    ⌜args = [l.toPtr, dtor] ∧ isFnPtrOrNull llistDtorTy dtor⌝ ∗ lift (c99LivePtr l.toPtr) ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_head" nodePtrTy h0 ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_tail" nodePtrTy t0 ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_dtor" llistDtorTy d0 ∗
    fieldPt tags l.b l.off l.lo l.hi "Curl_llist" "_size" (.int .u64) s0)
  post _ rv := iprop(⌜rv = .void⌝ ∗ llistInv tags l dtor [])

def llistInsertNextSpec (tags : TypeEnv) (l ne : Slot) (dtor p : AbsVal) (pre suf : List (Slot × AbsVal)) : FnSpec GF where
  pre args := iprop(∃ (l0 p0 pr0 nx0 : Option AbsVal),
    ⌜args = [l.toPtr, lastPtr pre, p, ne.toPtr] ∧ (pre ++ suf).length + 1 < 2 ^ 64 ∧ isPtrOrNull p⌝ ∗
    optLivePtr p ∗ llistInv tags l dtor (pre ++ suf) ∗ nodeRaw tags ne l0 p0 pr0 nx0)
  post _ rv := iprop(⌜rv = .void⌝ ∗ optLivePtr p ∗ llistInv tags l dtor (pre ++ (ne, p) :: suf))

def llistAppendSpec (tags : TypeEnv) (l ne : Slot) (dtor p : AbsVal) (xs : List (Slot × AbsVal)) : FnSpec GF where
  pre args := iprop(∃ (l0 p0 pr0 nx0 : Option AbsVal),
    ⌜args = [l.toPtr, p, ne.toPtr] ∧ xs.length + 1 < 2 ^ 64 ∧ isPtrOrNull p⌝ ∗
    stackFuel 1 ∗ optLivePtr p ∗ llistInv tags l dtor xs ∗ nodeRaw tags ne l0 p0 pr0 nx0)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗ optLivePtr p ∗ llistInv tags l dtor (xs ++ [(ne, p)]))

def nodeTakeElemSpec (tags : TypeEnv) (l e : Slot) (dtor p : AbsVal) (pre suf : List (Slot × AbsVal)) : FnSpec GF where
  pre args := iprop(⌜args = [e.toPtr]⌝ ∗ llistInv tags l dtor (pre ++ (e, p) :: suf))
  post _ rv := iprop(⌜rv = p⌝ ∗ llistInv tags l dtor (pre ++ suf) ∗
    nodeRaw tags e (some .null) (some .null) (some .null) (some .null))

def nodeTakeElemNullSpec : FnSpec GF where
  pre args := iprop(⌜args = [.null]⌝)
  post _ rv := iprop(⌜rv = .null⌝)

def nodeUremoveSpec (prog : Program) (ext : ExtFn) (l e : Slot) (dtor user p : AbsVal)
    (pre suf : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(⌜args = [e.toPtr, user] ∧ isPtrOrNull user⌝ ∗ stackFuel 1 ∗ P_ctx ∗
    dtorValid prog ext dtor user P_elem P_ctx ∗ llistInv prog.tags l dtor (pre ++ (e, p) :: suf) ∗ P_elem e p)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗ P_ctx ∗ dtorValid prog ext dtor user P_elem P_ctx ∗
    llistInv prog.tags l dtor (pre ++ suf) ∗ dtorPost prog.tags dtor e p P_elem)

def nodeRemoveSpec (prog : Program) (ext : ExtFn) (l e : Slot) (dtor p : AbsVal)
    (pre suf : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(⌜args = [e.toPtr]⌝ ∗ stackFuel 2 ∗ P_ctx ∗
    dtorValid prog ext dtor .null P_elem P_ctx ∗ llistInv prog.tags l dtor (pre ++ (e, p) :: suf) ∗ P_elem e p)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel 2 ∗ P_ctx ∗ dtorValid prog ext dtor .null P_elem P_ctx ∗
    llistInv prog.tags l dtor (pre ++ suf) ∗ dtorPost prog.tags dtor e p P_elem)

def llistDestroySpec (prog : Program) (ext : ExtFn) (l? : Option Slot) (dtor user : AbsVal)
    (xs : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF) : FnSpec GF where
  pre args := match l? with
    | none => iprop(⌜args = [.null, user]⌝)
    | some l => iprop(⌜args = [l.toPtr, user] ∧ isPtrOrNull user⌝ ∗ stackFuel 2 ∗ P_ctx ∗
        dtorValid prog ext dtor user P_elem P_ctx ∗ llistInv prog.tags l dtor xs ∗ listSep P_elem xs)
  post _ rv := match l? with
    | none => iprop(⌜rv = .void⌝)
    | some l => iprop(⌜rv = .void⌝ ∗ stackFuel 2 ∗ P_ctx ∗ dtorValid prog ext dtor user P_elem P_ctx ∗
        llistInv prog.tags l dtor [] ∗ listSep (fun e p => dtorPost prog.tags dtor e p P_elem) xs)

def llistGetSpec (tags : TypeEnv) (l : Slot) (dtor : AbsVal) (xs : List (Slot × AbsVal))
    (f : List (Slot × AbsVal) → AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [l.toPtr]⌝ ∗ llistInv tags l dtor xs)
  post _ rv := iprop(⌜rv = f xs⌝ ∗ llistInv tags l dtor xs)

def nodeGetSpec (tags : TypeEnv) (e : Slot) (fld : String) (fty : CTy) (v : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [e.toPtr] ∧ isPtrOrNull v⌝ ∗ lift (c99LivePtr e.toPtr) ∗
    fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" fld fty (some v))
  post _ rv := iprop(⌜rv = v⌝ ∗ lift (c99LivePtr e.toPtr) ∗ fieldPt tags e.b e.off e.lo e.hi "Curl_llist_node" fld fty (some v))

/-! ## Function proofs -/

local macro "cut_unconst " prg:ident p:ident ne:ident hpl:ident hnl:ident hnp:ident : tactic => `(tactic| (
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_cut (fun _ => iprop(optLivePtr $p ∗ lift (c99LivePtr ($ne).toPtr) ∗
      fieldPt ($prg).tags ($ne).b ($ne).off ($ne).lo ($ne).hi "Curl_llist_node" "_ptr" (.ptr .void) (some $p)))
    keep [$hpl $hnl $hnp]
  · dsimp only [optLivePtr]
    icases $hpl:ident with (%hpNull | ⟨⟨%bp, %offp, %lop, %hip, %hpPtr⟩, HpLive⟩)
    · subst hpNull; wp_run; isplitr; · (ileft; ipureintro; rfl)
      iframe
    · subst hpPtr; wp_run; isplitl [HpLive]
      · iright; isplitr; · (ipureintro; exact ⟨bp, offp, lop, hip, rfl⟩)
        iexact HpLive
      iframe
  iintro ⟨$hpl:ident, $hnl:ident, $hnp:ident⟩))

/-- `lib/llist.c:Curl_llist_init`. -/
theorem Curl_llist_init_holds (prog : Program) (ext : ExtFn) (l : Slot) (dtor : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (llistInitSpec prog.tags l dtor) := by
  wp_start; iintro ⟨%h0, %t0, %d0, %s0, %hp, Hl, Hh, Ht, Hd, Hs⟩; obtain ⟨rfl, hdtor⟩ := hp
  wp_run; dsimp only [llistInv, headPtr, lastPtr, llistSeg]; wp_post

/-- `lib/llist.c:llist_insert_next` (static). -/
theorem llist_insert_next_holds (prog : Program) (ext : ExtFn) (l ne : Slot) (dtor p : AbsVal)
    (pre suf : List (Slot × AbsVal)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (llistInsertNextSpec prog.tags l ne dtor p pre suf) := by
  cases pre with
  | nil =>
    wp_start; dsimp only [List.nil_append, llistInv, nodeRaw, headPtr, lastPtr]
    iintro ⟨%l0, %p0, %pr0, %nx0, %hp, Hplive, ⟨%hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩, ⟨%hneOff, HneL, HneLi, HneP, HnePr, HneNx⟩⟩
    obtain ⟨rfl, hlen64, hpOk⟩ := hp; obtain ⟨hdtor, hlen0⟩ := hinv
    cut_unconst prog p ne Hplive HneL HneP
    cases suf with
    | nil => dsimp only [headPtr, lastPtr, llistSeg] at *; wp_run; dsimp only [nodePt, nodeRaw]; wp_post
    | cons hd suf' =>
      rcases hd with ⟨e0, p0'⟩; dsimp only [headPtr, lastPtr, llistSeg, nodePt, nodeRaw] at *
      icases Hseg with ⟨⟨%hp0', %he0Off, He0L, He0Li, He0P, He0Pr, He0Nx⟩, Hrest⟩
      simp only [List.length_cons] at hlen64 hlen0
      wp_run; simp only [List.length_cons, Int.natCast_add, Int.ofNat_one]; wp_post
  | cons hpre tpre =>
    obtain ⟨pre', ⟨eP, pP⟩, hpreEq⟩ := list_ne_nil_snoc hpre tpre; rw [hpreEq]
    wp_start; rw [lastPtr_append_singleton]; dsimp only [llistInv, nodeRaw]
    iintro ⟨%l0, %p0, %pr0, %nx0, %hp, Hplive, ⟨%hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩, ⟨%hneOff, HneL, HneLi, HneP, HnePr, HneNx⟩⟩
    obtain ⟨rfl, hlen64, hpOk⟩ := hp; obtain ⟨hdtor, hlen0⟩ := hinv
    cut_unconst prog p ne Hplive HneL HneP
    icases (llistSeg_append prog.tags l.toPtr (pre' ++ [(eP, pP)]) suf .null (lastPtr ((pre' ++ [(eP, pP)]) ++ suf)) .null).mp $$ Hseg with ⟨%mid, Hpre, Hsuf⟩
    icases (llistSeg_snoc prog.tags l.toPtr pre' eP pP .null mid _).mp $$ Hpre with ⟨%hmid, %prevE, Hpre', HnP⟩
    subst hmid; dsimp only [nodePt, nodeRaw]; icases HnP with ⟨%hpP, %hePOff, HePL, HePLi, HePP, HePPr, HePNx⟩
    cases suf with
    | nil =>
      icases llistSeg_nil_elim $$ Hsuf with %hlastEq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen64 hlen0
      have hhd : headPtr ((pre' ++ [(eP, pP)]) ++ [(ne, p)]) = headPtr ((pre' ++ [(eP, pP)]) ++ []) := by
        simp only [List.append_nil]; exact headPtr_append_of_ne_nil (by simp)
      have htl : lastPtr ((pre' ++ [(eP, pP)]) ++ [(ne, p)]) = ne.toPtr := lastPtr_append_singleton _ _
      have hlen : (((pre' ++ [(eP, pP)]) ++ [(ne, p)]).length : Int) = ↑pre'.length + 1 + 1 := by simp; omega
      wp_run; rw [hhd, htl, hlen]; isplitr; · (ipureintro; rfl)
      isplitl [Hplive]; · iexact Hplive
      isplitr; · (ipureintro; exact ⟨hdtor, by simp; omega⟩)
      iframe; iapply (llistSeg_snoc_intro hpOk hneOff)
      isplitl [Hpre' HePL HePLi HePP HePPr HePNx]; · (iapply (llistSeg_snoc_intro hpP hePOff); iframe)
      iframe
    | cons hd suf' =>
      rcases hd with ⟨eN, pN⟩; icases llistSeg_cons_elim $$ Hsuf with ⟨HnN, Hsuf'⟩
      dsimp only [nodePt, nodeRaw]; icases HnN with ⟨%hpN, %heNOff, HeNL, HeNLi, HeNP, HeNPr, HeNNx⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen64 hlen0
      have hhd : headPtr ((pre' ++ [(eP, pP)]) ++ (ne, p) :: (eN, pN) :: suf') =
          headPtr ((pre' ++ [(eP, pP)]) ++ (eN, pN) :: suf') := by
        rw [headPtr_append_of_ne_nil (xs := pre' ++ [(eP, pP)]) (by simp), headPtr_append_of_ne_nil (xs := pre' ++ [(eP, pP)]) (by simp)]
      have htl : lastPtr ((pre' ++ [(eP, pP)]) ++ (ne, p) :: (eN, pN) :: suf') =
          lastPtr ((pre' ++ [(eP, pP)]) ++ (eN, pN) :: suf') := by
        rw [lastPtr_append_of_ne_nil (ys := (ne, p) :: (eN, pN) :: suf') (by simp), lastPtr_append_of_ne_nil (ys := (eN, pN) :: suf') (by simp)]; rfl
      have hlen : (((pre' ++ [(eP, pP)]) ++ (ne, p) :: (eN, pN) :: suf').length : Int) = ↑pre'.length + (↑suf'.length + 1 + 1) + 1 := by simp; omega
      wp_run; rw [hhd, htl, hlen]; isplitr; · (ipureintro; rfl)
      isplitl [Hplive]; · iexact Hplive
      isplitr; · (ipureintro; exact ⟨hdtor, by simp; omega⟩)
      iframe; iapply (llistSeg_append prog.tags l.toPtr (pre' ++ [(eP, pP)]) ((ne, p) :: (eN, pN) :: suf') .null _ .null).mpr
      iexists eP.toPtr; isplitl [Hpre' HePL HePLi HePP HePPr HePNx]; · (iapply (llistSeg_snoc_intro hpP hePOff); iframe)
      iapply (llistSeg_cons_intro hpOk hneOff); iframe; iapply (llistSeg_cons_intro hpN heNOff); iframe

/-- `lib/llist.c:Curl_llist_append`. -/
theorem Curl_llist_append_holds (prog : Program) (ext : ExtFn) (l ne : Slot) (dtor p : AbsVal)
    (xs : List (Slot × AbsVal)) (hIns : prog.findFn? ⟨some "llist.c", "llist_insert_next"⟩ = some tu.fns[1]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (llistAppendSpec prog.tags l ne dtor p xs) := by
  have hInsH := llist_insert_next_holds (GF := GF) prog ext l ne dtor p xs []
  wp_start; dsimp only [llistInv]
  iintro ⟨%l0, %p0, %pr0, %nx0, %hp, Hfuel, Hplive, ⟨%hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩, Hne⟩
  obtain ⟨rfl, hlen64, hpOk⟩ := hp; obtain ⟨hdtor, hlen0⟩ := hinv
  wp_straight; wp_call tu.fns[1]! hInsH
  isplitl [Hplive Hl Hh Ht Hd Hs Hseg Hne]; · (iexists l0, p0, pr0, nx0; simp only [List.append_nil]; dsimp only [llistInv]; wp_post)
  iintro %rv ⟨%hrv, Hplive, Hinv⟩; subst rv; wp_bind; iintro Hfuel; wp_run; dsimp only [llistInv]; wp_post

/-- `lib/llist.c:Curl_node_take_elem` on `NULL`. -/
theorem Curl_node_take_elem_null_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! nodeTakeElemNullSpec := by
  wp_start; iintro %h; subst h; wp_run; wp_post

/-- `lib/llist.c:Curl_node_take_elem` on a linked node. -/
theorem Curl_node_take_elem_holds (prog : Program) (ext : ExtFn) (l e : Slot) (dtor p : AbsVal)
    (pre suf : List (Slot × AbsVal)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (nodeTakeElemSpec prog.tags l e dtor p pre suf) := by
  wp_start; dsimp only [llistInv]
  iintro ⟨%hargs, %hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩; subst hargs; obtain ⟨hdtor, hlen64⟩ := hinv
  cases pre with
  | nil =>
    cases suf with
    | nil =>
      dsimp only [List.nil_append, headPtr, lastPtr, llistSeg, nodePt, nodeRaw] at *
      icases Hseg with ⟨⟨%hp, %heOff, HeL, HeLi, HeP, HePr, HeNx⟩, %_⟩; wp_run; wp_post
    | cons hd suf' =>
      rcases hd with ⟨eN, pN⟩; dsimp only [List.nil_append, headPtr, lastPtr, llistSeg, nodePt, nodeRaw] at *
      icases Hseg with ⟨⟨%hp, %heOff, HeL, HeLi, HeP, HePr, HeNx⟩, ⟨%hpN, %heNOff, HeNL, HeNLi, HeNP, HeNPr, HeNNx⟩, Hrest⟩
      simp only [List.length_cons] at hlen64
      wp_run; simp only [List.length_cons, Int.natCast_add, Int.ofNat_one]; wp_post
  | cons hpre tpre =>
    rcases hpre with ⟨eH, pH⟩
    icases (llistSeg_append prog.tags l.toPtr ((eH, pH) :: tpre) ((e, p) :: suf) .null _ .null).mp $$ Hseg with ⟨%mid, Hpre, Htail⟩
    icases llistSeg_cons_elim $$ Hpre with ⟨HnH, HpreTail⟩; icases llistSeg_cons_elim $$ Htail with ⟨HnE, Hsuf⟩
    icases nodePt_ne_addr $$ [$HnE $HnH] with ⟨%hneHead, HnE, HnH⟩
    dsimp only [List.cons_append, headPtr, nodePt, nodeRaw]
    icases HnH with ⟨%hpH, %heHOff, HeHL, HeHLi, HeHP, HeHPr, HeHNx⟩
    icases HnE with ⟨%hpE, %heOff, HeL, HeLi, HeP, HePr, HeNx⟩
    wp_straight
    icases (llistSeg_cons_intro hpH heHOff) $$ [$HeHL $HeHLi $HeHP $HeHPr $HeHNx $HpreTail] with Hpre
    obtain ⟨pre', ⟨eP, pP⟩, hpreEq⟩ := list_ne_nil_snoc (eH, pH) tpre; rw [hpreEq]
    icases (llistSeg_snoc prog.tags l.toPtr pre' eP pP .null mid e.toPtr).mp $$ Hpre with ⟨%hmid, %prevE, Hpre', HnP⟩
    subst hmid; dsimp only [nodePt, nodeRaw]; icases HnP with ⟨%hpP, %hePOff, HePL, HePLi, HePP, HePPr, HePNx⟩
    cases suf with
    | nil =>
      icases llistSeg_nil_elim $$ Hsuf with %hlastEq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen64
      have htl : lastPtr ((eH, pH) :: tpre) = eP.toPtr := by rw [hpreEq]; exact lastPtr_append_singleton pre' (eP, pP)
      have hlen : (((eH, pH) :: tpre).length : Int) = ↑tpre.length + 1 := by simp
      wp_run; rw [show tpre ++ [] = tpre from List.append_nil tpre, htl, hlen]; isplitr; · (ipureintro; rfl)
      isplitl [Hl Hh Ht Hd Hs Hpre' HePL HePLi HePP HePPr HePNx]
      · isplitr; · (ipureintro; exact ⟨hdtor, by simp; omega⟩)
        iframe; rw [hpreEq]; iapply (llistSeg_snoc_intro hpP hePOff); iframe
      · wp_post
    | cons hd suf' =>
      rcases hd with ⟨eN, pN⟩; icases llistSeg_cons_elim $$ Hsuf with ⟨HnN, Hsuf'⟩
      dsimp only [nodePt, nodeRaw]; icases HnN with ⟨%hpN, %heNOff, HeNL, HeNLi, HeNP, HeNPr, HeNNx⟩
      simp only [List.length_append, List.length_cons] at hlen64
      have htl : lastPtr ((eH, pH) :: (tpre ++ (eN, pN) :: suf')) =
          lastPtr ((eH, pH) :: (tpre ++ (e, p) :: (eN, pN) :: suf')) := by
        rw [show (eH, pH) :: (tpre ++ (eN, pN) :: suf') = ((eH, pH) :: tpre) ++ (eN, pN) :: suf' from rfl,
          show (eH, pH) :: (tpre ++ (e, p) :: (eN, pN) :: suf') = ((eH, pH) :: tpre) ++ (e, p) :: (eN, pN) :: suf' from rfl,
          lastPtr_append_of_ne_nil (by simp), lastPtr_append_of_ne_nil (by simp)]; rfl
      have hlen : (((eH, pH) :: (tpre ++ (eN, pN) :: suf')).length : Int) = ↑tpre.length + (↑suf'.length + 1 + 1) := by simp; omega
      wp_run; rw [htl, hlen]; isplitr; · (ipureintro; rfl)
      isplitl [Hl Hh Ht Hd Hs Hpre' HePL HePLi HePP HePPr HePNx HeNL HeNLi HeNP HeNPr HeNNx Hsuf']
      · isplitr; · (ipureintro; exact ⟨hdtor, by simp; omega⟩)
        iframe; rw [show (eH, pH) :: (tpre ++ (eN, pN) :: suf') = (pre' ++ [(eP, pP)]) ++ (eN, pN) :: suf' by rw [← List.cons_append, hpreEq]]
        iapply (llistSeg_append prog.tags l.toPtr (pre' ++ [(eP, pP)]) ((eN, pN) :: suf') .null _ .null).mpr
        iexists eP.toPtr; isplitl [Hpre' HePL HePLi HePP HePPr HePNx]; · (iapply (llistSeg_snoc_intro hpP hePOff); iframe)
        iapply (llistSeg_cons_intro hpN heNOff); iframe
      · wp_post

/-- `lib/llist.c:node_uremove` (static). -/
theorem node_uremove_holds (prog : Program) (ext : ExtFn) (l e : Slot) (dtor user p : AbsVal)
    (pre suf : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF)
    (hTake : prog.findFn? ⟨none, "Curl_node_take_elem"⟩ = some tu.fns[3]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (nodeUremoveSpec prog ext l e dtor user p pre suf P_elem P_ctx) := by
  have hTakeH := Curl_node_take_elem_holds (GF := GF) prog ext l e dtor p pre suf
  wp_start; dsimp only [llistInv]
  iintro ⟨%hp, Hfuel, Hctx, Hdtor, ⟨%hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩, Helem⟩; obtain ⟨rfl, huser⟩ := hp
  icases (llistSeg_append prog.tags l.toPtr pre ((e, p) :: suf) .null _ .null).mp $$ Hseg with ⟨%mid, Hpre, Htail⟩
  icases llistSeg_cons_elim $$ Htail with ⟨HnE, Hsuf⟩
  dsimp only [nodePt, nodeRaw]; icases HnE with ⟨%hpE, %heOff, HeL, HeLi, HeP, HePr, HeNx⟩
  wp_straight; wp_call tu.fns[3]! hTakeH
  isplitl [Hl Hh Ht Hd Hs Hpre HeL HeLi HeP HePr HeNx Hsuf]
  · isplitr; · (ipureintro; rfl)
    dsimp only [llistInv]; isplitr; · (ipureintro; exact hinv)
    iframe; iapply (llistSeg_append prog.tags l.toPtr pre ((e, p) :: suf) .null _ .null).mpr
    iexists mid; iframe; iapply (llistSeg_cons_intro hpE heOff); iframe
  iintro %rv ⟨%hrv, Hinv, Hraw⟩; subst rv; wp_bind; iintro Hfuel
  dsimp only [llistInv, dtorValid, dtorPost]; icases Hinv with ⟨%hinv2, Hl, Hh, Ht, Hd, Hs, Hseg⟩
  icases Hdtor with (%hnull | ⟨%dtorFn, %hfn, #HdtorFn⟩)
  · subst hnull; wp_run; isplitr; · (ipureintro; rfl)
    iframe; isplitr; · (ileft; ipureintro; rfl)
    isplitr; · (ipureintro; exact hinv2)
    iright; wp_post
  · obtain ⟨hdtorEq, hcf⟩ := hfn; subst hdtorEq
    wp_straight; wp_call_hyp dtorFn HdtorFn
    isplitl [Hraw Helem Hctx]; · (iexists e, p; wp_post)
    iintro %rv2 ⟨%hrv2, Hctx⟩; subst rv2; wp_bind; iintro Hfuel; wp_run; isplitr; · (ipureintro; rfl)
    iframe; isplitr; · (iright; iexists dtorFn; isplitr; · (ipureintro; exact ⟨rfl, hcf⟩)
                        iexact HdtorFn)
    isplitr; · (ipureintro; exact hinv2)
    ileft; ipureintro; intro h; cases h

/-- `lib/llist.c:Curl_node_remove`. -/
theorem Curl_node_remove_holds (prog : Program) (ext : ExtFn) (l e : Slot) (dtor p : AbsVal)
    (pre suf : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF)
    (hTake : prog.findFn? ⟨none, "Curl_node_take_elem"⟩ = some tu.fns[3]!)
    (hUrem : prog.findFn? ⟨some "llist.c", "node_uremove"⟩ = some tu.fns[4]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (nodeRemoveSpec prog ext l e dtor p pre suf P_elem P_ctx) := by
  have hUremH := node_uremove_holds (GF := GF) prog ext l e dtor .null p pre suf P_elem P_ctx hTake
  wp_start; iintro ⟨%hargs, Hfuel, Hctx, Hdtor, Hinv, Helem⟩; subst hargs
  wp_call tu.fns[4]! hUremH; · (ipureintro; trivial)
  iintro %rv ⟨%hrv, Hfuel, Hctx, Hdtor, Hinv, Hpost⟩; subst rv; wp_bind; iintro Hfuel1
  wp_run; isplitr; · (ipureintro; rfl)
  isplitl [Hfuel1 Hfuel]; · (iapply (Logic.stackFuel_split 1 1).mpr; iframe)
  iframe

/-- `lib/llist.c:Curl_llist_destroy`. -/
theorem Curl_llist_destroy_holds (prog : Program) (ext : ExtFn) (l? : Option Slot) (dtor user : AbsVal)
    (xs : List (Slot × AbsVal)) (P_elem : Slot → AbsVal → IProp GF) (P_ctx : IProp GF)
    (hTake : prog.findFn? ⟨none, "Curl_node_take_elem"⟩ = some tu.fns[3]!)
    (hUrem : prog.findFn? ⟨some "llist.c", "node_uremove"⟩ = some tu.fns[4]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (llistDestroySpec prog ext l? dtor user xs P_elem P_ctx) := by
  cases l? with
  | none => wp_start; iintro %hargs; subst hargs; wp_run; wp_post
  | some l =>
    wp_start; iintro ⟨%hp, Hfuel, Hctx, Hdtor, Hinv, Hsep⟩; obtain ⟨rfl, huser⟩ := hp
    wp_straight
    wp_while (fun _ => iprop(∃ (rem done : List (Slot × AbsVal)), ⌜xs = rem ++ done⌝ ∗
        stackFuel 2 ∗ P_ctx ∗ dtorValid prog ext dtor user P_elem P_ctx ∗
        llistInv prog.tags l dtor rem ∗ listSep P_elem rem ∗
        listSep (fun e p => dtorPost prog.tags dtor e p P_elem) done))
      (fun _ => iprop(stackFuel 2 ∗ P_ctx ∗ dtorValid prog ext dtor user P_elem P_ctx ∗
        llistInv prog.tags l dtor [] ∗ listSep (fun e p => dtorPost prog.tags dtor e p P_elem) xs))
    · iexists xs, []; dsimp only [listSep]; wp_post
    · iintro ⟨%rem, %done, %hsplit, Hfuel, Hctx, Hdtor, Hinv, Hrem, Hdone⟩ IH
      dsimp only [llistInv]; icases Hinv with ⟨%hinv, Hl, Hh, Ht, Hd, Hs, Hseg⟩; obtain ⟨hdtor, hlen64⟩ := hinv
      cases rem with
      | nil => subst hsplit; wp_step; wp_straight; wp_post
      | cons hd tl =>
        obtain ⟨rem', ⟨eT, pT⟩, hremEq⟩ := list_ne_nil_snoc hd tl
        rw [hremEq] at hsplit hlen64 ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hlen64
        rw [lastPtr_append_singleton]
        icases (listSep_append P_elem rem' [(eT, pT)]).mp $$ Hrem with ⟨Hrem', Hlast⟩
        dsimp only [listSep]; icases Hlast with ⟨Helem, -⟩
        have hUremH := node_uremove_holds (GF := GF) prog ext l eT dtor user pT rem' [] P_elem P_ctx hTake
        wp_step; wp_straight; wp_call tu.fns[4]! hUremH
        isplitl [Hfuel Hctx Hdtor Hl Hh Ht Hd Hs Hseg Helem]
        · isplitr; · (ipureintro; exact ⟨rfl, huser⟩)
          iframe; dsimp only [llistInv]; isplitr; · (ipureintro; exact ⟨hdtor, by simp; omega⟩)
          rw [lastPtr_append_singleton]; iframe
        iintro %rv ⟨%hrv, Hfuel, Hctx, Hdtor, Hinv, Hpost⟩; subst rv; wp_bind; iintro Hfuel1
        wp_straight; wp_next IH; iexists rem', ((eT, pT) :: done)
        isplitr; · (ipureintro; simpa [List.append_assoc] using hsplit)
        isplitl [Hfuel1 Hfuel]; · (iapply (Logic.stackFuel_split 1 1).mpr; iframe)
        simp only [List.append_nil] at *; dsimp only [llistInv, listSep]; iframe
    · iintro ⟨Hfuel, Hctx, Hdtor, Hinv, Hdone⟩; wp_run; wp_post

/-- Read-only getters: `Curl_llist_head`, `Curl_llist_count`, `Curl_node_{elem,next,llist}`. -/
theorem Curl_llist_head_holds (prog : Program) (ext : ExtFn) (l : Slot) (dtor : AbsVal) (xs : List (Slot × AbsVal)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (llistGetSpec prog.tags l dtor xs headPtr) := by
  wp_start; dsimp only [llistInv]; iintro ⟨%h, %hi, Hl, Hh, Ht, Hd, Hs, Hseg⟩; subst h; wp_run; wp_post

theorem Curl_llist_count_holds (prog : Program) (ext : ExtFn) (l : Slot) (dtor : AbsVal) (xs : List (Slot × AbsVal)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]! (llistGetSpec prog.tags l dtor xs (fun ys => .int .u64 ys.length)) := by
  wp_start; dsimp only [llistInv]; iintro ⟨%h, %hi, Hl, Hh, Ht, Hd, Hs, Hseg⟩; subst h; wp_run; wp_post

theorem Curl_node_elem_holds (prog : Program) (ext : ExtFn) (e : Slot) (v : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (nodeGetSpec prog.tags e "_ptr" (.ptr .void) v) := by
  wp_start; iintro ⟨%h, Hl, Hf⟩; obtain ⟨rfl, _⟩ := h; wp_run; wp_post

theorem Curl_node_next_holds (prog : Program) (ext : ExtFn) (e : Slot) (v : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[10]! (nodeGetSpec prog.tags e "_next" nodePtrTy v) := by
  wp_start; iintro ⟨%h, Hl, Hf⟩; obtain ⟨rfl, _⟩ := h; wp_run; wp_post

theorem Curl_node_llist_holds (prog : Program) (ext : ExtFn) (e : Slot) (v : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[11]! (nodeGetSpec prog.tags e "_list" llistTy v) := by
  wp_start; iintro ⟨%h, Hl, Hf⟩; obtain ⟨rfl, _⟩ := h; wp_run; wp_post

end
end Curl.IrisProof.Llist
