import Zlib.Proof.Gzwrite.Api.Base
import Zlib.Proof.Gzlib.OpenTail

/-! # Public `gzwrite.c` functions: body interface and `ContractSafe` bridge (`Zlib.Proof.GzwriteApiStep`)

Every public write function other than `gzclose_w` / `gzprintf` either leaves memory alone (`file == NULL`, wrong
mode, error state, argument rejected) or performs one coherent write step on its handle (`FrozenGzWriteStepPost`
from the handle's own witness: W1 of `GzwriteWrBase`).  `GzwaPre` / `GzwaPost` are the body pre/post of that shape
(`idx` = position of the `gzFile` argument, `extra` = function-specific argument facts, stated for the handle's
owned blocks `own`); `gzwa_safe_of_body` turns a body spec into `ContractSafe`, given

* `GzwaInvStep`: a coherent write step of a handle of `ZlibInv` re-establishes `ZlibInv` (same view; the handle's
  new blocks become owned).  This is a statement about `ZlibInv` alone (no code); it is NOT among the existing
  `ZlibInv.update_gz` / `add_gz` lemmas, which require `os'.strerrorBlk = os.strerrorBlk` and a shrinking owned list,
  while a write step may allocate (`gz_init` inside) and replace the `strerror` buffer (`gz_comp`'s
  `gz_error(Z_ERRNO, zstrerror())`).  Named hypothesis.

`gzwa_<fn>_safe` for `gzflush`, `gzputc`, `gzsetparams`, `gzwrite`, `gzfwrite`, `gzputs`: the exact field types of
`FrozenGzwriteSpecs`, from `GzwaInvStep` and the body spec of the function (named hypothesis `hbody`). -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- The write-handle rest point: the body of the frozen `GzWriteRest` (`ZlibInv`'s per-handle clause): for a write
handle with buffers, `next_in − in + avail_in ≤ size`, or `avail_in = 0` with `next_in` null or within `size`. -/
def GzwaRest (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  ∀ size, readNatField? tags m (.ptr gz 0) "gz_state" "size" = some size → 0 < size →
    readIntField? tags m (.ptr gz 0) "gz_state" "mode" = some 31153 →
    ∀ inBid, readField? tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    ∀ nextIn availIn, readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nextIn →
      readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some availIn →
      (availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ size, nextIn = .ptr inBid (Int64.ofNat o))) ∨
      (∃ o : Nat, nextIn = .ptr inBid (Int64.ofNat o) ∧ o + availIn ≤ size)

theorem GzwaRest.congr_block {tags : TypeEnv} {m m' : Mem} {gz : BlockId} (hb : m'.blocks gz = m.blocks gz)
    (hr : GzwaRest tags m gz) : GzwaRest tags m' gz := by
  intro size hs hp hmo inBid hin nI aI hni hav
  rw [readNatField?_congr_block tags hb] at hs
  rw [readIntField?_congr_block tags hb] at hmo
  rw [readField?_congr_block tags hb] at hin hni
  rw [readNatField?_congr_block tags hb] at hav
  exact hr size hs hp hmo inBid hin nI aI hni hav

theorem GzwaRest.of_fields {tags : TypeEnv} {m m' : Mem} {gz : BlockId}
    (hG : ∀ fld, fld = "size" ∨ fld = "mode" ∨ fld = "in" →
      readField? tags m' (.ptr gz 0) "gz_state" fld = readField? tags m (.ptr gz 0) "gz_state" fld)
    (hS : ∀ fld, fld = "next_in" ∨ fld = "avail_in" →
      readField? tags m' (.ptr gz 136) "z_stream_s" fld = readField? tags m (.ptr gz 136) "z_stream_s" fld)
    (hr : GzwaRest tags m gz) : GzwaRest tags m' gz := by
  intro size hs hp hmo inBid hin nI aI hni hav
  unfold readNatField? at hs hav; unfold readIntField? at hmo
  rw [hG "size" (Or.inl rfl)] at hs
  rw [hG "mode" (Or.inr (Or.inl rfl))] at hmo
  rw [hG "in" (Or.inr (Or.inr rfl))] at hin
  rw [hS "next_in" (Or.inl rfl)] at hni
  rw [hS "avail_in" (Or.inr rfl)] at hav
  exact hr size hs hp hmo inBid hin nI aI hni hav

/-- Body pre of a public write function: library globals, the `gzFile` at position `idx` is `NULL` or a live handle
with the step-pre facts of `GzWriteStepPre` other than `mode` (tested by the code), and `extra` for the handle's
owned blocks. -/
def GzwaPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (idx : Nat)
    (extra : Val → BlockSet → Mem → OSState → List Val → Prop)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ ∃ file, args[idx]? = some file ∧
    ((file = .null ∧ extra file (fun _ => False) m os args) ∨
     ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
       HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) ∧
       GzStrmMsgSafe prog.tags m os gw.gzBid ∧ extra file (fun b => b ∈ gw.ownedList) m os args ∧
       GzwaRest prog.tags m gw.gzBid)

/-- Body post of a public write function: `retOk ret`, and either no effect or one coherent write step of the
handle at position `idx`. -/
def GzwaPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (idx : Nat) (retOk : Val → Prop)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  retOk ret ∧
  ((OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk) ∨
   ∃ gb, args[idx]? = some (.ptr gb 0) ∧
     ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw →
       ∃ gw', FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧ GzwaRest prog.tags m' gb)

/-- Named hypothesis: `ZlibInv` across one coherent write step of one of its handles. -/
def GzwaInvStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  (∀ v owned m os gb, ZlibInv prog gEnv m0 os0 v owned m os → gb ∈ v.gzFiles → GzwaRest prog.tags m gb) ∧
  ∀ (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (m' : Mem) (os' : OSState) (gw gw' : GzWitness),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' → GzwaRest prog.tags m' gw'.gzBid →
    ∃ owned' : BlockSet, OwnershipStep m m' owned owned' ∧ (∀ b ∈ gw'.ownedList, owned' b) ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os'

/-- The bridge: body spec + `GzwaInvStep` ⟹ `ContractSafe`. -/
theorem gzwa_safe_of_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    {userExt : ExtHandler} {idx : Nat} {extra : Val → BlockSet → Mem → OSState → List Val → Prop}
    {retOk : Val → Prop} {fn : FnDef} {c : FnContract ClientView}
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (fspec : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (GzwaPre prog gEnv m0 os0 idx extra) (GzwaPost prog gEnv m0 os0 idx retOk))
    (hname : fn.name = c.fnName) (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hpre : ∀ v owned m os args, c.pre prog.tags owned v m args →
      (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      ∃ file, args[idx]? = some file ∧ GzReady v file ∧
        ∀ own : BlockSet, (∀ b, own b → owned b) → extra file own m os args)
    (hret : ∀ v owned m m' args ret, c.pre prog.tags owned v m args → retOk ret →
      ∃ cv, (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v)
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine gz_to_contractSafe fspec hname hnonvar hproto hptys hsimple ?_ ?_ hnotMulti
  · intro v owned m os args hInv hcp _ hdo
    obtain ⟨file, hfile, hrdy, hex⟩ := hpre v owned m os args hcp hdo
    refine ⟨hInv.toLibGlobalsOk, file, hfile, ?_⟩
    rcases hrdy with rfl | ⟨⟨gb, rfl⟩, ⟨gb', hpb, hhas⟩⟩
    · exact Or.inl ⟨rfl, hex _ (fun _ hb => hb.elim)⟩
    · injection hpb with hgb; subst hgb
      obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hinv, hown, hfr⟩ := hInv.lookup_gz hhas
      subst hbid
      refine Or.inr ⟨gw, rfl, hinv, hfr, fun b hb => ?_, hInv.gzMsgSafe _ hhas, hex _ hown,
        hstep.1 v owned m os gw.gzBid hInv hhas⟩
      obtain ⟨hno, h0, hne, hblk⟩ := hInv.strerrorValid hb
      exact ⟨fun hm => hno (hown b hm), h0, hne, hblk⟩
  · intro v owned m os args ret m' os' hInv hcp _ hdo _ hpo
    obtain ⟨hrok, hdisj⟩ := hpo
    obtain ⟨cv, hcv, hcp'⟩ := hret v owned m m' args ret hcp hrok
    rcases hdisj with ⟨heff, hstr⟩ | ⟨gb, hhd, hall⟩
    · exact ⟨cv, hcv, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff,
        fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim),
        fun _ hf => False.elim hf, ownershipStep_same, hcp', hInv.os_ro heff hstr⟩
    · obtain ⟨file, hfile, hrdy, _⟩ := hpre v owned m os args hcp hdo
      rw [hfile] at hhd; cases hhd
      rcases hrdy with hc | ⟨_, ⟨gb', hpb, hhas⟩⟩
      · cases hc
      injection hpb with hgb; subst hgb
      obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hinv, hown, _⟩ := hInv.lookup_gz hhas
      obtain ⟨gw', F, hR⟩ := hall gw hbid hinv
      obtain ⟨owned', hownf, hown', hInv'⟩ := hstep.2 v owned m os m' os' gw gw' hInv (by rw [hbid]; exact hhas) hinv F
        (by rw [F.1.2.2.2.1, hbid]; exact hR)
      obtain ⟨_, mr, mb, heff, hbnd⟩ := F
      refine ⟨cv, hcv, mr, mb, _, _, owned', v, heff, fun b _ hb => ?_, fun b ha => hown' b ha.1, hownf, hcp', hInv'⟩
      rcases hb with h1 | h1 | h1
      · rcases hbnd b (Or.inl h1) with h2 | h2
        · exact Or.inl (hown b h2)
        · exact Or.inr (Or.inl (hown' b h2))
      · rcases hbnd b (Or.inr h1) with h2 | h2
        · exact Or.inl (hown b h2)
        · exact Or.inr (Or.inl (hown' b h2))
      · exact Or.inl (hown b h1.1)

/-! ## Per-function `extra` / `retOk` -/

/-- `int` return. -/
def GzwaRetI32 (ret : Val) : Prop := ∃ r : BitVec 32, ret = .int .i32 r

/-- `z_size_t` return. -/
def GzwaRetU64 (ret : Val) : Prop := ∃ r : BitVec 64, ret = .int .u64 r

/-- `(gzFile, int)` arguments (`gzflush`, `gzputc`). -/
def GzwaExtraI32 (file : Val) (_own : BlockSet) (_m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ x : BitVec 32, args = [file, .int .i32 x]

/-- `(gzFile, int, int)` arguments (`gzsetparams`). -/
def GzwaExtraI32I32 (file : Val) (_own : BlockSet) (_m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ x y : BitVec 32, args = [file, .int .i32 x, .int .i32 y]

/-- `gzwrite(file, buf, len)`: `buf` disjoint from the handle and errno/strerror; readable unless rejected. -/
def GzwaExtraWrite (file : Val) (own : BlockSet) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (buf : Val) (len : BitVec 32), args = [file, buf, .int .u32 len] ∧
    DisjointFrom buf (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (file = .null ∨ len.toNat = 0 ∨ len.toNat ≥ 1 <<< 31 ∨ Readable m buf len.toNat)

/-- `gzfwrite(buf, size, nitems, file)` (`file` at position 3). -/
def GzwaExtraFwrite (file : Val) (own : BlockSet) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (buf : Val) (size nitems : BitVec 64), args = [buf, .int .u64 size, .int .u64 nitems, file] ∧
    DisjointFrom buf (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (file = .null ∨ size.toNat * nitems.toNat = 0 ∨ size.toNat * nitems.toNat ≥ 1 <<< 64 ∨
      Readable m buf (size.toNat * nitems.toNat))

/-- `gzputs(file, s)`. -/
def GzwaExtraPuts (file : Val) (own : BlockSet) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ s, args = [file, s] ∧ DisjointFrom s (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (file = .null ∨ CString m s)

private theorem gzwa_castVal_i32 (m : Mem) (r : BitVec 32) :
    Sem.castVal m (.int .i32) (.int .i32 r) = some (.int .i32 r) :=
  (vst_int (k := .i32) r).castVal_self m

private theorem gzwa_castVal_size (m : Mem) (r : BitVec 64) :
    Sem.castVal m (.typedef "z_size_t" (.int .u64)) (.int .u64 r) = some (.int .u64 r) :=
  ValScalarTyped.castVal_self m (ty := .typedef "z_size_t" (.int .u64)) (@Exists.intro (BitVec IntKind.u64.bits) _ r rfl)

private theorem gzwa_disj {p : Val} {owned own : BlockSet} {os : OSState}
    (h1 : DisjointFrom p owned) (h2 : DisjointFrom p (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b))
    (hsub : ∀ b, own b → owned b) :
    DisjointFrom p (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) :=
  fun b hb hbad => hbad.elim (fun ho => h1 b hb (hsub b ho)) (fun he => h2 b hb he)

/-! ## The six `_safe` theorems -/

theorem gzwa_gzflush_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzflush
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzflush_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzflush rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzflush, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp _ => by
      dsimp only [gzflush_contract] at hcp; split at hcp
      · rename_i f fl _; exact ⟨f, rfl, hcp, fun _ _ => ⟨fl, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzflush_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, gzwa_castVal_i32 _ r, by simp [gzflush_contract]⟩
      · exact False.elim hcp)

theorem gzwa_gzputc_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzputc_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzputc rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzputc, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp _ => by
      dsimp only [gzputc_contract] at hcp; split at hcp
      · rename_i f cc _; exact ⟨f, rfl, hcp, fun _ _ => ⟨cc, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzputc_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, gzwa_castVal_i32 _ r, by simp [gzputc_contract]⟩
      · exact False.elim hcp)

theorem gzwa_gzsetparams_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzsetparams_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzsetparams rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzsetparams, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp _ => by
      dsimp only [gzsetparams_contract] at hcp; split at hcp
      · rename_i f lv st _; exact ⟨f, rfl, hcp, fun _ _ => ⟨lv, st, rfl⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzsetparams_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, gzwa_castVal_i32 _ r, by simp [gzsetparams_contract]⟩
      · exact False.elim hcp)

theorem gzwa_gzwrite_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzwrite
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzwrite_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzwrite rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzwrite, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp hdo => by
      dsimp only [gzwrite_contract] at hcp; split at hcp
      · rename_i f buf len
        exact ⟨f, rfl, hcp.1.1, fun _ hsub => ⟨buf, len, rfl, gzwa_disj hcp.1.2 (hdo buf (by simp)) hsub, hcp.2⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzwrite_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, gzwa_castVal_i32 _ r, by simp [gzwrite_contract]⟩
      · exact False.elim hcp)

theorem gzwa_gzfwrite_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzfwrite
      (GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite) (GzwaPost prog gEnv m0 os0 3 GzwaRetU64)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfwrite_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzfwrite rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzfwrite, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp hdo => by
      dsimp only [gzfwrite_contract] at hcp; split at hcp
      · rename_i buf sz ni f
        exact ⟨f, rfl, hcp.1.1, fun _ hsub => ⟨buf, sz, ni, rfl, gzwa_disj hcp.1.2 (hdo buf (by simp)) hsub, hcp.2⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzfwrite_contract] at hcp; split at hcp
      · exact ⟨.int .u64 r, gzwa_castVal_size _ r, by simp [gzfwrite_contract]⟩
      · exact False.elim hcp)

theorem gzwa_gzputs_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputs
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzputs_contract :=
  gzwa_safe_of_body hstep hbody rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzputs rfl
    (fun q hq => by simp only [gzwriteTU_fn_gzputs, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v _ _ _ args hcp hdo => by
      dsimp only [gzputs_contract] at hcp; split at hcp
      · rename_i f s
        exact ⟨f, rfl, hcp.1, fun _ hsub => ⟨s, rfl, gzwa_disj hcp.2.1 (hdo s (by simp)) hsub, hcp.2.2⟩⟩
      · exact False.elim hcp)
    (fun v _ _ _ args ret hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzputs_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, gzwa_castVal_i32 _ r, by simp [gzputs_contract]⟩
      · exact False.elim hcp)

end Zlib.Proof.GzwriteApi
