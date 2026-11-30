import Zlib.Proof.Inflate.Main.Pro2

/-!
# `Zlib.Proof.InflateMainSpecTop` — `inflateSpec`: the `FrozenCallSafeSpec` of `inflate()`

Against the corrected `InflatePreG` / `FrozenInflatePostLG`.  Inputs: the contract's framing
obligations (`hpost_ext`, `hpre_mono`, `hpost_stack`, `hpost_drop`) and `hafter` (statements
15.. of the body, `IfAfterDeclsW`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

noncomputable def inflateSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hpost_ext : ∀ m0' os0' args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m1 os' →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args → InflatePreG prog gEnv m0 os0 m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
      (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m_after os' →
      FrozenInflatePostLG prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os')
    (hafter : IfAfterDeclsW prog gEnv m0 os0 (zlibExt userExt)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflate
      (InflatePreG prog gEnv m0 os0) (FrozenInflatePostLG prog gEnv m0 os0) where
  spec := ifSafeSpecOfBody inflateTU_fn_inflate (InflatePreG prog gEnv m0 os0)
    (FrozenInflatePostLG prog gEnv m0 os0) h.prog_fns_inflate
    (fun p hp => by
      simp only [inflateTU_fn_inflate, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    rfl hpost_ext @hpre_mono @hpost_stack @hpost_drop (if_bodyObl hafter)
  sym_eq := rfl
  paramTys_eq := rfl
  retTy_eq := rfl
  variadic_eq := rfl
  pre_eq := rfl
  post_eq := rfl

end Zlib.Proof.InflateMain
