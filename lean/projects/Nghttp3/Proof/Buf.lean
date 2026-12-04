import Nghttp3.Proof.Init
import VCGen.AutoCore
import VCGen.LibcSpecs

namespace Nghttp3.Proof.Buf

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Buf Nghttp3.Mem

/-! ## 1. Modular `CallSpec`s for `default_free` and `nghttp3_mem_free` -/

private def defaultFreePre (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ ptr ud, args = [ptr, ud] ∧ FreePre m os [ptr]

private def defaultFreePost (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ ptr ud, args = [ptr, ud] ∧ FreePre m os [ptr] ∧ FreePost m os [ptr] rv m' os'

theorem freePre_mono {m_clean m : Mem} {os : OSState} {ptr : Val} {bs : List BlockId}
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hfp : FreePre m_clean os [ptr]) : FreePre m os [ptr] := by
  rcases hfp with h | ⟨b, h, blk, hb, hk⟩
  · exact Or.inl h
  · have hnot : b ∉ bs := fun hmem => by have hn := habs b hmem; rw [hb] at hn; cases hn
    exact Or.inr ⟨b, h, blk, (hagree b hnot).trans hb, hk⟩

theorem freePost_pres {m m' : Mem} {os os' : OSState} {ptr rv : Val}
    (hfp : FreePre m os [ptr]) (hpost : FreePost m os [ptr] rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk := by
  rcases hpost with ⟨_, _, hnb, hnull, hptr⟩
  refine ⟨hnb, fun b blk hb hstk => ?_⟩
  rcases hfp with h | ⟨bp, h, blk0, hbp, hheap⟩
  · injection h with h; subst h; exact (hnull rfl b).trans hb
  · injection h with h; subst h
    have hne : b ≠ bp := by
      rintro rfl
      rw [hbp] at hb
      injection hb with heq
      rw [← heq, hheap] at hstk
      cases hstk
    exact ((hptr bp rfl).2 b hne).trans hb

theorem freePost_drop {m_clean m m_after : Mem} {os os' : OSState} {ptr rv : Val}
    {bs : List BlockId}
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hfp : FreePre m_clean os [ptr])
    (hpost : FreePost m os [ptr] rv m_after os') :
    FreePost m_clean os [ptr] rv (dropBlks m_after bs) os' := by
  rcases hpost with ⟨hrv, hos, hnb, hnull, hptr⟩
  refine ⟨hrv, hos, Nat.le_trans hle hnb, ?_, ?_⟩
  · intro h x
    by_cases hmem : x ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hmem, habs x hmem]
    · rw [dropBlks_blocks_not_mem m_after bs hmem, hnull h x, hagree x hmem]
  · intro b h
    injection h with hp
    subst hp
    have hnot : b ∉ bs := by
      rcases hfp with h0 | ⟨b', h0, blk, hb, _⟩
      · cases h0
      · injection h0 with h0; injection h0 with h0; subst h0
        intro hmem; have hn := habs b hmem; rw [hb] at hn; cases hn
    obtain ⟨hnone, hne⟩ := hptr b rfl
    refine ⟨by rw [dropBlks_blocks_not_mem m_after bs hnot, hnone], fun x hx => ?_⟩
    by_cases hmem : x ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hmem, habs x hmem]
    · rw [dropBlks_blocks_not_mem m_after bs hmem, hne x hx, hagree x hmem]

private theorem default_free_body (prog : Prog)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none) :
    vcFn prog strict (SpecEnv.insert (freeSpec hfn_free (fun _ _ _ _ => Iff.rfl))
      (SpecEnv.empty prog strict Libc.ExtStep))
      memTU_fn_default_free (annotateCStmt {} memTU_fn_default_free.body)
      defaultFreePre defaultFreePost := by
  intro m os args typed _ hpre
  rcases hpre with ⟨ptr, ud, rfl, hfp⟩
  have hptr_ty : ptr = .null ∨ ∃ b off, ptr = .ptr b off := typed _ (List.Mem.head _)
  have hud_ty : ud = .null ∨ ∃ b off, ud = .ptr b off := typed _ (List.Mem.tail _ (List.Mem.head _))
  have hud_def : ud ≠ .undef := by
    rcases hud_ty with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  have hptr_def : ptr ≠ .undef := by
    rcases hptr_ty with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  dsimp only [memTU_fn_default_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 6 vc_unfold
  refine ⟨hud_def, ?_⟩
  iterate 4 vc_unfold
  rw [hlookup_free, henum _ (by decide), hproto_free]
  simp only [Option.map, SpecEnv.insert_apply, freeSpec, CallSpec.of_ext,
    CTy.unqual, List.map, coerceCallArgs, castVal, CTy.isVoid, CTy.intKind?, bind, Option.bind]
  refine ⟨rfl, rfl, rfl, rfl, hptr_def, ?_⟩
  rcases hptr_ty with rfl | ⟨b, off, rfl⟩
  · exact ⟨hfp, fun rv m' os' hpost => by have hrv := hpost.1; subst hrv; exact ⟨.null, ud, rfl, hfp, hpost⟩⟩
  · exact ⟨hfp, fun rv m' os' hpost => by have hrv := hpost.1; subst hrv; exact ⟨.ptr b off, ud, rfl, hfp, hpost⟩⟩

private def defaultFreeSpec (prog : Prog)
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn
    (SpecEnv.insert (freeSpec hfn_free (fun _ _ _ _ => Iff.rfl))
      (SpecEnv.empty prog strict Libc.ExtStep))
    memTU_fn_default_free (annotateCStmt {} memTU_fn_default_free.body)
    defaultFreePre defaultFreePost
    hfn_df (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"ptr", .ptr .void⟩, ⟨"user_data", .ptr .void⟩] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ ⟨_, _, _, _, hfp⟩ => hfp.1⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨ptr, ud, hargs, hfp, hrv, hos, hnb, hnull, hptr⟩ =>
      ⟨ptr, ud, hargs, hfp, hrv, hos, Nat.le_trans hnb hle,
        fun h x => (heq x).trans (hnull h x),
        fun b h => ⟨(heq b).trans (hptr b h).1, fun x hx => (heq x).trans ((hptr b h).2 x hx)⟩⟩)
    (fun {_ _ _ _} _ _ habs hagree _ _ ⟨ptr, ud, hargs, hfp⟩ =>
      ⟨ptr, ud, hargs, freePre_mono habs hagree hfp⟩)
    (fun {_ _ _ _ _ _} ⟨_, _, _, hfp, hpost⟩ => freePost_pres hfp hpost)
    (fun {_ _ _ _ _ _ _} _ hle habs hagree _ _ ⟨ptr, ud, hargs, hfp⟩ ⟨ptr', ud', hargs', _, hpost⟩ => by
      rw [hargs] at hargs'; injection hargs' with h1 h2; injection h2 with h2; subst h1 h2
      exact ⟨ptr, ud, hargs, hfp, freePost_drop hle habs hagree hfp hpost⟩)
    (default_free_body prog hfn_free hproto_free hlookup_free henum)

def memFreePre (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ mem ptr, args = [mem, ptr] ∧ DefaultMemInfo tags m mem ∧ FreePre m os [ptr]

def memFreePost (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ mem ptr, args = [mem, ptr] ∧ DefaultMemInfo tags m mem ∧
    FreePre m os [ptr] ∧ FreePost m os [ptr] rv m' os'

theorem readVal_ptr_block_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (h : readVal tags m b off (.ptr el) = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | none => simp [CTy.unqual, hmb, bind, Option.bind] at h
  | some blk => exact ⟨blk, rfl⟩

theorem readVal_ptr_or_fn_mono {tags : TypeEnv} {m_clean m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {bs : List BlockId}
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (hscalar : (∃ el, ty.unqual = .ptr el) ∨ (∃ r ps var, ty.unqual = .fnPtr r ps var))
    (h : readVal tags m_clean b off ty = some v) :
    readVal tags m b off ty = some v := by
  have hb_some : (m_clean.blocks b).isSome := by
    cases hmb : m_clean.blocks b with
    | none =>
      unfold readVal at h
      rcases hscalar with ⟨el, hu⟩ | ⟨r, ps, var, hu⟩ <;> simp [hu, hmb, bind, Option.bind] at h
    | some _ => rfl
  have hnot : b ∉ bs := fun hmem => by rw [habs b hmem] at hb_some; cases hb_some
  have heq := hagree b hnot
  unfold readVal at h ⊢
  rcases hscalar with ⟨el, hu⟩ | ⟨r, ps, var, hu⟩
  · simp only [hu, bind, Option.bind, Mem.readBytes, heq] at h ⊢; exact h
  · simp only [hu, bind, Option.bind, Mem.readBytes, heq] at h ⊢; exact h

theorem defaultMemInfo_mono {tags : TypeEnv} {m_clean m : Mem} {mem : Val} {bs : List BlockId}
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hlay_ud : fieldLayout? tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_f : fieldLayout? tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (h : DefaultMemInfo tags m_clean mem) : DefaultMemInfo tags m mem := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  unfold DefaultMemInfo
  unfold readField? at h0 h1 h2 h3 h4 ⊢
  cases mem with
  | ptr b off =>
    rcases hlay_m with ⟨om, tm, hfm, rm, psm, vm, hum⟩
    rcases hlay_c with ⟨oc, tc, hfc, rc, psc, vc, huc⟩
    rcases hlay_r with ⟨or_, tr, hfr, rr, psr, vr, hur⟩
    simp only [hlay_ud, hfm, hlay_f, hfc, hfr, bind, Option.bind] at h0 h1 h2 h3 h4 ⊢
    exact ⟨readVal_ptr_or_fn_mono habs hagree (Or.inl ⟨.void, rfl⟩) h0,
      readVal_ptr_or_fn_mono habs hagree (Or.inr ⟨rm, psm, vm, hum⟩) h1,
      readVal_ptr_or_fn_mono habs hagree (Or.inr ⟨.void, [.ptr .void, .ptr .void], false, rfl⟩) h2,
      readVal_ptr_or_fn_mono habs hagree (Or.inr ⟨rc, psc, vc, huc⟩) h3,
      readVal_ptr_or_fn_mono habs hagree (Or.inr ⟨rr, psr, vr, hur⟩) h4⟩
  | _ => cases h0

private theorem mem_free_body (prog : Prog)
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))) :
    vcFn prog strict
      (SpecEnv.insert (defaultFreeSpec prog hfn_df hfn_free hproto_free hlookup_free henum)
        (SpecEnv.empty prog strict Libc.ExtStep))
      memTU_fn_nghttp3_mem_free (annotateCStmt {} memTU_fn_nghttp3_mem_free.body)
      (memFreePre prog.tags) (memFreePost prog.tags) := by
  intro m os args typed _ hpre
  rcases hpre with ⟨mem, ptr, rfl, hmem_info, hfp⟩
  have hptr_ty : ptr = .null ∨ ∃ b off, ptr = .ptr b off := typed _ (List.Mem.tail _ (List.Mem.head _))
  have hptr_def : ptr ≠ .undef := by
    rcases hptr_ty with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  have h_ud_rf := hmem_info.1
  have h_free_rf := hmem_info.2.2.1
  unfold readField? at h_ud_rf h_free_rf
  cases mem with
  | ptr mb moff =>
    simp only [hlay_ud, hlay_free, bind, Option.bind] at h_ud_rf h_free_rf
    have hmb_some : ∃ blk, m.blocks mb = some blk := readVal_ptr_block_some h_ud_rf
    have hfl_ud_const : fieldLayout? prog.tags (.const_ memTy) "user_data" = some (0, .ptr .void) := by
      simpa [fieldLayout?, CTy.unqual, memTy] using hlay_ud
    have hfl_free_const : fieldLayout? prog.tags (.const_ memTy) "free" =
        some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)) := by
      simpa [fieldLayout?, CTy.unqual, memTy] using hlay_free
    dsimp only [memTU_fn_nghttp3_mem_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    iterate 7 vc_unfold
    simp only [hfl_free_const, hfl_ud_const, h_free_rf, h_ud_rf, SpecEnv.insert_apply,
      Option.map, defaultFreeSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
      memTU_fn_default_free, CTy.unqual, List.map]
    refine ⟨trivial, hmb_some, rfl, rfl, rfl, rfl, hptr_def, trivial, hmb_some, ?_⟩
    have hco : coerceCallArgs m [.ptr .void, .ptr .void] false
        [(ptr, .ptr .void), (.null, CTy.decay (.ptr .void))] = some [ptr, .null] := by
      rcases hptr_ty with rfl | ⟨b, off, rfl⟩ <;> rfl
    rw [hco]
    refine ⟨⟨ptr, .null, rfl, hfp⟩, ?_⟩
    intro rv m' os' ⟨ptr', ud', hargs', _, hpost⟩
    injection hargs' with hp1 hp2
    subst hp1
    have hrv := hpost.1; subst hrv
    exact ⟨.ptr mb moff, ptr, rfl, hmem_info, hfp, hpost⟩
  | _ => cases h_ud_rf

def memFreeSpec (prog : Prog)
    (hfn_mf : prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free)
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn
    (SpecEnv.insert (defaultFreeSpec prog hfn_df hfn_free hproto_free hlookup_free henum)
      (SpecEnv.empty prog strict Libc.ExtStep))
    memTU_fn_nghttp3_mem_free (annotateCStmt {} memTU_fn_nghttp3_mem_free.body)
    (memFreePre prog.tags) (memFreePost prog.tags)
    hfn_mf (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"mem", .ptr (.const_ memTy)⟩, ⟨"ptr", .ptr .void⟩] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ ⟨_, _, _, _, _, hfp⟩ => hfp.1⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨mem, ptr, hargs, hinfo, hfp, hrv, hos, hnb, hnull, hptr⟩ =>
      ⟨mem, ptr, hargs, hinfo, hfp, hrv, hos, Nat.le_trans hnb hle,
        fun h x => (heq x).trans (hnull h x),
        fun b h => ⟨(heq b).trans (hptr b h).1, fun x hx => (heq x).trans ((hptr b h).2 x hx)⟩⟩)
    (fun {_ _ _ _} _ _ habs hagree _ _ ⟨mem, ptr, hargs, hinfo, hfp⟩ =>
      ⟨mem, ptr, hargs, defaultMemInfo_mono habs hagree hlay_ud hlay_m hlay_free hlay_c hlay_r hinfo,
        freePre_mono habs hagree hfp⟩)
    (fun {_ _ _ _ _ _} ⟨_, _, _, _, hfp, hpost⟩ => freePost_pres hfp hpost)
    (fun {_ _ _ _ _ _ _} _ hle habs hagree _ _ ⟨mem, ptr, hargs, hinfo, hfp⟩ ⟨mem', ptr', hargs', _, _, hpost⟩ => by
      rw [hargs] at hargs'; injection hargs' with h1 h2; injection h2 with h2; subst h1 h2
      exact ⟨mem, ptr, hargs, hinfo, hfp, freePost_drop hle habs hagree hfp hpost⟩)
    (mem_free_body prog hfn_df hfn_free hproto_free hlookup_free henum hlay_ud hlay_free)

/-! ## 2. `nghttp3_buf_init` -/

theorem init_body (prog : Prog) (owned : BlockSet) (buf : Val)
    (hlookup : (prog.fnStatics "nghttp3_buf_init" ++ prog.globalEnv).lookup "inibuf" = some (4, inibufTy))
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_buf") = 32)
    (hal : alignofTy prog.tags (.structTy "nghttp3_buf") = 8)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8Ty))
    (hP : fieldLayout? prog.tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8Ty))
    (hL : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_init
      (annotateCStmt {} bufTU_fn_nghttp3_buf_init.body)
      (fun m _ args => args = [buf] ∧ BufCell prog.tags owned m buf)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' buf "nghttp3_buf" "begin" = some (.ptr 4 0) ∧
        readField? prog.tags m' buf "nghttp3_buf" "end" = some (.ptr 4 0) ∧
        readField? prog.tags m' buf "nghttp3_buf" "pos" = some (.ptr 4 0) ∧
        readField? prog.tags m' buf "nghttp3_buf" "last" = some (.ptr 4 0) ∧
        FramePreserved m m' (writes [buf])) := by
  intro m os args _ _ ⟨hargs, hcell, _⟩
  subst args
  rcases hcell with ⟨b, off, blk, rfl, hblk, hrw, hin, hsal⟩
  have hs0 : StructCell prog.tags m b off "nghttp3_buf" true :=
    ⟨blk, hblk, fun _ => hrw, hin, hsal⟩
  have hB' : fieldLayout? prog.tags bufTy "begin" = some (0, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hB
  have hE' : fieldLayout? prog.tags bufTy "end" = some (8, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hE
  have hP' : fieldLayout? prog.tags bufTy "pos" = some (16, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hP
  have hL' : fieldLayout? prog.tags bufTy "last" = some (24, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hL
  have hsz_ptr : sizeofTy prog.tags (.ptr u8Ty) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr u8Ty) = 8 := by unfold alignofTy alignofAux; rfl
  have hvt : ValScalarTyped (.ptr u8Ty) (.ptr 4 0) := Or.inr ⟨4, 0, rfl⟩
  obtain ⟨m1, hw1, hs1, hf1B, bs1, hbs1, hwb1⟩ :=
    StructCell.writeField_some hs0 hB rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8) hvt
  obtain ⟨m2, hw2, hs2, hf2E, bs2, hbs2, hwb2⟩ :=
    StructCell.writeField_some hs1 hE rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_refl 8) hvt
  obtain ⟨m3, hw3, hs3, hf3P, bs3, hbs3, hwb3⟩ :=
    StructCell.writeField_some hs2 hP rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; decide) hvt
  obtain ⟨m4, hw4, hs4, hf4L, bs4, hbs4, hwb4⟩ :=
    StructCell.writeField_some hs3 hL rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; decide) hvt
  have hblk1 : ∃ blk1, m1.blocks b = some blk1 := ⟨hs1.choose, hs1.choose_spec.1⟩
  have hblk2 : ∃ blk2, m2.blocks b = some blk2 := ⟨hs2.choose, hs2.choose_spec.1⟩
  have hblk3 : ∃ blk3, m3.blocks b = some blk3 := ⟨hs3.choose, hs3.choose_spec.1⟩
  have hdisj := fun {mA mB : Mem} {f1 f2 : Nat} {fld2 : String} {v2 : Val} {bs : List MemByte}
    (hsA : StructCell prog.tags mA b off "nghttp3_buf" true)
    (hwb : mA.writeBytes b (Int64.ofInt (off.toInt + f1)) bs = some mB)
    (hlen : bs.length = 8) (hle1 : f1 + 8 ≤ 32)
    (hf : fieldLayout? prog.tags (.structTy "nghttp3_buf") fld2 = some (f2, .ptr u8Ty))
    (hle2 : f2 + 8 ≤ 32)
    (hval : readVal prog.tags mA b (Int64.ofInt (off.toInt + f2)) (.ptr u8Ty) = some v2)
    (hd : f1 + 8 ≤ f2 ∨ f2 + 8 ≤ f1) =>
      let ⟨blkA, hbA, _, hinA, hsalA⟩ := hsA
      HasField.of_writeField_disjoint ⟨blkA, hbA, (fun h => by cases h), hinA, hsalA⟩ hwb hlen
        (by rw [hsz]; exact hle1) hf (by rw [hsz, hsz_ptr]; exact hle2) hval (by rw [hsz_ptr]; exact hd)
  have hr1B : readVal prog.tags m1 b (Int64.ofInt (off.toInt + 0)) (.ptr u8Ty) = some (.ptr 4 0) := by
    rcases hf1B with ⟨f, t, hfl, hr⟩; rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2B : readVal prog.tags m2 b (Int64.ofInt (off.toInt + 0)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs1 hwb2 (hbs2.trans hsz_ptr) (by decide) hB (by decide) hr1B (Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2E : readVal prog.tags m2 b (Int64.ofInt (off.toInt + 8)) (.ptr u8Ty) = some (.ptr 4 0) := by
    rcases hf2E with ⟨f, t, hfl, hr⟩; rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr3B : readVal prog.tags m3 b (Int64.ofInt (off.toInt + 0)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs2 hwb3 (hbs3.trans hsz_ptr) (by decide) hB (by decide) hr2B (Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr3E : readVal prog.tags m3 b (Int64.ofInt (off.toInt + 8)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs2 hwb3 (hbs3.trans hsz_ptr) (by decide) hE (by decide) hr2E (Or.inr (by decide))
    rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr3P : readVal prog.tags m3 b (Int64.ofInt (off.toInt + 16)) (.ptr u8Ty) = some (.ptr 4 0) := by
    rcases hf3P with ⟨f, t, hfl, hr⟩; rw [hP] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4B : readVal prog.tags m4 b (Int64.ofInt (off.toInt + 0)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs3 hwb4 (hbs4.trans hsz_ptr) (by decide) hB (by decide) hr3B (Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4E : readVal prog.tags m4 b (Int64.ofInt (off.toInt + 8)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs3 hwb4 (hbs4.trans hsz_ptr) (by decide) hE (by decide) hr3E (Or.inr (by decide))
    rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4P : readVal prog.tags m4 b (Int64.ofInt (off.toInt + 16)) (.ptr u8Ty) = some (.ptr 4 0) := by
    have ⟨f, t, hfl, hr⟩ := hdisj hs3 hwb4 (hbs4.trans hsz_ptr) (by decide) hP (by decide) hr3P (Or.inr (by decide))
    rw [hP] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4L : readVal prog.tags m4 b (Int64.ofInt (off.toInt + 24)) (.ptr u8Ty) = some (.ptr 4 0) := by
    rcases hf4L with ⟨f, t, hfl, hr⟩; rw [hL] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hne_all : ∀ x, x ≠ b → m4.blocks x = m.blocks x := fun x hne =>
    (writeBytes_blocks_ne hwb4 hne).trans
      ((writeBytes_blocks_ne hwb3 hne).trans
        ((writeBytes_blocks_ne hwb2 hne).trans (writeBytes_blocks_ne hwb1 hne)))
  have hframe : FramePreserved m m4 (writes [.ptr b off]) := by
    constructor
    · intro x _ hnot
      exact hne_all x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hne_all x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  dsimp only [bufTU_fn_nghttp3_buf_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hB', hlookup]; dsimp only
  iterate 3 vc_unfold
  refine ⟨⟨_, hblk⟩, hvt, ?_⟩
  rw [hw1]; dsimp only
  rw [hE']; dsimp only; iterate 3 vc_unfold
  refine ⟨hblk1, hvt, ?_⟩
  rw [hw2]; dsimp only
  rw [hP']; dsimp only; iterate 3 vc_unfold
  refine ⟨hblk2, hvt, ?_⟩
  rw [hw3]; dsimp only
  rw [hL']; dsimp only; iterate 3 vc_unfold
  refine ⟨hblk3, hvt, ?_⟩
  rw [hw4]; dsimp only
  refine ⟨?_, ?_, ?_, ?_, hframe⟩
  all_goals simp only [readField?, hB, hE, hP, hL, bind, Option.bind]
  · exact hr4B
  · exact hr4E
  · exact hr4P
  · exact hr4L

/-! ## 3. `nghttp3_buf_left` and `nghttp3_buf_len` -/

private theorem evalPtrDiff_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o1 o2 : Int64}
    (hsz1 : sizeofTy tags u8Ty = 1)
    (hb : m.blocks b = some blk)
    (h1lo : 0 ≤ o1.toInt) (h1hi : o1.toInt ≤ blk.size)
    (h2lo : 0 ≤ o2.toInt) (h2hi : o2.toInt ≤ blk.size) :
    evalPtrDiff strict tags m (.ptr b o1) (.ptr b o2) u8Ty =
      some (.int .i64 (BitVec.ofInt 64 (o1.toInt - o2.toInt))) := by
  have hszlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hszlt
  unfold evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, h1lo, h1hi, h2lo, h2hi,
    decide_true, Bool.and_self, hsz1, bind, Option.bind]
  have hmax : (max 1 (1 : Nat) : Int) = 1 := rfl
  simp only [hmax, Int.emod_one, beq_self_eq_true, guard_true, Int.ediv_one, ofIntExact,
    IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed]
  have hlo : (-(2 ^ (64 - 1)) : Int) ≤ o1.toInt - o2.toInt := by omega
  have hhi : o1.toInt - o2.toInt ≤ (2 ^ (64 - 1) - 1 : Int) := by omega
  simp only [hlo, hhi, decide_true, Bool.and_self, ↓reduceIte]

theorem left_body (prog : Prog) (buf : Val)
    (hsz1 : sizeofTy prog.tags u8Ty = 1)
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8Ty))
    (hL : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_left
      (annotateCStmt {} bufTU_fn_nghttp3_buf_left.body)
      (fun m _ args => args = [buf] ∧ BufLeftPre prog.tags m buf)
      (fun m _ _ rv m' _ =>
        (∃ v : BitVec 64, rv = .int .u64 v ∧ BufLeftPost prog.tags m buf (UInt64.ofBitVec v)) ∧
        ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ ⟨hargs, b, blk, o1, o2, hrE, hrL, hb, h1lo, h1hi, h2lo, h2hi⟩
  subst args
  dsimp only [bufTU_fn_nghttp3_buf_left, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  have hdiff := evalPtrDiff_u8 hsz1 hb h1lo h1hi h2lo h2hi
  unfold readField? at hrE hrL
  cases buf with
  | ptr sb soff =>
    simp only [hE, hL, bind, Option.bind] at hrE hrL
    have hsb : ∃ sblk, m.blocks sb = some sblk := readVal_ptr_block_some hrE
    have hEC : fieldLayout? prog.tags (.const_ bufTy) "end" = some (8, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hE
    have hLC : fieldLayout? prog.tags (.const_ bufTy) "last" = some (24, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hL
    iterate 6 vc_unfold
    rw [hEC, hLC]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrE]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrL]; dsimp only
    unfold vcBinary
    simp only [CTy.isPtr, CTy.decay, CTy.unqual, Bool.true_or, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, applyBinary, hdiff, Option.map, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?,
      ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, bitVec_ofInt_toNat]
    refine ⟨BitVec.ofInt 64 (o1.toInt - o2.toInt), rfl, ?_⟩
    refine ⟨b, o1, o2, ?_, ?_, rfl⟩
    · simp only [readField?, hE, bind, Option.bind]; exact hrE
    · simp only [readField?, hL, bind, Option.bind]; exact hrL
  | _ => cases hrE

theorem len_body (prog : Prog) (buf : Val)
    (hsz1 : sizeofTy prog.tags u8Ty = 1)
    (hP : fieldLayout? prog.tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8Ty))
    (hL : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_len
      (annotateCStmt {} bufTU_fn_nghttp3_buf_len.body)
      (fun m _ args => args = [buf] ∧ BufLenPre prog.tags m buf)
      (fun m _ _ rv m' _ =>
        (∃ v : BitVec 64, rv = .int .u64 v ∧ BufLenPost prog.tags m buf (UInt64.ofBitVec v)) ∧
        ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ ⟨hargs, b, blk, o1, o2, hrL, hrP, hb, h1lo, h1hi, h2lo, h2hi⟩
  subst args
  dsimp only [bufTU_fn_nghttp3_buf_len, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  have hdiff := evalPtrDiff_u8 hsz1 hb h1lo h1hi h2lo h2hi
  unfold readField? at hrL hrP
  cases buf with
  | ptr sb soff =>
    simp only [hL, hP, bind, Option.bind] at hrL hrP
    have hsb : ∃ sblk, m.blocks sb = some sblk := readVal_ptr_block_some hrL
    have hLC : fieldLayout? prog.tags (.const_ bufTy) "last" = some (24, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hL
    have hPC : fieldLayout? prog.tags (.const_ bufTy) "pos" = some (16, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hP
    iterate 6 vc_unfold
    rw [hLC, hPC]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrL]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrP]; dsimp only
    unfold vcBinary
    simp only [CTy.isPtr, CTy.decay, CTy.unqual, Bool.true_or, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, applyBinary, hdiff, Option.map, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?,
      ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, bitVec_ofInt_toNat]
    refine ⟨BitVec.ofInt 64 (o1.toInt - o2.toInt), rfl, ?_⟩
    refine ⟨b, o1, o2, ?_, ?_, rfl⟩
    · simp only [readField?, hL, bind, Option.bind]; exact hrL
    · simp only [readField?, hP, bind, Option.bind]; exact hrP
  | _ => cases hrL

theorem cap_body (prog : Prog) (buf : Val)
    (hsz1 : sizeofTy prog.tags u8Ty = 1)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_cap
      (annotateCStmt {} bufTU_fn_nghttp3_buf_cap.body)
      (fun m _ args => args = [buf] ∧ BufSpan prog.tags m buf "end" "begin")
      (fun m _ _ rv m' _ =>
        (∃ v : BitVec 64, rv = .int .u64 v ∧ BufSpanVal prog.tags m buf "end" "begin" (UInt64.ofBitVec v)) ∧
        ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ ⟨hargs, b, blk, o1, o2, hrE, hrB, hb, h1lo, h1hi, h2lo, h2hi⟩
  subst args
  dsimp only [bufTU_fn_nghttp3_buf_cap, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  have hdiff := evalPtrDiff_u8 hsz1 hb h1lo h1hi h2lo h2hi
  unfold readField? at hrE hrB
  cases buf with
  | ptr sb soff =>
    simp only [hE, hB, bind, Option.bind] at hrE hrB
    have hsb : ∃ sblk, m.blocks sb = some sblk := readVal_ptr_block_some hrE
    have hEC : fieldLayout? prog.tags (.const_ bufTy) "end" = some (8, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hE
    have hBC : fieldLayout? prog.tags (.const_ bufTy) "begin" = some (0, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hB
    iterate 6 vc_unfold
    rw [hEC, hBC]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrE]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrB]; dsimp only
    unfold vcBinary
    simp only [CTy.isPtr, CTy.decay, CTy.unqual, Bool.true_or, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, applyBinary, hdiff, Option.map, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?,
      ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, bitVec_ofInt_toNat]
    refine ⟨BitVec.ofInt 64 (o1.toInt - o2.toInt), rfl, ?_⟩
    refine ⟨b, o1, o2, ?_, ?_, rfl⟩
    · simp only [readField?, hE, bind, Option.bind]; exact hrE
    · simp only [readField?, hB, bind, Option.bind]; exact hrB
  | _ => cases hrE

theorem offset_body (prog : Prog) (buf : Val)
    (hsz1 : sizeofTy prog.tags u8Ty = 1)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty))
    (hP : fieldLayout? prog.tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_offset
      (annotateCStmt {} bufTU_fn_nghttp3_buf_offset.body)
      (fun m _ args => args = [buf] ∧ BufSpan prog.tags m buf "pos" "begin")
      (fun m _ _ rv m' _ =>
        (∃ v : BitVec 64, rv = .int .u64 v ∧ BufSpanVal prog.tags m buf "pos" "begin" (UInt64.ofBitVec v)) ∧
        ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ ⟨hargs, b, blk, o1, o2, hrP, hrB, hb, h1lo, h1hi, h2lo, h2hi⟩
  subst args
  dsimp only [bufTU_fn_nghttp3_buf_offset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  have hdiff := evalPtrDiff_u8 hsz1 hb h1lo h1hi h2lo h2hi
  unfold readField? at hrP hrB
  cases buf with
  | ptr sb soff =>
    simp only [hP, hB, bind, Option.bind] at hrP hrB
    have hsb : ∃ sblk, m.blocks sb = some sblk := readVal_ptr_block_some hrP
    have hPC : fieldLayout? prog.tags (.const_ bufTy) "pos" = some (16, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hP
    have hBC : fieldLayout? prog.tags (.const_ bufTy) "begin" = some (0, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hB
    iterate 6 vc_unfold
    rw [hPC, hBC]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrP]; dsimp only
    refine ⟨rfl, hsb, ?_⟩
    rw [hrB]; dsimp only
    unfold vcBinary
    simp only [CTy.isPtr, CTy.decay, CTy.unqual, Bool.true_or, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, applyBinary, hdiff, Option.map, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?,
      ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, bitVec_ofInt_toNat]
    refine ⟨BitVec.ofInt 64 (o1.toInt - o2.toInt), rfl, ?_⟩
    refine ⟨b, o1, o2, ?_, ?_, rfl⟩
    · simp only [readField?, hP, bind, Option.bind]; exact hrP
    · simp only [readField?, hB, bind, Option.bind]; exact hrB
  | _ => cases hrP

/-! ## 4. `nghttp3_buf_reset` -/

private theorem valScalarTyped_of_readVal_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (hr : readVal tags m b off (.ptr el) = some v) :
    ValScalarTyped (.ptr el) v := by
  unfold readVal at hr
  simp only [CTy.unqual, bind, Option.bind] at hr
  cases hmb : m.blocks b with
  | none => simp [hmb] at hr
  | some blk =>
    simp only [hmb] at hr
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      cases hrb : m.readBytes b off 8 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hd : Mem.decodePtr bs with
        | none => simp [hd] at hr
        | some pv =>
          simp only [hd] at hr
          cases pv with
          | null => simp at hr; subst hr; exact Or.inl rfl
          | ptr pb po => simp at hr; subst hr; exact Or.inr ⟨pb, po, rfl⟩
          | fnPtr _ => simp at hr

theorem reset_body (prog : Prog) (owned : BlockSet) (buf : Val)
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_buf") = 32)
    (hal : alignofTy prog.tags (.structTy "nghttp3_buf") = 8)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8Ty))
    (hP : fieldLayout? prog.tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8Ty))
    (hL : fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) bufTU_fn_nghttp3_buf_reset
      (annotateCStmt {} bufTU_fn_nghttp3_buf_reset.body)
      (fun m _ args => args = [buf] ∧ BufResetPre prog.tags owned m buf)
      (fun m _ _ rv m' _ => rv = .void ∧ BufResetPost prog.tags m m' buf ∧
        FramePreserved m m' (writes [buf])) := by
  intro m os args _ _ ⟨hargs, ⟨hcell, _⟩, hbeg_some⟩
  subst args
  rcases hcell with ⟨b, off, blk, rfl, hblk, hrw, hin, hsal⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hbeg_some
  have hp_raw : readVal prog.tags m b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr u8Ty) = some p := by
    simpa [readField?, hB, bind, Option.bind] using hp
  have hvt : ValScalarTyped (.ptr u8Ty) p := valScalarTyped_of_readVal_ptr hp_raw
  have hs0 : StructCell prog.tags m b off "nghttp3_buf" true :=
    ⟨blk, hblk, fun _ => hrw, hin, hsal⟩
  have hB' : fieldLayout? prog.tags bufTy "begin" = some (0, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hB
  have hP' : fieldLayout? prog.tags bufTy "pos" = some (16, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hP
  have hL' : fieldLayout? prog.tags bufTy "last" = some (24, .ptr u8Ty) := by
    simpa [fieldLayout?, CTy.unqual, bufTy] using hL
  have hsz_ptr : sizeofTy prog.tags (.ptr u8Ty) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr u8Ty) = 8 := by unfold alignofTy alignofAux; rfl
  obtain ⟨m1, hw1, hs1, hf1L, bs1, hbs1, hwb1⟩ :=
    StructCell.writeField_some hs0 hL rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; decide) hvt
  obtain ⟨m2, hw2, hs2, hf2P, bs2, hbs2, hwb2⟩ :=
    StructCell.writeField_some hs1 hP rfl (by rw [hsz, hsz_ptr]; decide) (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; decide) hvt
  have hblk1 : ∃ blk1, m1.blocks b = some blk1 := ⟨hs1.choose, hs1.choose_spec.1⟩
  have hdisj_read : ∀ {mA mB : Mem} {f1 f2 : Nat} {bs : List MemByte},
      StructCell prog.tags mA b off "nghttp3_buf" true →
      mA.writeBytes b (Int64.ofInt (off.toInt + f1)) bs = some mB →
      bs.length = 8 → f1 + 8 ≤ 32 → f2 + 8 ≤ 32 → (f1 + 8 ≤ f2 ∨ f2 + 8 ≤ f1) →
      readVal prog.tags mB b (Int64.ofInt (off.toInt + f2)) (.ptr u8Ty) =
        readVal prog.tags mA b (Int64.ofInt (off.toInt + f2)) (.ptr u8Ty) := by
    intro mA mB f1 f2 bs hsA hwb hlen hle1 hle2 hd
    rcases hsA with ⟨blkA, hblkA, _, hinA, _⟩
    rw [hsz] at hinA
    have ⟨ho, hbd⟩ := inBounds_iff.mp hinA
    have hszlt := blkA.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have h1 := int64_ofInt_toInt (x := off.toInt + f1) (by omega) (by omega)
    have h2 := int64_ofInt_toInt (x := off.toInt + f2) (by omega) (by omega)
    exact readVal_writeBytes_disjoint hblkA hwb (by omega) (by omega) (by rw [h1, h2, hlen, hsz_ptr]; omega)
  have hr2B : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr u8Ty) = some p := by
    rw [hdisj_read (f1 := 16) (f2 := 0) hs1 hwb2 (hbs2.trans hsz_ptr) (by decide) (by decide) (Or.inr (by decide)),
        hdisj_read (f1 := 24) (f2 := 0) hs0 hwb1 (hbs1.trans hsz_ptr) (by decide) (by decide) (Or.inr (by decide)), hp_raw]
  have hr2E : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (8 : Nat))) (.ptr u8Ty) =
      readVal prog.tags m b (Int64.ofInt (off.toInt + (8 : Nat))) (.ptr u8Ty) := by
    rw [hdisj_read (f1 := 16) (f2 := 8) hs1 hwb2 (hbs2.trans hsz_ptr) (by decide) (by decide) (Or.inr (by decide)),
        hdisj_read (f1 := 24) (f2 := 8) hs0 hwb1 (hbs1.trans hsz_ptr) (by decide) (by decide) (Or.inr (by decide))]
  have hr1L : readVal prog.tags m1 b (Int64.ofInt (off.toInt + (24 : Nat))) (.ptr u8Ty) = some p := by
    rcases hf1L with ⟨f, t, hfl, hr⟩; rw [hL] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2L : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (24 : Nat))) (.ptr u8Ty) = some p := by
    rw [hdisj_read (f1 := 16) (f2 := 24) hs1 hwb2 (hbs2.trans hsz_ptr) (by decide) (by decide) (Or.inl (by decide)), hr1L]
  have hr2P : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (16 : Nat))) (.ptr u8Ty) = some p := by
    rcases hf2P with ⟨f, t, hfl, hr⟩; rw [hP] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hne_all : ∀ x, x ≠ b → m2.blocks x = m.blocks x := fun x hne =>
    (writeBytes_blocks_ne hwb2 hne).trans (writeBytes_blocks_ne hwb1 hne)
  have hframe : FramePreserved m m2 (writes [.ptr b off]) := by
    constructor
    · intro x _ hnot
      exact hne_all x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hne_all x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  have hmod_disj : ∀ q ∈ [(b, Int64.ofInt (off.toInt + (24 : Nat)), sizeofTy prog.tags (.ptr u8Ty))],
      q.1 ≠ b ∨ q.2.1.toInt + (q.2.2 : Int) ≤ (Int64.ofInt (off.toInt + (16 : Nat))).toInt ∨
      (Int64.ofInt (off.toInt + (16 : Nat))).toInt + (sizeofTy prog.tags (.ptr u8Ty) : Int) ≤ q.2.1.toInt := by
    intro q hq
    rw [List.mem_singleton] at hq
    subst q
    have hin32 : Mem.inBounds blk off 32 = true := by rwa [hsz] at hin
    have ⟨ho, hbd⟩ := inBounds_iff.mp hin32
    have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have h16 := int64_ofInt_toInt (x := off.toInt + (16 : Nat)) (by omega) (by omega)
    have h24 := int64_ofInt_toInt (x := off.toInt + (24 : Nat)) (by omega) (by omega)
    right; right; rw [h16, h24, hsz_ptr]; omega
  dsimp only [bufTU_fn_nghttp3_buf_reset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 9 vc_unfold
  rw [hP', hL', hB']; dsimp only
  refine ⟨rfl, ⟨_, hblk⟩, ?_⟩
  rw [hp_raw]; dsimp only
  refine ⟨⟨_, hblk⟩, ?_⟩
  have hpc : vcPureCast? (.ptr u8Ty) p = some p := by
    rcases hvt with rfl | ⟨pb, po, rfl⟩ <;> rfl
  unfold vcCast
  rw [hpc]; dsimp only
  refine ⟨hvt, ?_⟩
  rw [hw1]; dsimp only
  refine ⟨hblk1, hmod_disj, ?_⟩
  rw [hpc]; dsimp only
  refine ⟨hvt, ?_⟩
  rw [hw2]; dsimp only
  refine ⟨⟨p, hp, ?_, ?_, ?_, ?_⟩, hframe⟩
  · simp only [readField?, hB, bind, Option.bind]; exact hr2B
  · simp only [readField?, hE, bind, Option.bind]; exact hr2E
  · simp only [readField?, hP, bind, Option.bind]; exact hr2P
  · simp only [readField?, hL, bind, Option.bind]; exact hr2L

/-! ## 5. `nghttp3_buf_free` -/

theorem free_body (prog : Prog) (owned : BlockSet) (mEntry : Mem) (buf mem : Val)
    (hfn_mf : prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free)
    (hproto_mf : prog.fnProtos "nghttp3_mem_free" = some (memTU_fn_nghttp3_mem_free.retTy, memTU_fn_nghttp3_mem_free.params.map (·.ty), false))
    (hfn_df : prog.fns "default_free" = some memTU_fn_default_free)
    (hfn_free : prog.fns "free" = none)
    (hproto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookup_ini : (prog.fnStatics "nghttp3_buf_free" ++ prog.globalEnv).lookup "inibuf" = some (4, inibufTy))
    (hlookup_mf : (prog.fnStatics "nghttp3_buf_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (hlookup_free : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henum : ∀ x, isNgEnum x = false → enumConst? prog.tags x = none)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty))
    (hlay_ud : fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void))
    (hlay_m : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_free : fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    (hlay_c : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (hlay_r : ∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var)
    (h4_owned : owned 4)
    (h4_uniq : ∀ p, BufSentinel owned mEntry p → p = .ptr 4 0) :
    vcFn prog strict
      (SpecEnv.insert (memFreeSpec prog hfn_mf hfn_df hfn_free hproto_free hlookup_free henum hlay_ud hlay_m hlay_free hlay_c hlay_r)
        (SpecEnv.empty prog strict Libc.ExtStep))
      bufTU_fn_nghttp3_buf_free (annotateCStmt {} bufTU_fn_nghttp3_buf_free.body)
      (fun m _ args => m = mEntry ∧ args = [buf, mem] ∧ BufFreePre prog.tags owned m buf mem)
      (fun m _ _ rv m' _ => rv = .void ∧ BufFreePost prog.tags owned m m' buf ∧
        FramePreserved m m' (bufFreeWrites prog.tags m buf) ∧
        ∀ b, owned b → m'.blocks b = m.blocks b) := by
  intro m os args typed _ ⟨hm_eq, hargs, p, hp, hcase⟩
  subst hm_eq args
  have hmem_ty : mem = .null ∨ ∃ mb mo, mem = .ptr mb mo := typed _ (List.Mem.tail _ (List.Mem.head _))
  have hmem_def : mem ≠ .undef := by
    rcases hmem_ty with rfl | ⟨mb, mo, rfl⟩ <;> intro h <;> cases h
  unfold readField? at hp
  cases buf with
  | ptr sb soff =>
    simp only [hB, bind, Option.bind] at hp
    have hsb : ∃ sblk, m.blocks sb = some sblk := readVal_ptr_block_some hp
    have hB' : fieldLayout? prog.tags bufTy "begin" = some (0, .ptr u8Ty) := by
      simpa [fieldLayout?, CTy.unqual, bufTy] using hB
    have hp_rf : readField? prog.tags m (.ptr sb soff) "nghttp3_buf" "begin" = some p := by
      simp only [readField?, hB, bind, Option.bind]; exact hp
    dsimp only [bufTU_fn_nghttp3_buf_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    dsimp only
    rcases hcase with hsent | ⟨hmem_info, hptr_case⟩
    · -- Case 1: buf->begin == &inibuf (block 4)
      have hp4 : p = .ptr 4 0 := h4_uniq p hsent
      subst hp4
      iterate 4 vc_unfold
      rw [hB']; dsimp only
      refine ⟨rfl, hsb, ?_⟩
      rw [hp, hlookup_ini]
      dsimp only [vcPtrEqBool?, beq_self_eq_true, Bool.and_self]
      refine ⟨fun _ => ⟨?_, FramePreserved.refl m _⟩, fun h => False.elim (h (by decide))⟩
      intro p' hp'
      rw [hp_rf] at hp'; injection hp' with hp'; subst hp'
      exact ⟨fun _ _ => rfl, fun _ _ hns => False.elim (hns hsent)⟩
    · -- Case 2: buf->begin is NULL or a live non-owned heap block; call nghttp3_mem_free
      have hcmp : vcPtrEqBool? p (.ptr 4 0) = some false := by
        rcases hptr_case with rfl | ⟨hb_id, hblk, rfl, hnot_own, _, _⟩
        · rfl
        · have hne4 : hb_id ≠ 4 := fun h => hnot_own (h ▸ h4_owned)
          have hne4b : (hb_id == 4) = false := beq_false_of_ne hne4
          simp only [vcPtrEqBool?, hne4b, Bool.false_and]
      iterate 4 vc_unfold
      rw [hB']; dsimp only
      refine ⟨rfl, hsb, ?_⟩
      rw [hp, hlookup_ini]
      unfold vcBinary
      simp only [show addressOf prog.fnProtos 4 0 inibufTy = (.ptr 4 0, .ptr inibufTy) from rfl,
        CTy.isPtr, CTy.unqual, hcmp, vcBranch, vcTruthy]
      refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
      rw [hlookup_mf, henum _ (by decide), hproto_mf]; dsimp only
      simp only [Option.map, SpecEnv.insert_apply, memFreeSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
        memTU_fn_nghttp3_mem_free, CTy.unqual, List.map]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      iterate 5 vc_unfold
      rw [hB']; dsimp only
      refine ⟨hmem_def, rfl, hsb, ?_⟩
      rw [hp]; dsimp only
      have hfp : FreePre m os [p] := by
        rcases hptr_case with rfl | ⟨hb_id, hblk, rfl, _, hmb, hheap⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb_id, rfl, hblk, hmb, hheap⟩
      have hp_vt := valScalarTyped_of_readVal_ptr hp
      have hco : coerceCallArgs m [.ptr (.const_ memTy), .ptr .void] false
          [(mem, .ptr (.const_ memTy)), (p, CTy.decay (.ptr u8Ty))] = some [mem, p] := by
        rcases hmem_ty with rfl | ⟨mb, mo, rfl⟩ <;> rcases hp_vt with rfl | ⟨pb, po, rfl⟩ <;> rfl
      rw [hco]
      refine ⟨⟨mem, p, rfl, hmem_info, hfp⟩, ?_⟩
      intro rv m' os' ⟨mem', p', hargs', _, _, hrv, _, _, hnull, hptr⟩
      injection hargs' with hm_eq hp_eq; injection hp_eq with hp_eq; subst hm_eq hp_eq
      refine ⟨?_, ?_, ?_⟩
      · intro p2 hp2
        rw [hp_rf] at hp2; injection hp2 with hp2; subst hp2
        rcases hptr_case with rfl | ⟨hb_id, hblk, rfl, hnot_own, _, _⟩
        · exact ⟨fun _ x => hnull rfl x, fun _ h => by cases h⟩
        · refine ⟨fun h => ?_, fun b hb _ => by injection hb with hb; subst hb; exact (hptr hb_id rfl).1⟩
          rcases h with hsent | hnul
          · have heq := h4_uniq (.ptr hb_id 0) hsent
            injection heq with heq; subst heq; exact False.elim (hnot_own h4_owned)
          · cases hnul
      · rcases hptr_case with rfl | ⟨hb_id, hblk, rfl, _, _, _⟩
        · exact FramePreserved.of_unchanged (fun x _ => hnull rfl x)
        · obtain ⟨_, hne⟩ := hptr hb_id rfl
          constructor
          · intro x _ hnot
            exact hne x (fun h => hnot (by subst h; exact hp_rf))
          · intro x blkx habs hpres hnot
            rw [hne x (fun h => hnot (by subst h; exact hp_rf)), habs] at hpres
            cases hpres
      · intro b hown
        rcases hptr_case with rfl | ⟨hb_id, hblk, rfl, hnot_own, _, _⟩
        · exact hnull rfl b
        · exact (hptr hb_id rfl).2 b (fun h => hnot_own (h ▸ hown))
  | _ => cases hp

theorem mem_free_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = nghttp3_mem_free_contract.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ nghttp3_mem_free_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : nghttp3_mem_free_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "nghttp3_mem_free" args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ("nghttp3_mem_free" = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics "nghttp3_mem_free" ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy nghttp3_mem_free_contract.retTy rv ∧
        nghttp3_mem_free_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (nghttp3_mem_free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hfMF, hpMF, hfDF, _, hfLibcFree, hpLibcFree⟩,
    ⟨_, _, _, hlLibcFree, henum⟩, ⟨_, _, _, _, _, _, _, hUD, hMFree⟩, _⟩ := buf_init_facts hi
  rcases args with _ | ⟨mem, _ | ⟨ptr, _ | _⟩⟩ <;> try cases hlen
  have hmem_ty := hty _ _ (List.Mem.head _)
  have hptr_ty := hty _ _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨hmem_info, hfp_raw⟩ := hpre
  have hfp : FreePre m os [ptr] := by
    rcases hfp_raw with rfl | ⟨b, blk, rfl, _, hb, hk⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl, blk, hb, hk⟩
  have hcall : ∃ s, callState prog env m os "nghttp3_mem_free" [mem, ptr] = some s := by
    unfold callState; rw [hpMF]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have wp := WPTerm.callState_of_vcFn (fn := memTU_fn_nghttp3_mem_free) hfMF hpMF rfl (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"mem", .ptr (.const_ memTy)⟩, ⟨"ptr", .ptr .void⟩] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inl ⟨rfl, fun _ _ _ _ _ _ ⟨_, _, _, _, _, hpost⟩ => hpost.1⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨mem', ptr', hargs, hinfo, hfp', hrv, hos, hnb, hnull, hptr⟩ =>
      ⟨mem', ptr', hargs, hinfo, hfp', hrv, hos, Nat.le_trans hnb hle,
        fun h x => (heq x).trans (hnull h x),
        fun b h => ⟨(heq b).trans (hptr b h).1, fun x hx => (heq x).trans ((hptr b h).2 x hx)⟩⟩)
    (mem_free_body prog hfDF hfLibcFree hpLibcFree hlLibcFree henum hUD hMFree) rfl
    (fun pv hpv => by
      change pv ∈ [(⟨"mem", .ptr (.const_ memTy)⟩, mem), (⟨"ptr", .ptr .void⟩, ptr)] at hpv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl
      · exact valScalarTyped_of_valHasCTy rfl hmem_ty
      · exact valScalarTyped_of_valHasCTy rfl hptr_ty)
    ⟨mem, ptr, rfl, hmem_info, hfp⟩ hcall
  refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
  obtain ⟨mem', ptr', hargs', _, _, hrv, _, _, hnull, hptr⟩ := wp.post hr
  injection hargs' with h1 h2; injection h2 with h2; subst h1 h2 hrv
  refine ⟨fun h => absurd h (by decide), rfl, ?_, ?_, ?_⟩
  · refine ⟨fun hn b => hnull (by subst hn; rfl) b, fun b hb => (hptr b (by subst hb; rfl)).1⟩
  · rcases hfp_raw with rfl | ⟨bp, blk, rfl, _, _, _⟩
    · exact FramePreserved.of_unchanged (fun x _ => hnull rfl x)
    · obtain ⟨_, hne⟩ := hptr bp rfl
      exact ⟨fun x _ hnot => hne x (fun h => hnot ⟨.ptr bp 0, List.Mem.head _, by subst h; rfl⟩),
        fun x blkx habs hpres hnot => by
          rw [hne x (fun h => hnot ⟨.ptr bp 0, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
          cases hpres⟩
  · intro x blkx hb0 hne hgk
    have hpres := kept x blkx hb0 hne hgk
    rcases hfp_raw with rfl | ⟨bp, blk, rfl, hnot_own, _, _⟩
    · exact (hnull rfl x).trans hpres
    · exact ((hptr bp rfl).2 x (fun h => hnot_own (h ▸ ⟨blkx, hb0, hne, hgk⟩))).trans hpres

end Nghttp3.Proof.Buf
