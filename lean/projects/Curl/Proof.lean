import C99.Proof.InitNames
import Curl.Safety
import Curl.Proof.Ftplistparser
import Curl.Proof.Inferred
import Curl.Proof.Progress
import Curl.Proof.Setopt
import Curl.Proof.Timediff
import VCGen.Call
import VCGen.AutoCore
import VCGen.LibcSpecs
import Curl.Proof.Inferred2

namespace Curl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Curl.Spec Curl.Nonblock

private def ErrnoOnlyRel (m : Mem) (os : OSState) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ (∀ x, x ≠ os.errnoBlk → m'.blocks x = m.blocks x) ∧ ErrnoWritable m' os'

private theorem errnoWritable_of_blocks_eq {m1 m2 : Mem} {os : OSState}
    (heq : m2.blocks os.errnoBlk = m1.blocks os.errnoBlk) (h : ErrnoWritable m1 os) :
    ErrnoWritable m2 os := by
  obtain ⟨b, off, blk, hptr, hb, hp, hin⟩ := h
  cases hptr
  exact ⟨os.errnoBlk, 0, blk, rfl, heq ▸ hb, hp, hin⟩

private theorem errnoWritable_writeErrno_some {m : Mem} {os : OSState}
    (h : ErrnoWritable m os) (e : Int32) :
    ∃ m', Libc.writeErrno m os e = some m' := by
  obtain ⟨b, off, blk, hptr, hb, hp, hin⟩ := h
  cases hptr
  have hlen : (Mem.encodeInt .i32 (BitVec.ofInt IntKind.i32.bits e.toInt)).length = 4 :=
    encodeInt_length .i32 _
  exact writeBytes_eq_some hb hp (hlen.symm ▸ hin)

private theorem errnoOnlyRel_of_post {m m' : Mem} {os os' : OSState}
    (hw : ErrnoWritable m os) (hp : ErrnoOnlyPost m os m' os') :
    ErrnoOnlyRel m os m' os' := by
  obtain ⟨b, off, blk, hptr, hb, hperm, hin⟩ := hw
  cases hptr
  obtain ⟨hos, _, hother, herr⟩ := hp
  obtain ⟨eblk', _, hb', hwa⟩ := herr blk hb
  exact ⟨hos, hother, os'.errnoBlk, 0, eblk', rfl, hos ▸ hb', hwa.1.2.2.1 ▸ hperm,
    hwa.inBounds.trans hin⟩

private theorem errnoOnlyRel_trans {m m1 m2 : Mem} {os os1 os2 : OSState}
    (h1 : ErrnoOnlyRel m os m1 os1) (h2 : ErrnoOnlyRel m1 os1 m2 os2) :
    ErrnoOnlyRel m os m2 os2 := by
  obtain ⟨hos1, hne1, _⟩ := h1
  obtain ⟨hos2, hne2, hw2⟩ := h2
  refine ⟨hos2.trans hos1, ?_, hw2⟩
  intro x hx
  exact (hne2 x (hos1 ▸ hx)).trans (hne1 x hx)

private theorem errnoOnlyRel_frame {m m' : Mem} {os os' : OSState}
    (h : ErrnoOnlyRel m os m' os') :
    FramePreserved m m' (fun b => False ∨ b = os.errnoBlk) := by
  obtain ⟨_, hne, _⟩ := h
  constructor
  · intro b _ hout
    exact hne b fun heq => hout (Or.inr heq)
  · intro b blk habs hpres hout
    have hne' : b ≠ os.errnoBlk := fun heq => hout (Or.inr heq)
    rw [hne b hne', habs] at hpres
    cases hpres

private theorem extOk_fcntl_inv {fd cmd : BitVec 32} {rest : List Val}
    {m : Mem} {os : OSState} {ret : Val} {m' : Mem} {os' : OSState}
    (hok : Libc.ExtOk "fcntl" (.int .i32 fd :: .int .i32 cmd :: rest) m os ret m' os') :
    ∃ r e : Int32, os' = os ∧
      ret = .int .i32 (BitVec.ofInt 32 r.toInt) ∧ Libc.writeErrno m os e = some m' := by
  have h : ∀ {fn args mA osA retA mB osB}, Libc.ExtOk fn args mA osA retA mB osB →
      fn = "fcntl" → args = .int .i32 fd :: .int .i32 cmd :: rest →
      ∃ r e : Int32, osB = osA ∧
        retA = .int .i32 (BitVec.ofInt 32 r.toInt) ∧ Libc.writeErrno mA osA e = some mB := by
    intro fn args mA osA retA mB osB hext
    cases hext
    case fcntl_ok _ _ _ r e herr =>
      intro _ _
      exact ⟨r, e, rfl, rfl, herr⟩
    case lseek_ok =>
      intro h _; subst h
      exact absurd (by assumption : "fcntl" = "lseek" ∨ "fcntl" = "lseek64") (by decide)
    case printf_zero =>
      intro h _; subst h
      exact absurd (by assumption : "fcntl" = "snprintf" ∨ "fcntl" = "vsnprintf") (by decide)
    case printf_ok =>
      intro h _; subst h
      exact absurd (by assumption : "fcntl" = "snprintf" ∨ "fcntl" = "vsnprintf") (by decide)
    all_goals (intro h _; contradiction)
  exact h hok rfl rfl

private def FcntlWritablePre (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ErrnoWritable m os ∧
  ∃ (fd cmd : BitVec 32) (rest : List Val), args = .int .i32 fd :: .int .i32 cmd :: rest

private def fcntlWritableSpec {prog : Prog} {cfg : PointerConfig}
    (hnfn : prog.fns "fcntl" = none) :
    CallSpec prog cfg Libc.ExtStep :=
  CallSpec.of_ext "fcntl" "fcntl" [.int .i32, .int .i32] (.int .i32) true
    FcntlWritablePre FcntlPost hnfn (fun _ _ _ _ => Iff.rfl)
    (fun {_ m os _} bs _ habs hagree _ _ ⟨herr, hargs⟩ => by
      obtain ⟨_, _, eblk, hptr, he, hp, hin⟩ := herr
      cases hptr
      have henot : os.errnoBlk ∉ bs := fun hm => by have hn := habs _ hm; rw [he] at hn; cases hn
      exact ⟨⟨os.errnoBlk, 0, eblk, rfl, (hagree os.errnoBlk henot).trans he, hp, hin⟩, hargs⟩)
    (fun {m_clean m m' os _ _ _} bs _ habs hagree _ _ ⟨herr_pre, _⟩ ⟨herr, _⟩ => by
      obtain ⟨_, _, eblk0, hptr, he0, _, _⟩ := herr_pre
      cases hptr
      have henot : os.errnoBlk ∉ bs := fun hm => by have hn := habs _ hm; rw [he0] at hn; cases hn
      obtain ⟨_, hle, hother, hwr⟩ := herr
      refine ⟨hle, ?_, ?_⟩
      · intro b hb blk hbm _
        have hne : b ≠ os.errnoBlk := fun heq => henot (heq ▸ hb)
        rw [hother b hne, hbm]
      · intro b blk hbm hstk
        by_cases hbe : b = os.errnoBlk
        · subst hbe
          obtain ⟨eblk', _, hb', hwa⟩ := hwr blk hbm
          exact ⟨eblk', hb', hwa.1.2.2.2.1.trans hstk⟩
        · rw [hother b hbe]
          exact ⟨blk, hbm, hstk⟩)
    (fun bs hnb habs hagree _ _ _ ⟨herr, hret⟩ =>
      ⟨ErrnoOnlyPost.post_drop bs hnb habs hagree herr, hret⟩)
    (fun m os args hpre => by
      rcases hpre with ⟨herr, fd, cmd, rest, rfl⟩
      obtain ⟨m0', hm0'⟩ := errnoWritable_writeErrno_some herr 0
      refine ⟨⟨.int .i32 (BitVec.ofInt 32 (0 : Int32).toInt), m0', os,
          Libc.ExtOk.fcntl_ok fd cmd rest 0 0 m m0' os hm0'⟩, fun ret m' os' hok => ?_⟩
      obtain ⟨r, e, rfl, rfl, herr'⟩ := extOk_fcntl_inv hok
      exact ⟨ErrnoOnlyPost.of_writeErrno herr', r, rfl⟩)

private def curlSpecs (prog : Prog) (hf : prog.fns "fcntl" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "fcntl" => some (fcntlWritableSpec hf)
  | _ => none

private theorem initProg_errnoWritable {gb sb str eb prog env m0 os0}
    (init : initProg Curl.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    ErrnoWritable m0 os0 := by
  unfold initProg at init
  simp only [bind, Option.bind] at init
  split at init <;> try contradiction
  rename_i pair he
  obtain ⟨ebid, m1⟩ := pair
  have hglobs : (progOfTUs Curl.contractedFiles).globals = [] := rfl
  have hst : collectFnStatics nonblockTU_fn_curlx_nonblock.body = [] := by cbv
  dsimp only at init
  rw [hglobs, initProg.initGlobs.eq_def] at init
  dsimp only [Curl.contractedFiles, nonblockTU, List.flatMap, List.map, List.flatten, List.filterMap,
    List.append, List.append_nil, List.nil_append] at init
  rw [initProg.initStatics.eq_def] at init
  dsimp only at init
  rw [hst] at init
  simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure,
    initProg.initStatics.eq_def, Option.some.injEq, Prod.mk.injEq] at init
  obtain ⟨_, _, rfl, rfl⟩ := init
  unfold allocChecked at he
  split at he <;> try contradiction
  next hsz =>
    split at he <;> try contradiction
    next hal =>
      split at he <;> try contradiction
      next hba =>
        simp only [Option.some.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        refine ⟨Mem.empty.nextBlock, 0, ⟨4, 4, .rw, .global, eb, (fun _ => .byte 0), hsz, hal, hba⟩,
          rfl, ?_, rfl, by simp [Mem.inBounds]⟩
        exact alloc_blocks_eq Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) hsz hal hba

private theorem nonblock_body (prog : Prog) (hf : prog.fns "fcntl" = none)
    (hp : prog.fnProtos "fcntl" = some (.int .i32, [.int .i32, .int .i32], true))
    (noEnum : enumConst? prog.tags "fcntl" = none)
    (symbol : (prog.fnStatics "curlx_nonblock" ++ prog.globalEnv).lookup "fcntl" = none)
    (sockfd nonblock : BitVec IntKind.i32.bits) :
    vcFn prog strict (curlSpecs prog hf) nonblockTU_fn_curlx_nonblock
      (annotateCStmt {} nonblockTU_fn_curlx_nonblock.body)
      (fun m os args => args = [.int .i32 sockfd, .int .i32 nonblock] ∧ ErrnoWritable m os)
      (fun m os _ rv m' os' => ValHasCTy (.int .i32) rv ∧ ErrnoOnlyRel m os m' os') := by
  intro m os args _ _ ha
  obtain ⟨rfl, herr⟩ := ha
  dsimp only [nonblockTU_fn_curlx_nonblock, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons,
    List.length_nil, List.contains, List.elem, List.any, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [symbol, noEnum, hp, Option.map_some, curlSpecs, fcntlWritableSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  refine ⟨(by simp [sizeofTy, ptrDiffLimit]; decide), (by simp [alignofTy]; decide),
    ⟨herr, _, _, _, rfl⟩, ?_⟩
  intro rv1 m1 os1 hpost1
  have hrel1 := errnoOnlyRel_of_post herr hpost1.1
  obtain ⟨r1, rfl⟩ := hpost1.2
  vc_unfold
  vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩
  vc_unfold
  vc_unfold
  intro bv' _
  constructor
  · intro _
    exact ⟨⟨by decide, by decide⟩, ⟨_, rfl⟩, hrel1⟩
  · intro _
    constructor
    · intro _
      exact ⟨⟨_, rfl⟩, hrel1⟩
    · intro _
      vc_unfold
      constructor
      · intro _
        vc_unfold
        vc_unfold
        simp only [vcDiscardAssignStepCont, assignOpToBin?]
        refine ⟨trivial, ?_⟩
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        intro bv2 _
        vc_unfold
        vc_unfold
        simp only [symbol, noEnum, hp, Option.map_some, curlSpecs, fcntlWritableSpec, CallSpec.of_ext]
        vc_unfold
        vc_unfold
        refine ⟨⟨hrel1.2.2, _, _, _, rfl⟩, ?_⟩
        intro rv2 m2 os2 hpost2
        obtain ⟨r2, rfl⟩ := hpost2.2
        vc_unfold
        exact ⟨⟨_, rfl⟩, errnoOnlyRel_trans hrel1 (errnoOnlyRel_of_post hrel1.2.2 hpost2.1)⟩
      · intro _
        vc_unfold
        vc_unfold
        simp only [vcDiscardAssignStepCont, assignOpToBin?]
        refine ⟨trivial, ?_⟩
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        intro bv2 _
        vc_unfold
        vc_unfold
        simp only [symbol, noEnum, hp, Option.map_some, curlSpecs, fcntlWritableSpec, CallSpec.of_ext]
        vc_unfold
        vc_unfold
        refine ⟨⟨hrel1.2.2, _, _, _, rfl⟩, ?_⟩
        intro rv2 m2 os2 hpost2
        obtain ⟨r2, rfl⟩ := hpost2.2
        vc_unfold
        exact ⟨⟨_, rfl⟩, errnoOnlyRel_trans hrel1 (errnoOnlyRel_of_post hrel1.2.2 hpost2.1)⟩

theorem safety : Goal.safety := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, by first | rfl | cbv⟩, ?_⟩
  intro gb sb str eb prog env m0 os0 init
  refine ⟨initProg_errnoWritable init, ?_⟩
  have link := initProg_progOfTUs init
  have hf : prog.fns "fcntl" = none := by rw [link.2.1]; rfl
  have symbol : (prog.fnStatics "curlx_nonblock" ++ prog.globalEnv).lookup "fcntl" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  intro c hc
  have contracts : Curl.allContracts = [curlx_nonblock_contract] := rfl
  rw [contracts, List.mem_singleton] at hc
  subst c
  intro m os args herr len typed _
  have h2 : args.length = 2 := len
  obtain ⟨v0, v1, rfl⟩ : ∃ a b, args = [a, b] := by
    cases args with
    | nil => simp at h2
    | cons a tl =>
      cases tl with
      | nil => simp at h2
      | cons b tl2 =>
        cases tl2 with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => simp at h2
  have hv0 : ValHasCTy (.typedef "curl_socket_t" (.int .i32)) v0 :=
    typed _ _ (List.Mem.head _)
  have hv1 : ValHasCTy (.int .i32) v1 :=
    typed _ _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨sockfd, rfl⟩ := hv0
  obtain ⟨nonblock, rfl⟩ := hv1
  have fn : prog.fns "curlx_nonblock" = some nonblockTU_fn_curlx_nonblock := by
    rw [link.2.1]; rfl
  have sig : prog.fnProtos "curlx_nonblock" = some (nonblockTU_fn_curlx_nonblock.retTy,
      nonblockTU_fn_curlx_nonblock.params.map (·.ty), false) := by
    rw [link.2.2.1]; rfl
  have call : ∃ s, callState prog env m os "curlx_nonblock"
      [.int .i32 sockfd, .int .i32 nonblock] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have wp := WPTerm.callState_of_vcFn (fn := nonblockTU_fn_curlx_nonblock)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"sockfd", .typedef "curl_socket_t" (.int .i32)⟩, ⟨"nonblock", .int .i32⟩] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · rw [List.mem_singleton] at hp'; subst p; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
    (fun _ _ _ _ _ _ _ _ same h =>
      ⟨h.1, h.2.1, fun x hx => (same x).trans (h.2.2.1 x hx),
        errnoWritable_of_blocks_eq (same _) h.2.2.2⟩)
    (nonblock_body prog hf (by rw [link.2.2.1]; rfl) (by rw [link.1]; cbv) symbol sockfd nonblock)
    rfl (fun pv hp => by
      change pv ∈ [(⟨"sockfd", .typedef "curl_socket_t" (.int .i32)⟩, .int .i32 sockfd),
                   (⟨"nonblock", .int .i32⟩, .int .i32 nonblock)] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨sockfd, rfl⟩
      · rw [List.mem_singleton] at hp'; subst pv; exact ⟨nonblock, rfl⟩)
    ⟨rfl, herr⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨⟨r, rfl⟩, hrel⟩ := wp.post hr
  refine ⟨⟨r, rfl⟩, ?_, hrel.2.2, ⟨hrel.1 ▸ rfl, fun h => hrel.1 ▸ h, fun b hb => Or.inl (hrel.1 ▸ hb)⟩,
    errnoOnlyRel_frame hrel⟩
  exact trivial

end Curl.Proof
