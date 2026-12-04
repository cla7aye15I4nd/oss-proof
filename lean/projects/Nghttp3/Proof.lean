import Nghttp3.Proof.Errors
import Nghttp3.Proof.PoolAlignment
import Nghttp3.Proof.Vector
import Nghttp3.Proof.Mem
import Nghttp3.Proof.Buf
import Nghttp3.Proof.Range
import Nghttp3.Proof.Opl
import Nghttp3.Proof.Str
import Nghttp3.Proof.CheckAuthority
import Nghttp3.Proof.Conv
import Nghttp3.Proof.Settings
import Nghttp3.Proof.RingbufAlloc
import Nghttp3.Proof.Callbacks
import Nghttp3.Proof.Ratelim
import Nghttp3.Proof.Rcbuf
import Nghttp3.Proof.Http
import Nghttp3.Proof.Idtr
import Nghttp3.Proof.Objalloc
import Nghttp3.Proof.PqOps
import Nghttp3.Proof.Map
import Nghttp3.Proof.Ksl
import Nghttp3.Proof.Gaptr
import Nghttp3.Proof.Tnode
import Nghttp3.Proof.StreamHelpers
import Nghttp3.Proof.Qpack
import Nghttp3.Proof.StructReturn
import Nghttp3.Proof.Frame
import VCGen.AutoCore
import Nghttp3.Proof.Inferred

namespace Nghttp3.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp3.Spec Nghttp3.Version Nghttp3.Debug

private def answer (n : BitVec IntKind.i32.bits) : Val :=
  if n.toInt > 0x01135a then .null else .ptr 1 0

private theorem body (prog : Prog) (n : BitVec IntKind.i32.bits)
    (lookup : (prog.fnStatics "nghttp3_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_nghttp3_version
      (annotateCStmt {} versionTU_fn_nghttp3_version.body)
      (fun _ _ args => args = [.int .i32 n])
      (fun m _ _ rv m' _ => rv = answer n ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [versionTU_fn_nghttp3_version, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [lookup]
  rw [show (BitVec.ofInt IntKind.i32.bits 70490).toInt = (70490 : Int) from rfl]
  by_cases h : n.toInt > 70490 <;> simp_all [answer, IntKind.bits]
  change (.ptr 1 0 : Val) = if 70490 < n.toInt then .null else .ptr 1 0
  exact (ite_eq_right (Int.not_lt.mpr h)).symm

private theorem debug_body (prog : Prog) (arg : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) debugTU_fn_nghttp3_set_debug_vprintf_callback
      (annotateCStmt {} debugTU_fn_nghttp3_set_debug_vprintf_callback.body)
      (fun _ _ args => args = [arg])
      (fun m _ _ rv m' _ => rv = .void ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args typed _ hargs
  subst args
  have harg := typed _ (List.Mem.head (as := []))
  change arg = .null ∨ ∃ sym, arg = .fnPtr sym at harg
  have definedArg : arg ≠ .undef := by
    rcases harg with h | ⟨sym, h⟩ <;> subst arg <;> intro h <;> cases h
  dsimp only [debugTU_fn_nghttp3_set_debug_vprintf_callback, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  exact ⟨definedArg, fun _ => rfl⟩

private theorem readField_eq_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st fld : String}
    (heq : ∀ b, m2.blocks b = m1.blocks b) :
    readField? tags m2 p st fld = readField? tags m1 p st fld := by
  unfold readField?
  cases p with
  | ptr b off =>
    simp only [bind, Option.bind]
    cases fieldLayout? tags (.structTy st) fld with
    | none => rfl
    | some fl =>
      dsimp only
      unfold readVal
      cases fl.2.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]
  | _ => rfl

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os args hlen hty hpre
  have groups : c ∈ [nghttp3_version_contract, nghttp3_set_debug_vprintf_callback_contract] ∨
      c ∈ Nghttp3.Err.errTUContracts ∨ c ∈ Nghttp3.Vec.vecTUContracts ∨
      c ∈ Nghttp3.Mem.memTUContracts ∨ c ∈ Nghttp3.Buf.bufTUContracts ∨
      c ∈ Nghttp3.Range.rangeTUContracts ∨ c ∈ Nghttp3.Opl.oplTUContracts ∨
      c ∈ Nghttp3.Str.strTUContracts ∨ c ∈ Nghttp3.Conv.convTUContracts ∨
      c ∈ Nghttp3.Lib.Settings.settingsTUContracts ∨
      c ∈ Nghttp3.Lib.Callbacks.callbacksTUContracts ∨
      c ∈ Nghttp3.Lib.Ratelim.ratelimTUContracts ∨
      c ∈ Nghttp3.Lib.Rcbuf.rcbufTUContracts ∨ c ∈ Nghttp3.Lib.Http.httpTUContracts := by
    change c ∈ [nghttp3_version_contract, nghttp3_set_debug_vprintf_callback_contract] ++
      (Nghttp3.Err.errTUContracts ++ (Nghttp3.Vec.vecTUContracts ++
        (Nghttp3.Mem.memTUContracts ++ (Nghttp3.Buf.bufTUContracts ++
          (Nghttp3.Range.rangeTUContracts ++ (Nghttp3.Opl.oplTUContracts ++
            (Nghttp3.Str.strTUContracts ++ (Nghttp3.Conv.convTUContracts ++
              (Nghttp3.Lib.Settings.settingsTUContracts ++
                (Nghttp3.Lib.Callbacks.callbacksTUContracts ++
                  (Nghttp3.Lib.Ratelim.ratelimTUContracts ++
                    (Nghttp3.Lib.Rcbuf.rcbufTUContracts ++ Nghttp3.Lib.Http.httpTUContracts)))))))))))) at hc
    simp only [List.mem_append] at hc
    exact hc
  rcases groups with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      obtain ⟨n, rfl⟩ := hty (.int .i32) arg (List.Mem.head (as := []))
      obtain ⟨hf, hp, lookup, info⟩ := init_facts hi
      have hc : ∃ s, callState prog env m os "nghttp3_version" [.int .i32 n] = some s := by
        unfold callState
        rw [hp]
        exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hc
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_nghttp3_version) hf hp rfl
        (erase_annotateCStmt {} _) (fun p h => by
          change p ∈ [⟨"least_version", .int .i32⟩] at h
          rw [List.mem_singleton] at h
          subst p
          rfl)
        (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
          rw [h.1]
          unfold answer
          split
          · exact Or.inl rfl
          · exact Or.inr ⟨_, _, rfl⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (body prog n lookup) (by rfl) (fun pv h => by
          change pv ∈ [(⟨"least_version", .int .i32⟩, .int .i32 n)] at h
          rw [List.mem_singleton] at h
          subst pv
          exact ⟨n, rfl⟩) rfl hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, unchanged⟩ := wp.post hr
      have kept' : GlobalsKept os0.errnoBlk m0 m' :=
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)
      refine ⟨fun _ => ?_, ?_, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b), kept'⟩
      · unfold answer
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨1, versionTy, lookup, rfl⟩
      · unfold answer
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨_, _, rfl⟩
      change VersionResult prog.tags m' (Int32.ofBitVec n) (answer n)
      unfold VersionResult answer
      change (if n.toInt > 70490 then _ else _)
      split <;> rename_i h
      · simp
      · simpa [h] using info m' kept'
    · obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      obtain ⟨hf, hp⟩ := debug_link hi
      let fn := debugTU_fn_nghttp3_set_debug_vprintf_callback
      have ht := hty _ _ (List.Mem.head (as := []))
      have hcall : ∃ s, callState prog env m os "nghttp3_set_debug_vprintf_callback" [arg] = some s := by
        unfold callState
        rw [hp]
        exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hf hp rfl (erase_annotateCStmt {} _)
        (fun p h => by rw [show fn.params = [_] from rfl, List.mem_singleton] at h; subst p; rfl)
        (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (debug_body prog _) (by rfl)
        (fun pv h => by rw [show fn.params.zip _ = [_] from rfl, List.mem_singleton] at h; subst pv; exact ht)
        rfl hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, unchanged⟩ := wp.post hr
      have distinct : nghttp3_set_debug_vprintf_callback_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, rfl, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b),
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
      exact hpre
  · obtain ⟨params, distinct⟩ := error_params c hc
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (by simpa [params] using hlen)
    obtain ⟨x, rfl⟩ := hty (.int .i32) arg (by rw [params]; exact List.Mem.head (as := []))
    obtain ⟨s, hs, wp⟩ := error_calls hi (LibGlobals os0.errnoBlk m0) c hc m os x
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨typed, post, preserved⟩ := wp.post hr
    refine ⟨fun eq => (distinct eq).elim, typed, post, preserved.mono (fun _ h => False.elim h), ?_⟩
    intro b blk hb hne hk
    have prior := kept b blk hb hne hk
    exact (preserved.1 b (by simp [prior]) (by intro h; exact h)).trans prior
  · exact Vector.vec_calls hi hc kept hlen hty hpre
  · change c ∈ [Nghttp3.Mem.nghttp3_mem_default_contract, Nghttp3.Mem.nghttp3_mem_free_contract] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases args with _ | _ <;> try cases hlen
      obtain ⟨hf, hp, lookup, info⟩ := mem_init_facts hi
      let fn := Nghttp3.Mem.memTU_fn_nghttp3_mem_default
      have hcall : ∃ s, callState prog env m os "nghttp3_mem_default" [] = some s := by
        unfold callState
        rw [hp]
        exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hf hp rfl (erase_annotateCStmt {} _)
        (fun _ h => nomatch h)
        (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => Or.inr ⟨3, 0, h.1⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (Mem.default_body prog lookup) rfl
        (fun _ h => nomatch h)
        rfl hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, unchanged⟩ := wp.post hr
      have kept' : GlobalsKept os0.errnoBlk m0 m' :=
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)
      have distinct : Nghttp3.Mem.nghttp3_mem_default_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, Or.inr ⟨3, 0, rfl⟩, info m' kept',
        FramePreserved.of_unchanged (fun b _ => unchanged b), kept'⟩
    · exact Buf.mem_free_calls hi kept hlen hty hpre
  · change c ∈ [Nghttp3.Buf.nghttp3_buf_init_contract, Nghttp3.Buf.nghttp3_buf_free_contract,
      Nghttp3.Buf.nghttp3_buf_left_contract, Nghttp3.Buf.nghttp3_buf_len_contract,
      Nghttp3.Buf.nghttp3_buf_cap_contract, Nghttp3.Buf.nghttp3_buf_offset_contract,
      Nghttp3.Buf.nghttp3_buf_reset_contract] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨⟨hfInit, hpInit, hfFree, hpFree, hfLeft, hpLeft, hfLen, hpLen, hfReset, hpReset,
        hfMF, hpMF, hfDF, _, hfLibcFree, hpLibcFree⟩,
      ⟨hlInit, hlFree, hlMF, hlLibcFree, henum⟩,
      ⟨hszBuf, halBuf, hszU8, hB, hE, hP, hL, hUD, hMFree⟩,
      ⟨hSent, hUniq⟩⟩ := buf_init_facts hi
    obtain ⟨_, ⟨hfCap, hpCap, hfOff, hpOff, _, _, _, _, _, _, _⟩, _⟩ := wave6_protos hi
    obtain ⟨hMM, hMC, hMR, h4Own⟩ := mem_fn_layouts hi
    have kept_of_frame : ∀ {m' : Mem} {p : Val},
        DisjointFrom p (LibGlobals os0.errnoBlk m0) →
        FramePreserved m m' (writes [p]) → GlobalsKept os0.errnoBlk m0 m' := by
      intro m' p hdisj hfr b blk hb0 hne hgk
      have hnot : ¬ writes [p] b := by
        rintro ⟨q, hq, hpb⟩
        rw [List.mem_singleton] at hq; subst hq
        exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
      have hpres := kept b blk hb0 hne hgk
      exact (hfr.1 b (by simp [hpres]) hnot).trans hpres
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- nghttp3_buf_init
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_init
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_init" [buf] = some s := by
        unfold callState; rw [hpInit]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfInit hpInit rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
        (fun _ _ _ _ _ _ _ _ heq h =>
          ⟨h.1,
           by rw [readField_eq_of_blocks_eq heq]; exact h.2.1,
           by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.1,
           by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.2.1,
           by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.2.2.1,
           FramePreserved.of_blocks_eq heq h.2.2.2.2.2⟩)
        (Buf.init_body prog (LibGlobals os0.errnoBlk m0) buf hlInit hszBuf halBuf hB hE hP hL) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, hrB, hrE, hrP, hrL, hfr⟩ := wp.post hr
      have kept' := kept_of_frame hpre.2 hfr
      have distinct : Nghttp3.Buf.nghttp3_buf_init_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, rfl, ⟨.ptr 4 0, hSent m' kept', hrB, hrE, hrP, hrL⟩, hfr, kept'⟩
    · -- nghttp3_buf_free
      rcases args with _ | ⟨buf, _ | ⟨mem, _ | _⟩⟩ <;> try cases hlen
      have hbuf_ty := hty _ _ (List.Mem.head _)
      have hmem_ty := hty _ _ (List.Mem.tail _ (List.Mem.head _))
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_free
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_free" [buf, mem] = some s := by
        unfold callState; rw [hpFree]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfFree hpFree rfl (erase_annotateCStmt {} _)
        (fun p hp => by
          change p ∈ [⟨"buf", _⟩, ⟨"mem", _⟩] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> rfl)
        (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
        (fun _ _ _ _ _ _ _ _ heq h =>
          ⟨h.1,
           fun p hp =>
             ⟨fun hs x => (heq x).trans ((h.2.1 p hp).1 hs x),
              fun b hb hns => (heq b).trans ((h.2.1 p hp).2 b hb hns)⟩,
           FramePreserved.of_blocks_eq heq h.2.2.1,
           fun b hown => (heq b).trans (h.2.2.2 b hown)⟩)
        (Buf.free_body prog (LibGlobals os0.errnoBlk m0) m buf mem hfMF hpMF hfDF hfLibcFree hpLibcFree
          hlFree hlMF hlLibcFree henum hB hUD hMM hMFree hMC hMR h4Own (fun p hs => hUniq m p kept hs)) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf), (⟨"mem", _⟩, mem)] at hpv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
          rcases hpv with rfl | rfl
          · exact valScalarTyped_of_valHasCTy rfl hbuf_ty
          · exact valScalarTyped_of_valHasCTy rfl hmem_ty)
        ⟨rfl, rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, hpost, hfr, hown_kept⟩ := wp.post hr
      have kept' : GlobalsKept os0.errnoBlk m0 m' := fun b blk hb0 hne hgk =>
        (hown_kept b ⟨blk, hb0, hne, hgk⟩).trans (kept b blk hb0 hne hgk)
      have distinct : Nghttp3.Buf.nghttp3_buf_free_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, rfl, hpost, hfr, kept'⟩
    · -- nghttp3_buf_left
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_left
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_left" [buf] = some s := by
        unfold callState; rw [hpLeft]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfLeft hpLeft rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (Buf.left_body prog buf hszU8 hE hL) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨⟨v, rfl, hpost⟩, unchanged⟩ := wp.post hr
      have distinct : Nghttp3.Buf.nghttp3_buf_left_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, ⟨v, rfl⟩, hpost,
        FramePreserved.of_unchanged (fun b _ => unchanged b),
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
    · -- nghttp3_buf_len
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_len
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_len" [buf] = some s := by
        unfold callState; rw [hpLen]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfLen hpLen rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (Buf.len_body prog buf hszU8 hP hL) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨⟨v, rfl, hpost⟩, unchanged⟩ := wp.post hr
      have distinct : Nghttp3.Buf.nghttp3_buf_len_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, ⟨v, rfl⟩, hpost,
        FramePreserved.of_unchanged (fun b _ => unchanged b),
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
    · -- nghttp3_buf_cap
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_cap
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_cap" [buf] = some s := by
        unfold callState; rw [hpCap]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfCap hpCap rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (Buf.cap_body prog buf hszU8 hB hE) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
      obtain ⟨⟨v, rfl, hpost⟩, unchanged⟩ := wp.post hr
      refine ⟨fun h => absurd h (by decide), ⟨v, rfl⟩, hpost,
        FramePreserved.of_unchanged (fun b _ => unchanged b),
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
    · -- nghttp3_buf_offset
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_offset
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_offset" [buf] = some s := by
        unfold callState; rw [hpOff]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfOff hpOff rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.1⟩⟩)
        (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
        (Buf.offset_body prog buf hszU8 hB hP) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
      obtain ⟨⟨v, rfl, hpost⟩, unchanged⟩ := wp.post hr
      refine ⟨fun h => absurd h (by decide), ⟨v, rfl⟩, hpost,
        FramePreserved.of_unchanged (fun b _ => unchanged b),
        fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
    · -- nghttp3_buf_reset
      obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
      have hbuf_ty := hty _ _ (List.Mem.head _)
      let fn := Nghttp3.Buf.bufTU_fn_nghttp3_buf_reset
      have hcall : ∃ s, callState prog env m os "nghttp3_buf_reset" [buf] = some s := by
        unfold callState; rw [hpReset]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have wp := WPTerm.callState_of_vcFn (fn := fn) hfReset hpReset rfl (erase_annotateCStmt {} _)
        (fun p hp => by change p ∈ [⟨"buf", _⟩] at hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
        (fun _ _ _ _ _ _ _ _ heq h =>
          ⟨h.1,
           by
             rcases h.2.1 with ⟨p, h0, h1, h2, h3, h4⟩
             exact ⟨p, h0, by rw [readField_eq_of_blocks_eq heq]; exact h1,
               by rw [readField_eq_of_blocks_eq heq]; exact h2,
               by rw [readField_eq_of_blocks_eq heq]; exact h3,
               by rw [readField_eq_of_blocks_eq heq]; exact h4⟩,
           FramePreserved.of_blocks_eq heq h.2.2⟩)
        (Buf.reset_body prog (LibGlobals os0.errnoBlk m0) buf hszBuf halBuf hB hE hP hL) rfl
        (fun pv hpv => by
          change pv ∈ [(⟨"buf", _⟩, buf)] at hpv; rw [List.mem_singleton] at hpv; subst hpv
          exact valScalarTyped_of_valHasCTy rfl hbuf_ty)
        ⟨rfl, hpre⟩ hcall
      refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, hpost, hfr⟩ := wp.post hr
      have kept' := kept_of_frame hpre.1.2 hfr
      have distinct : Nghttp3.Buf.nghttp3_buf_reset_contract.fnName ≠ "nghttp3_version" := by decide
      refine ⟨fun h => (distinct h).elim, rfl, hpost, hfr, kept'⟩
  · exact Range.range_calls hi hc kept hlen hty hpre
  · exact Opl.opl_calls hi hc kept hlen hty hpre
  · exact Str.str_calls hi hc kept hlen hty hpre
  · exact Conv.conv_calls hi c hc m kept os args hlen hty hpre
  · exact Settings.settings_calls hi hc kept hlen hty hpre
  · exact Callbacks.callbacks_calls hi hc kept hlen hty hpre
  · exact Ratelim.ratelim_calls hi hc kept hlen hty hpre
  · exact Rcbuf.rcbuf_calls hi hc kept hlen hty hpre
  · exact Http.http_calls hi hc kept hlen hty hpre

end Nghttp3.Proof
