import Libssh2.Proof.Common
import Libssh2.Proof.Init

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace Libssh2.Proof.Session

open C99 Machine C99.Sem C99.Spec C99.Logic C99.Proof SepLogic.PCM
open Libssh2.Spec Libssh2.Proof Libssh2.Proof.PCM Libssh2.Proof.Common Libssh2.Proof.LoopFreeTerm

/-! ## 1. Function & Prototype Lookups in `baseProg` -/

private abbrev i64Ty : CTy := .typedef "libssh2_int64_t" (.typedef "long long" (.int .i64))
private abbrev sessPtrTy : CTy := .ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))

private theorem fn_abstract : baseProg.fns "libssh2_session_abstract" = some Session.sourceTU_fn_libssh2_session_abstract := by cbv
private theorem proto_abstract : baseProg.fnProtos "libssh2_session_abstract" =
    some (Session.sourceTU_fn_libssh2_session_abstract.retTy, Session.sourceTU_fn_libssh2_session_abstract.params.map (·.ty), false) := by cbv

private theorem fn_last_errno : baseProg.fns "libssh2_session_last_errno" = some Session.sourceTU_fn_libssh2_session_last_errno := by cbv
private theorem proto_last_errno : baseProg.fnProtos "libssh2_session_last_errno" =
    some (Session.sourceTU_fn_libssh2_session_last_errno.retTy, Session.sourceTU_fn_libssh2_session_last_errno.params.map (·.ty), false) := by cbv

private theorem fn_flag : baseProg.fns "libssh2_session_flag" = some Session.sourceTU_fn_libssh2_session_flag := by cbv
private theorem proto_flag : baseProg.fnProtos "libssh2_session_flag" =
    some (Session.sourceTU_fn_libssh2_session_flag.retTy, Session.sourceTU_fn_libssh2_session_flag.params.map (·.ty), false) := by cbv

private theorem fn_set_block_int : baseProg.fns "ssh2_session_set_blocking" = some Session.sourceTU_fn_ssh2_session_set_blocking := by cbv
private theorem proto_set_block_int : baseProg.fnProtos "ssh2_session_set_blocking" =
    some (Session.sourceTU_fn_ssh2_session_set_blocking.retTy, Session.sourceTU_fn_ssh2_session_set_blocking.params.map (·.ty), false) := by cbv

private theorem fn_set_block : baseProg.fns "libssh2_session_set_blocking" = some Session.sourceTU_fn_libssh2_session_set_blocking := by cbv
private theorem proto_set_block : baseProg.fnProtos "libssh2_session_set_blocking" =
    some (Session.sourceTU_fn_libssh2_session_set_blocking.retTy, Session.sourceTU_fn_libssh2_session_set_blocking.params.map (·.ty), false) := by cbv

private theorem fn_get_block : baseProg.fns "libssh2_session_get_blocking" = some Session.sourceTU_fn_libssh2_session_get_blocking := by cbv
private theorem proto_get_block : baseProg.fnProtos "libssh2_session_get_blocking" =
    some (Session.sourceTU_fn_libssh2_session_get_blocking.retTy, Session.sourceTU_fn_libssh2_session_get_blocking.params.map (·.ty), false) := by cbv

private theorem fn_set_timeout : baseProg.fns "libssh2_session_set_timeout" = some Session.sourceTU_fn_libssh2_session_set_timeout := by cbv
private theorem proto_set_timeout : baseProg.fnProtos "libssh2_session_set_timeout" =
    some (Session.sourceTU_fn_libssh2_session_set_timeout.retTy, Session.sourceTU_fn_libssh2_session_set_timeout.params.map (·.ty), false) := by cbv

private theorem fn_get_timeout : baseProg.fns "libssh2_session_get_timeout" = some Session.sourceTU_fn_libssh2_session_get_timeout := by cbv
private theorem proto_get_timeout : baseProg.fnProtos "libssh2_session_get_timeout" =
    some (Session.sourceTU_fn_libssh2_session_get_timeout.retTy, Session.sourceTU_fn_libssh2_session_get_timeout.params.map (·.ty), false) := by cbv

private theorem fn_get_read_timeout : baseProg.fns "libssh2_session_get_read_timeout" = some Session.sourceTU_fn_libssh2_session_get_read_timeout := by cbv
private theorem proto_get_read_timeout : baseProg.fnProtos "libssh2_session_get_read_timeout" =
    some (Session.sourceTU_fn_libssh2_session_get_read_timeout.retTy, Session.sourceTU_fn_libssh2_session_get_read_timeout.params.map (·.ty), false) := by cbv

private theorem fn_block_dir : baseProg.fns "libssh2_session_block_directions" = some Session.sourceTU_fn_libssh2_session_block_directions := by cbv
private theorem proto_block_dir : baseProg.fnProtos "libssh2_session_block_directions" =
    some (Session.sourceTU_fn_libssh2_session_block_directions.retTy, Session.sourceTU_fn_libssh2_session_block_directions.params.map (·.ty), false) := by cbv

private theorem fn_banner_get : baseProg.fns "libssh2_session_banner_get" = some Session.sourceTU_fn_libssh2_session_banner_get := by cbv
private theorem proto_banner_get : baseProg.fnProtos "libssh2_session_banner_get" =
    some (Session.sourceTU_fn_libssh2_session_banner_get.retTy, Session.sourceTU_fn_libssh2_session_banner_get.params.map (·.ty), false) := by cbv

private theorem fn_keepalive_cfg : baseProg.fns "libssh2_keepalive_config" = some Keepalive.sourceTU_fn_libssh2_keepalive_config := by cbv
private theorem proto_keepalive_cfg : baseProg.fnProtos "libssh2_keepalive_config" =
    some (Keepalive.sourceTU_fn_libssh2_keepalive_config.retTy, Keepalive.sourceTU_fn_libssh2_keepalive_config.params.map (·.ty), false) := by cbv

/-! ## 2. `SepLogic.PCM` Specs & `AutoPCM` Body Proofs -/

/-! ### 2.1 `libssh2_session_abstract` -/

private def sessAbstractSpec : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_abstract.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_abstract.retTy
  ghost := Option (BlockId × Nat)
  pre := fun g args =>
    match g with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝
  post := fun g _ rv =>
    match g with
    | none => ⌜rv = .null⌝
    | some (b, o) => ⌜rv = .ptr b (Int64.ofInt (o : Int))⌝

private theorem sess_abstract_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "abstract" = some (0, .ptr .void)) :
    PCMBodyValid prog cfg ext n "libssh2_session_abstract"
      Session.sourceTU_fn_libssh2_session_abstract sessAbstractSpec := by
  pcm_enter
  rcases _g with none | ⟨b, o⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl _hSt ?_)
    pcm_steps

/-! ### 2.2 `libssh2_session_last_errno` -/

private def sessLastErrnoSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_last_errno.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_last_errno.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 600 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 600) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 (BitVec.ofInt 32 (-39))⌝
    | some (b, o) => ⌜rv = .int .i32 g.2⌝ ∗
        PointsTo tags b (o + 600) Frac.half (.int .i32) (.int .i32 g.2)

private theorem sess_last_errno_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "err_code" = some (600, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_session_last_errno"
      Session.sourceTU_fn_libssh2_session_last_errno (sessLastErrnoSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 2.3 `libssh2_session_flag` -/

private def sessFlagSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_flag.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_flag.retTy
  ghost := Option (BlockId × Nat × Option (Fin 3)) × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (s?, fl, val) := g
    match s? with
    | none => ⌜args = [.null, .int .i32 fl, .int .i32 val]⌝
    | some (b, o, some ⟨0, _⟩) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 1#32, .int .i32 val] ∧ o + 132 < ptrDiffLimit⌝ ∗
      PointsToAny tags b (o + 132) (.int .i32)
    | some (b, o, some ⟨1, _⟩) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 2#32, .int .i32 val] ∧ o + 136 < ptrDiffLimit⌝ ∗
      PointsToAny tags b (o + 136) (.int .i32)
    | some (b, o, some ⟨2, _⟩) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 3#32, .int .i32 val] ∧ o + 140 < ptrDiffLimit⌝ ∗
      PointsToAny tags b (o + 140) (.int .i32)
    | some (b, o, none) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 fl, .int .i32 val] ∧
        fl.toInt ≠ 1 ∧ fl.toInt ≠ 2 ∧ fl.toInt ≠ 3⌝
  post := fun g _ rv =>
    let (s?, _, val) := g
    match s? with
    | none => ⌜rv = .int .i32 (BitVec.ofInt 32 (-39))⌝
    | some (b, o, some ⟨0, _⟩) => ⌜rv = .int .i32 0⌝ ∗ PointsToRW tags b (o + 132) (.int .i32) (.int .i32 val)
    | some (b, o, some ⟨1, _⟩) => ⌜rv = .int .i32 0⌝ ∗ PointsToRW tags b (o + 136) (.int .i32) (.int .i32 val)
    | some (b, o, some ⟨2, _⟩) => ⌜rv = .int .i32 0⌝ ∗ PointsToRW tags b (o + 140) (.int .i32) (.int .i32 val)
    | some (_, _, none) => ⌜rv = .int .i32 (BitVec.ofInt 32 (-34))⌝

private theorem findSwitchTarget_flag_default (v : Int) (h1 : v ≠ 1) (h2 : v ≠ 2) (h3 : v ≠ 3) :
    findSwitchTarget v (.block [
        .caseStmt 1 .nop,
        .expr (.assign .eq (.member (.arrow (.var "session") "flag") "sigpipe") (.var "value")), .breakStmt,
        .caseStmt 2 .nop,
        .expr (.assign .eq (.member (.arrow (.var "session") "flag") "compress") (.var "value")), .breakStmt,
        .caseStmt 3 .nop,
        .expr (.assign .eq (.member (.arrow (.var "session") "flag") "quote_paths") (.var "value")), .breakStmt,
        .defaultStmt .nop,
        .returnStmt (some (.paren (.unary .neg (.lit 34 .i32))))]) =
      some (.block [.nop, .returnStmt (some (.paren (.unary .neg (.lit 34 .i32))))]) := by
  have hb1 : ((1 : Int) == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
  have hb2 : ((2 : Int) == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm h2)
  have hb3 : ((3 : Int) == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm h3)
  unfold findSwitchTarget
  dsimp only [findSwitchStmt, findSwitchList]
  simp only [Bool.not_false, Bool.true_and, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte,
    Option.map, Option.orElse, Bool.not_true, Bool.false_and]

private theorem sess_flag_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflFlag : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "flag" = some (132, .structTy "flags"))
    (_hflSig : fieldLayout? prog.tags (.structTy "flags") "sigpipe" = some (0, .int .i32))
    (_hflCmp : fieldLayout? prog.tags (.structTy "flags") "compress" = some (4, .int .i32))
    (_hflQt : fieldLayout? prog.tags (.structTy "flags") "quote_paths" = some (8, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_session_flag"
      Session.sourceTU_fn_libssh2_session_flag (sessFlagSpec prog.tags) := by
  pcm_enter
  rename_i bSess bFlag _ _ _
  rcases _g with ⟨none | ⟨b, o, none | k⟩, fl, val⟩
  · have ⟨heq, hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left; clear _hSt
    injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
    injection h2' with _ h2''; injection h3' with _ h3''; subst h1 h2'' h3''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl _hSt ?_)
    pcm_steps
  · have ⟨⟨heq, hne1, hne2, hne3⟩, hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left; clear _hSt
    injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
    injection h2' with _ h2''; injection h3' with _ h3''
    have h2s := h2''.symm; have h3s := h3''.symm; subst h1 h2s h3s
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl _hSt ?_)
    refine WP.of_det rfl (WP.of_det rfl ?_)
    have _hStFl : PCMSt _m (StackSlot prog.tags bFlag (.int .i32) (.int .i32 fl) ∗
        (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags _b (.int .i32) (.int .i32 val) ∗ pemp)) _F :=
      _hSt.conseq (by pcm_cancel)
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl _hStFl fun _ => ?_
    refine WP.of_det (s' := .running (.stmt (.block [.nop, .returnStmt (some (.paren (.unary .neg (.lit 34 .i32))))]))
      _ _ _ _ (.switchCont _))
      (by
        unfold stepDet
        simp only [valAsInt?, IntKind.signed, IntKind.bits, ↓reduceIte, Option.bind, Option.map]
        rw [findSwitchTarget_flag_default _ hne1 hne2 hne3]) ?_
    pcm_steps
  · rcases k with ⟨_ | _ | _ | k, hk⟩
    · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
      injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
      injection h2' with _ h2''; injection h3' with _ h3''; subst h1 h2'' h3''
      have _hSt := hSt
      refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
      pcm_steps
      refine wp_member_lval _hflSig (by omega) ?_
      rw [show o + 132 + 0 = o + 132 by omega]
      pcm_steps
    · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
      injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
      injection h2' with _ h2''; injection h3' with _ h3''; subst h1 h2'' h3''
      have _hSt := hSt
      refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
      pcm_steps
      refine wp_member_lval _hflCmp (by omega) ?_
      rw [show o + 132 + 4 = o + 136 by omega]
      pcm_steps
    · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
      injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
      injection h2' with _ h2''; injection h3' with _ h3''; subst h1 h2'' h3''
      have _hSt := hSt
      refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
      pcm_steps
      refine wp_member_lval _hflQt (by omega) ?_
      rw [show o + 132 + 8 = o + 140 by omega]
      pcm_steps
    · omega

/-! ### 2.4 `ssh2_session_set_blocking` & 2.5 `libssh2_session_set_blocking` -/

private def sessSetBlockIntSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_ssh2_session_set_blocking.params.map (·.ty)
  retTy := Session.sourceTU_fn_ssh2_session_set_blocking.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (b, o, oldBl, newBl) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 newBl] ∧ o + 172 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 172) (.int .i32) (.int .i32 oldBl)
  post := fun g _ rv =>
    let (b, o, oldBl, newBl) := g
    ⌜rv = .int .i32 oldBl⌝ ∗
    PointsToRW tags b (o + 172) (.int .i32) (.int .i32 newBl)

private theorem sess_set_block_int_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32)) :
    PCMBodyValid prog cfg ext n "ssh2_session_set_blocking"
      Session.sourceTU_fn_ssh2_session_set_blocking (sessSetBlockIntSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, oldBl, newBl⟩
  have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
  injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
  have _hSt := hSt
  pcm_steps
  dsimp only [loopNext]
  refine WP.of_exprPure rfl ?_
  refine WP.of_det (s' := .running (.stmt .nop) _ _ _ _ _)
    (by unfold stepDet; simp [isTruthy, IntKind.bits]; repeat constructor) ?_
  pcm_steps

private def sessSetBlockSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_set_blocking.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_set_blocking.retTy
  ghost := Option (BlockId × Nat × BitVec 32) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null, .int .i32 g.2]⌝
    | some (b, o, oldBl) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 g.2] ∧ o + 172 < ptrDiffLimit⌝ ∗
      PointsToRW tags b (o + 172) (.int .i32) (.int .i32 oldBl)
  post := fun g _ _ =>
    match g.1 with
    | none => pemp
    | some (b, o, _) => PointsToRW tags b (o + 172) (.int .i32) (.int .i32 g.2)

private theorem sess_set_block_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hproto : prog.fnProtos "ssh2_session_set_blocking" =
      some (Session.sourceTU_fn_ssh2_session_set_blocking.retTy,
            Session.sourceTU_fn_ssh2_session_set_blocking.params.map (·.ty), false))
    (hlu : (prog.fnStatics "libssh2_session_set_blocking" ++ prog.globalEnv).lookup "ssh2_session_set_blocking" = none)
    (henum : enumConst? prog.tags "ssh2_session_set_blocking" = none)
    (hcallee : PCMFnValid prog cfg ext n "ssh2_session_set_blocking" (sessSetBlockIntSpec prog.tags)) :
    PCMBodyValid prog cfg ext n "libssh2_session_set_blocking"
      Session.sourceTU_fn_libssh2_session_set_blocking (sessSetBlockSpec prog.tags) := by
  pcm_enter
  rename_i bSess _hcan0
  rcases _g with ⟨none | ⟨b, o, oldBl⟩, newBl⟩
  · have ⟨heq, hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left; clear _hSt
    injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl _hSt ?_)
    pcm_steps
  · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
    injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
    have hfnLookup : stepExprPure prog cfg
        (("blocking", _b, .int .i32) :: ("session", bSess, sessPtrTy) ::
          (prog.fnStatics "libssh2_session_set_blocking" ++ prog.globalEnv)) _m []
        (.eval .rval (.var "ssh2_session_set_blocking")
          [.callFnF [.var "session", .var "blocking"], .castF .void]) =
        some (.ret (.rval (.fnPtr "ssh2_session_set_blocking")
          (.fnPtr (Session.sourceTU_fn_ssh2_session_set_blocking.retTy)
                  (Session.sourceTU_fn_ssh2_session_set_blocking.params.map (·.ty)) false))
          [.callFnF [.var "session", .var "blocking"], .castF .void], _m, []) := by
      unfold stepExprPure
      simp [List.lookup, hlu, henum, hproto]
    refine WP.of_exprPure hfnLookup ?_
    refine WP.of_exprPure rfl ?_
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
    refine WP.of_exprPure rfl ?_
    have _hStBlk : PCMSt _m (StackSlot prog.tags _b (.int .i32) (.int .i32 _bv) ∗
        (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsToRW prog.tags b (o + 172) (.int .i32) (.int .i32 oldBl))) _F :=
      _hSt.conseq (by pcm_cancel)
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl _hStBlk fun _ => ?_
    have hco : coerceCallArgs _m (sessSetBlockIntSpec prog.tags).paramTys false
        [(.ptr b (Int64.ofInt (o : Int)), sessPtrTy.decay), (.int .i32 _bv, (CTy.int .i32).decay)] =
        some [.ptr b (Int64.ofInt (o : Int)), .int .i32 _bv] := by
      unfold coerceCallArgs
      have hc1 : castVal _m sessPtrTy (.ptr b (Int64.ofInt (o : Int))) = some (.ptr b (Int64.ofInt (o : Int))) :=
        castVal_ptr_self (ty := sessPtrTy) (el := .typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))
          rfl (Or.inr ⟨b, Int64.ofInt (o : Int), rfl⟩)
      have hc2 : castVal _m (.int .i32) (.int .i32 _bv) = some (.int .i32 _bv) :=
        Common.castVal_int_self (k := .i32) rfl
      simp [sessSetBlockIntSpec, Session.sourceTU_fn_ssh2_session_set_blocking, hc1, hc2]
    have hcallPre : PCMSt _m ((sessSetBlockIntSpec prog.tags).pre (b, o, oldBl, _bv)
          [.ptr b (Int64.ofInt (o : Int)), .int .i32 _bv] ∗
        (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags _b (.int .i32) (.int .i32 _bv))) _F := by
      have h1 : PCMSt _m (PointsToRW prog.tags b (o + 172) (.int .i32) (.int .i32 oldBl) ∗
          (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags _b (.int .i32) (.int .i32 _bv))) _F :=
        _hSt.conseq (by pcm_cancel)
      exact h1.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, _hlim⟩ (Entails.refl _)))
    refine WP.call_args_pcm (S := sessSetBlockIntSpec prog.tags) (b, o, oldBl, _bv)
      hcallee rfl hco hcallPre trivial fun rv _m1 _os1 _hSt1 _ => ?_
    have ⟨rfl, _hSt1'⟩ := (_hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
    refine WP.of_exprPure rfl ?_
    refine WP.discard_pcm ?_
    have _hSt : PCMSt _m1 (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags _b (.int .i32) (.int .i32 _bv) ∗
        PointsToRW prog.tags b (o + 172) (.int .i32) (.int .i32 _bv)) _F :=
      _hSt1'.conseq (by pcm_cancel)
    pcm_steps

/-! ### 2.6 `libssh2_session_get_blocking` -/

private def sessGetBlockSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_get_blocking.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_get_blocking.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 172 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 172) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 0⌝
    | some (b, o) => ⌜rv = .int .i32 g.2⌝ ∗
        PointsTo tags b (o + 172) Frac.half (.int .i32) (.int .i32 g.2)

private theorem sess_get_block_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_session_get_blocking"
      Session.sourceTU_fn_libssh2_session_get_blocking (sessGetBlockSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 2.7 `libssh2_session_set_timeout` -/

private def sessSetTimeoutSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_set_timeout.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_set_timeout.retTy
  ghost := Option (BlockId × Nat) × BitVec 64
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null, .int .i64 g.2]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i64 g.2] ∧ o + 176 < ptrDiffLimit⌝ ∗
        PointsToAny tags b (o + 176) (.int .i64)
  post := fun g _ _ =>
    match g.1 with
    | none => pemp
    | some (b, o) => PointsToRW tags b (o + 176) (.int .i64) (.int .i64 g.2)

private theorem sess_set_timeout_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, .int .i64)) :
    PCMBodyValid prog cfg ext n "libssh2_session_set_timeout"
      Session.sourceTU_fn_libssh2_session_set_timeout (sessSetTimeoutSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, t⟩
  · have ⟨heq, hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left; clear _hSt
    injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl _hSt ?_)
    pcm_steps
  · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
    injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 2.8 `libssh2_session_get_timeout` -/

private def sessGetTimeoutSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_get_timeout.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_get_timeout.retTy
  ghost := Option (BlockId × Nat) × BitVec 64
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 176 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 176) Frac.half (.int .i64) (.int .i64 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i64 0⌝
    | some (b, o) => ⌜rv = .int .i64 g.2⌝ ∗
        PointsTo tags b (o + 176) Frac.half (.int .i64) (.int .i64 g.2)

private theorem sess_get_timeout_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, .int .i64)) :
    PCMBodyValid prog cfg ext n "libssh2_session_get_timeout"
      Session.sourceTU_fn_libssh2_session_get_timeout (sessGetTimeoutSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 2.9 `libssh2_session_get_read_timeout` -/

private def sessGetReadTimeoutSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_get_read_timeout.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_get_read_timeout.retTy
  ghost := Option (BlockId × Nat) × BitVec 64
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 82936 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 82936) Frac.half i64Ty (.int .i64 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i64 0⌝
    | some (b, o) => ⌜rv = .int .i64 (BitVec.ofInt 64 (g.2.toInt.tdiv 1000000))⌝ ∗
        PointsTo tags b (o + 82936) Frac.half i64Ty (.int .i64 g.2)

private theorem tdiv_1000000_inRange (v : BitVec 64) :
    IntKind.i64.inRange (Int.tdiv v.toInt 1000000) = true := by
  have hlo : -(2 ^ 63 : Int) ≤ v.toInt := by have := v.le_toInt; omega
  have hhi : v.toInt < (2 ^ 63 : Int) := by have := v.toInt_lt; omega
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.signed IntKind.bits
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  have hd_le : Int.tdiv v.toInt 1000000 ≤ (2 ^ 63 : Int) - 1 := by
    by_cases h0 : 0 ≤ v.toInt
    · rw [Int.tdiv_eq_ediv_of_nonneg h0]; omega
    · have h1 : 0 ≤ Int.tdiv (-v.toInt) 1000000 := Int.tdiv_nonneg (by omega) (by omega)
      rw [Int.neg_tdiv] at h1; omega
  have hd_ge : -(2 ^ 63 : Int) ≤ Int.tdiv v.toInt 1000000 := by
    by_cases h0 : 0 ≤ v.toInt
    · have : 0 ≤ Int.tdiv v.toInt 1000000 := Int.tdiv_nonneg h0 (by omega)
      omega
    · have h1 : Int.tdiv (-v.toInt) 1000000 ≤ (2 ^ 63 : Int) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      rw [Int.neg_tdiv] at h1; omega
  exact ⟨hd_ge, hd_le⟩

private theorem sess_get_read_timeout_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "packet_read_timeout" = some (82936, i64Ty)) :
    PCMBodyValid prog cfg ext n "libssh2_session_get_read_timeout"
      Session.sourceTU_fn_libssh2_session_get_read_timeout (sessGetReadTimeoutSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))))
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
    have _hStPt : PCMSt _m (PointsTo prog.tags b (o + 82936) Frac.half i64Ty (.int .i64 v) ∗
        (StackSlot prog.tags _b sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F :=
      _hSt.conseq (by pcm_cancel)
    refine WP.arrow_read_pointsTo rfl _hfl (by omega) rfl rfl rfl _hStPt fun _ => ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
    have hdiv : applyBinary cfg prog.tags _m .div (.int .i64 v) i64Ty.decay
        (ofIntCast .i32 1000000) (.int .i32) =
        some (.int .i64 (BitVec.ofInt 64 (Int.tdiv v.toInt 1000000)), .int .i64) := by
      unfold applyBinary evalIntBinary
      have hua : IntKind.i64.usualArith .i32 = .i64 := rfl
      have hr := tdiv_1000000_inRange v
      have h1m : (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt = 1000000 := by decide
      simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, valAsInt?, bind, Option.bind, pure, Pure.pure]
      rw [hua]
      simp only [IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, h1m,
        beq_iff_eq, show (1000000 : Int) ≠ 0 by omega, ofIntExact, hr, ↓reduceIte]
    refine WP.of_exprPure (es' := .ret (.rval (.int .i64 (BitVec.ofInt 64 (Int.tdiv v.toInt 1000000))) (.int .i64))
      [.castF (.int .i64)]) (m' := _m) (mods' := []) (by simp [stepExprPure, hdiv]) ?_
    pcm_steps

/-! ### 2.10 `libssh2_session_block_directions` -/

private def sessBlockDirSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_block_directions.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_block_directions.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 584 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 584) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 0⌝
    | some (b, o) => ⌜rv = .int .i32 g.2⌝ ∗
        PointsTo tags b (o + 584) Frac.half (.int .i32) (.int .i32 g.2)

private theorem sess_block_dir_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "socket_block_directions" = some (584, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_session_block_directions"
      Session.sourceTU_fn_libssh2_session_block_directions (sessBlockDirSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 2.11 `libssh2_session_banner_get` -/

private def sessBannerSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Session.sourceTU_fn_libssh2_session_banner_get.params.map (·.ty)
  retTy := Session.sourceTU_fn_libssh2_session_banner_get.retTy
  ghost := Option (BlockId × Nat) × Option (BlockId × Int64)
  pre := fun g args =>
    let bv : Val := match g.2 with | none => .null | some (pb, po) => .ptr pb po
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 296 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 296) Frac.half (.ptr (.int .i8)) bv
  post := fun g _ rv =>
    let bv : Val := match g.2 with | none => .null | some (pb, po) => .ptr pb po
    match g.1 with
    | none => ⌜rv = .null⌝
    | some (b, o) => ⌜rv = bv⌝ ∗
        PointsTo tags b (o + 296) Frac.half (.ptr (.int .i8)) bv

private theorem sess_banner_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflRem : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "remote" = some (296, .structTy "endpoint_data"))
    (_hflBan : fieldLayout? prog.tags (.structTy "endpoint_data") "banner" = some (0, .ptr (.int .i8))) :
    PCMBodyValid prog cfg ext n "libssh2_session_banner_get"
      Session.sourceTU_fn_libssh2_session_banner_get (sessBannerSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, none | ⟨pb, po⟩⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
    refine WP.arrow_lval rfl _hflRem (by omega) ?_
    have _hStBan : PCMSt _m (PointsTo prog.tags b ((o + 296) + 0) Frac.half (.ptr (.int .i8)) .null ∗
        (StackSlot prog.tags _b sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F := by
      rw [Nat.add_zero]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflBan (by omega) rfl rfl rfl _hStBan fun _ => ?_
    refine WP.of_exprPure (es' := .ret (.rval (.int .i32 1) (.int .i32)) []) (m' := _m) (mods' := [])
      (by unfold stepExprPure; simp [evalUnary, isTruthy]) ?_
    refine WP.of_det (s' := .running (.stmt (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32)))))) _ _ _ _ _)
      (by unfold stepDet; simp [isTruthy, IntKind.bits]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    pcm_steps
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
    refine WP.arrow_lval rfl _hflRem (by omega) ?_
    have _hStBan : PCMSt _m (PointsTo prog.tags b ((o + 296) + 0) Frac.half (.ptr (.int .i8)) (.ptr pb po) ∗
        (StackSlot prog.tags _b sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F := by
      rw [Nat.add_zero]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflBan (by omega) rfl rfl rfl _hStBan fun _ => ?_
    refine WP.of_exprPure (es' := .ret (.rval (.int .i32 0) (.int .i32)) []) (m' := _m) (mods' := [])
      (by unfold stepExprPure; simp [evalUnary, isTruthy]) ?_
    refine WP.of_det (s' := .running (.stmt .nop) _ _ _ _ _)
      (by unfold stepDet; simp [isTruthy, IntKind.bits]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    pcm_steps
    refine wp_member_read_pointsTo _hflBan (by omega) rfl rfl rfl _hStBan fun _ => ?_
    pcm_steps

/-! ### 2.12 `libssh2_keepalive_config` -/

private def keepaliveConfigSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Keepalive.sourceTU_fn_libssh2_keepalive_config.params.map (·.ty)
  retTy := Keepalive.sourceTU_fn_libssh2_keepalive_config.retTy
  ghost := Option (BlockId × Nat) × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (s?, want, iv) := g
    match s? with
    | none => ⌜args = [.null, .int .i32 want, .int .u32 iv]⌝
    | some (b, o) =>
      ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 want, .int .u32 iv] ∧ o + 82920 < ptrDiffLimit⌝ ∗
      PointsToAny tags b (o + 82912) i64Ty ∗
      PointsToAny tags b (o + 82920) (.int .i32)
  post := fun g _ _ =>
    let (s?, want, iv) := g
    match s? with
    | none => pemp
    | some (b, o) =>
      PointsToRW tags b (o + 82912) i64Ty
        (.int .i64 (BitVec.ofInt 64 ((if iv.toNat = 1 then (2 : Int) else (iv.toNat : Int)) * 1000000))) ∗
      PointsToRW tags b (o + 82920) (.int .i32) (.int .i32 (if want.toInt ≠ 0 then 1 else 0))

private theorem keepalive_mul_inRange (x : Int) (hlo : 0 ≤ x) (hhi : x < 2 ^ 32) :
    IntKind.i64.inRange (x * 1000000) = true := by
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.signed IntKind.bits
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem keepalive_mul_apply (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (x : Int) (hlo : 0 ≤ x) (hhi : x < 2 ^ 32) :
    applyBinary cfg tags m .mul (.int .i64 (BitVec.ofInt 64 x)) i64Ty
      (ofIntCast .i32 1000000) (.int .i32) =
      some (.int .i64 (BitVec.ofInt 64 (x * 1000000)), .int .i64) := by
  unfold applyBinary evalIntBinary
  have hua : IntKind.i64.usualArith .i32 = .i64 := rfl
  have hx : (BitVec.ofInt 64 x).toInt = x := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have hmod : x % (2 ^ 64 : Nat) = x := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; split <;> omega
  have h1m : (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt = 1000000 := by decide
  have hr : IntKind.i64.inRange (x * 1000000) = true := keepalive_mul_inRange x hlo hhi
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    ofIntCast, valAsInt?, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, hx, h1m, ofIntExact, hr, ↓reduceIte]

private theorem ka_rearr_iv {A B C D E : PProp} :
    ((A ∗ B ∗ C ∗ pemp) ∗ D ∗ E) ⊢ (C ∗ (A ∗ B ∗ D ∗ E)) := by pcm_cancel

private theorem ka_rearr_a {A B C D E : PProp} :
    ((A ∗ B ∗ C ∗ pemp) ∗ D ∗ E) ⊢ (D ∗ (A ∗ B ∗ C ∗ E)) := by pcm_cancel

private theorem ka_rearr_w {A B C D E : PProp} :
    (D ∗ (A ∗ B ∗ C ∗ E)) ⊢ (A ∗ B ∗ E ∗ (C ∗ D)) := by pcm_cancel

private theorem ka_rearr_fin {A B C D E : PProp} :
    (A ∗ B ∗ E ∗ (C ∗ D)) ⊢ (A ∗ B ∗ C ∗ D ∗ E) := by pcm_cancel

private theorem ka_rearr_sw {A B D R : PProp} :
    (A ∗ B ∗ D ∗ R) ⊢ (B ∗ (A ∗ D ∗ R)) := by pcm_cancel

private theorem ka_rearr_sa {A B D R : PProp} :
    (A ∗ B ∗ D ∗ R) ⊢ (D ∗ (A ∗ B ∗ R)) := by pcm_cancel

private theorem ka_rearr_sfin {A B D R : PProp} :
    (D ∗ (A ∗ B ∗ R)) ⊢ (A ∗ B ∗ D ∗ R) := by pcm_cancel

private theorem keepalive_step_want {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {b bSess bWant : BlockId} {o : Nat} {want : BitVec 32} {R : PProp} {F : Heaplet}
    (hsess : env.lookup "session" = some (bSess, sessPtrTy))
    (hwant : env.lookup "want_reply" = some (bWant, .int .i32))
    (hflWr : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "keepalive_want_reply" = some (82920, .int .i32))
    (hlim : o < ptrDiffLimit)
    (hs : PCMSt m (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bWant (.int .i32) (.int .i32 want) ∗
      PointsToAny prog.tags b (o + 82920) (.int .i32) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bWant (.int .i32) (.int .i32 want) ∗
      PointsToRW prog.tags b (o + 82920) (.int .i32) (.int .i32 (if want.toInt ≠ 0 then 1 else 0)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os kCont) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.arrow (.var "session") "keepalive_want_reply")
      (.cond (.var "want_reply") (.lit 1 .i32) (.lit 0 .i32))))) env blks m os kCont) Φ := by
  refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
  refine WP.read_var_stackSlot (mods := []) hsess rfl rfl rfl hs fun _ => ?_
  refine WP.arrow_lval rfl hflWr hlim ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine WP.read_var_stackSlot (mods := []) hwant rfl rfl rfl (hs.conseq ka_rearr_sw) fun _ => ?_
  by_cases hw : want = 0#32
  · subst hw
    refine WP.of_exprPure (es' := .eval .rval (.lit 0 .i32) [.assignRhsF .eq b (Int64.ofInt ((o + 82920 : Nat) : Int)) (.int .i32)])
      (m' := m) (mods' := []) (by unfold stepExprPure; simp [isTruthy]) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.assign_pointsToAny rfl rfl rfl rfl (Common.castVal_int_self (k := .i32) rfl) (hs.conseq ka_rearr_sa) fun m' hs' => ?_
    exact WP.discard_pcm (hk m' (by simp only [BitVec.toInt_zero, ne_eq, not_true_eq_false, ↓reduceIte]; exact hs'.conseq ka_rearr_sfin))
  · have hneNat : want.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hneInt : want.toInt ≠ 0 := fun h0 => hw (BitVec.eq_of_toInt_eq (by simpa using h0))
    refine WP.of_exprPure (es' := .eval .rval (.lit 1 .i32) [.assignRhsF .eq b (Int64.ofInt ((o + 82920 : Nat) : Int)) (.int .i32)])
      (m' := m) (mods' := []) (by unfold stepExprPure; simp [isTruthy]; exact hneNat) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.assign_pointsToAny rfl rfl rfl rfl (Common.castVal_int_self (k := .i32) rfl) (hs.conseq ka_rearr_sa) fun m' hs' => ?_
    exact WP.discard_pcm (hk m' (by
      have hite : (if want.toInt ≠ 0 then (1 : BitVec IntKind.i32.bits) else 0) = 1 := by simp [hneInt]
      rw [hite]; exact hs'.conseq ka_rearr_sfin))

private theorem keepalive_cfg_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflIv : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "keepalive_interval" = some (82912, i64Ty))
    (_hflWr : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "keepalive_want_reply" = some (82920, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_keepalive_config"
      Keepalive.sourceTU_fn_libssh2_keepalive_config (keepaliveConfigSpec prog.tags) := by
  pcm_enter
  rename_i bSess bWant _ _ _
  rcases _g with ⟨none | ⟨b, o⟩, want, iv⟩
  · have ⟨heq, hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left; clear _hSt
    injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
    injection h2' with _ h2''; injection h3' with _ h3''; subst h1 h2'' h3''
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl _hSt ?_)
    pcm_steps
  · have ⟨⟨heq, _hlim⟩, hSt⟩ := _hSt.elim_pure_sep_right; clear _hSt
    injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'
    injection h2' with _ h2''; injection h3' with _ h3''
    have h2s := h2''.symm; have h3s := h3''.symm; subst h1 h2s h3s
    have _hSt := hSt
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    have _hStIv := _hSt.conseq ka_rearr_iv
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl ?_))
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl _hStIv fun _ => ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
    have heqCmp : applyBinary cfg prog.tags _m .eq (.int .u32 iv) (CTy.int .u32).decay
        (ofIntCast .i32 1) (.int .i32) =
        some (.int .i32 (if iv.toNat == 1 then 1 else 0), .int .i32) := by
      unfold applyBinary evalIntBinary
      have hua : IntKind.u32.usualArith .i32 = .u32 := rfl
      have h1n : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
      have hvn : (BitVec.ofInt 32 (iv.toNat : Int)).toNat = iv.toNat := by
        rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt iv.isLt
      simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, valAsInt?, bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [hua]
      simp only [IntKind.signed, IntKind.bits, cmpOrd, hvn, h1n, Bool.false_eq_true, ↓reduceIte]
      by_cases h : iv.toNat = 1
      · simp [h]
      · have h' : (iv.toNat : Int) ≠ 1 := by omega
        simp [h, h']
    refine WP.of_exprPure (es' := .ret (.rval (.int .i32 (if iv.toNat == 1 then 1 else 0)) (.int .i32)) [])
      (m' := _m) (mods' := []) (by simp [stepExprPure, heqCmp]) ?_
    by_cases h1 : iv.toNat = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      refine WP.of_det (s' := .running (.stmt (.expr (.assign .eq (.arrow (.var "session") "keepalive_interval")
        (.paren (.binary .mul (.cast i64Ty (.paren (.lit 2 .i32))) (.lit 1000000 .i32)))))) _ _ _ _ _)
        (by unfold stepDet; simp [isTruthy, IntKind.bits]; repeat constructor) ?_
      refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
      refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
      refine WP.arrow_lval rfl _hflIv (by omega) ?_
      refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))))
      have hcast2 : castVal _m i64Ty (ofIntCast .i32 2) = some (.int .i64 (BitVec.ofInt 64 2)) := by
        unfold castVal; simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast,
          Bool.false_eq_true, ↓reduceIte]; rfl
      refine WP.of_exprPure (es' := .ret (.rval (.int .i64 (BitVec.ofInt 64 2)) i64Ty)
        [.binLhsF .mul (CExpr.lit 1000000 .i32), .assignRhsF .eq b (Int64.ofInt ((o + 82912 : Nat) : Int)) i64Ty])
        (m' := _m) (mods' := []) (by simp [stepExprPure, hcast2]) ?_
      refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
      have hmul2 := keepalive_mul_apply cfg prog.tags _m 2 (by omega) (by omega)
      refine WP.of_exprPure (es' := .ret (.rval (.int .i64 (BitVec.ofInt 64 (2 * 1000000))) (.int .i64))
        [.assignRhsF .eq b (Int64.ofInt ((o + 82912 : Nat) : Int)) i64Ty])
        (m' := _m) (mods' := []) (by simp only [stepExprPure]; exact congrArg (Option.map _) hmul2) ?_
      refine WP.assign_pointsToAny rfl rfl rfl rfl (Common.castVal_int_self (k := .i64) rfl) (_hSt.conseq ka_rearr_a) fun _m1 _hSt1 => ?_
      refine WP.discard_pcm (WP.of_det rfl ?_)
      refine keepalive_step_want rfl rfl _hflWr (by omega)
        (R := StackSlot prog.tags _b (.int .u32) (.int .u32 iv) ∗ PointsToRW prog.tags b (o + 82912) i64Ty (.int .i64 (BitVec.ofInt 64 (2 * 1000000))))
        (_hSt1.conseq ka_rearr_w) fun _m2 _hSt2 => ?_
      have _hSt : PCMSt _m2 (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
          StackSlot prog.tags bWant (.int .i32) (.int .i32 want) ∗
          StackSlot prog.tags _b (.int .u32) (.int .u32 iv) ∗
          PointsToRW prog.tags b (o + 82912) i64Ty (.int .i64 (BitVec.ofInt 64 ((if iv.toNat = 1 then (2 : Int) else (iv.toNat : Int)) * 1000000))) ∗
          PointsToRW prog.tags b (o + 82920) (.int .i32) (.int .i32 (if want.toInt ≠ 0 then 1 else 0))) _F := by
        simp only [h1, ↓reduceIte]; exact _hSt2.conseq ka_rearr_fin
      pcm_steps
    · simp only [beq_eq_false_iff_ne.mpr h1]
      refine WP.of_det (s' := .running (.stmt (.expr (.assign .eq (.arrow (.var "session") "keepalive_interval")
        (.paren (.binary .mul (.cast i64Ty (.paren (.var "interval_s"))) (.lit 1000000 .i32)))))) _ _ _ _ _)
        (by unfold stepDet; simp [isTruthy, IntKind.bits]; repeat constructor) ?_
      refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
      refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
      refine WP.arrow_lval rfl _hflIv (by omega) ?_
      refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
      refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl _hStIv fun _ => ?_
      have hcastIv : castVal _m i64Ty (.int .u32 iv) = some (.int .i64 (BitVec.ofInt 64 (iv.toNat : Int))) := by
        unfold castVal; simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast,
          Bool.false_eq_true, ↓reduceIte]; rfl
      refine WP.of_exprPure (es' := .ret (.rval (.int .i64 (BitVec.ofInt 64 (iv.toNat : Int))) i64Ty)
        [.binLhsF .mul (CExpr.lit 1000000 .i32), .assignRhsF .eq b (Int64.ofInt ((o + 82912 : Nat) : Int)) i64Ty])
        (m' := _m) (mods' := []) (by simp [stepExprPure, hcastIv]) ?_
      refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
      have hmulIv := keepalive_mul_apply cfg prog.tags _m (iv.toNat : Int) (by omega) (by have := iv.isLt; omega)
      refine WP.of_exprPure (es' := .ret (.rval (.int .i64 (BitVec.ofInt 64 ((iv.toNat : Int) * 1000000))) (.int .i64))
        [.assignRhsF .eq b (Int64.ofInt ((o + 82912 : Nat) : Int)) i64Ty])
        (m' := _m) (mods' := []) (by simp only [stepExprPure]; exact congrArg (Option.map _) hmulIv) ?_
      refine WP.assign_pointsToAny rfl rfl rfl rfl (Common.castVal_int_self (k := .i64) rfl) (_hSt.conseq ka_rearr_a) fun _m1 _hSt1 => ?_
      refine WP.discard_pcm (WP.of_det rfl ?_)
      refine keepalive_step_want rfl rfl _hflWr (by omega)
        (R := StackSlot prog.tags _b (.int .u32) (.int .u32 iv) ∗ PointsToRW prog.tags b (o + 82912) i64Ty (.int .i64 (BitVec.ofInt 64 ((iv.toNat : Int) * 1000000))))
        (_hSt1.conseq ka_rearr_w) fun _m2 _hSt2 => ?_
      have _hSt : PCMSt _m2 (StackSlot prog.tags bSess sessPtrTy (.ptr b (Int64.ofInt (o : Int))) ∗
          StackSlot prog.tags bWant (.int .i32) (.int .i32 want) ∗
          StackSlot prog.tags _b (.int .u32) (.int .u32 iv) ∗
          PointsToRW prog.tags b (o + 82912) i64Ty (.int .i64 (BitVec.ofInt 64 ((if iv.toNat = 1 then (2 : Int) else (iv.toNat : Int)) * 1000000))) ∗
          PointsToRW prog.tags b (o + 82920) (.int .i32) (.int .i32 (if want.toInt ≠ 0 then 1 else 0))) _F := by
        have hite : (if iv.toNat = 1 then (2 : Int) else (iv.toNat : Int)) = (iv.toNat : Int) := by simp [h1]
        rw [hite]; exact _hSt2.conseq ka_rearr_fin
      pcm_steps

/-! ## 3. Public Contract Discharge for All 12 Functions -/

theorem session_keepalive_contracts {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState}
    (htags : prog.tags = baseProg.tags)
    (hfns : prog.fns = baseProg.fns)
    (hprotos : prog.fnProtos = baseProg.fnProtos)
    (hluSetBlk : (prog.fnStatics "libssh2_session_set_blocking" ++ prog.globalEnv).lookup "ssh2_session_set_blocking" = none)
    (henumSetBlk : enumConst? prog.tags "ssh2_session_set_blocking" = none) :
    ∀ c ∈ Session.sourceTUContracts ++ Keepalive.sourceTUContracts, ContractProved prog env m0 os0 c := by
  intro c hc m os args kept hlen htyped hpre
  change c ∈ [Session.libssh2_session_abstract_contract, Session.libssh2_session_last_errno_contract,
    Session.libssh2_session_flag_contract, Session.ssh2_session_set_blocking_contract,
    Session.libssh2_session_set_blocking_contract, Session.libssh2_session_get_blocking_contract,
    Session.libssh2_session_set_timeout_contract, Session.libssh2_session_get_timeout_contract,
    Session.libssh2_session_get_read_timeout_contract, Session.libssh2_session_block_directions_contract,
    Session.libssh2_session_banner_get_contract, Keepalive.libssh2_keepalive_config_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. libssh2_session_abstract
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "abstract" = some (0, .ptr .void) := by
      rw [htags]; exact fl_session_abstract
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_abstract" sessAbstractSpec :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_abstract) ⟨rfl, rfl, rfl⟩ (fun _ => sess_abstract_body hfl)
    rcases hpre with rfl | ⟨htc, _⟩
    · have hprePCM : PCMSt m (sessAbstractSpec.pre none [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_abstract) (by rw [hprotos]; exact proto_abstract) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inl rfl), rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
      obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      have hszS : sizeofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 82944 := by rw [htags]; exact sz_session
      have halS : alignofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 8 := by rw [htags]; exact al_session
      rw [hszS] at hhi; rw [halS] at hal
      have hlim : off.toInt.toNat < ptrDiffLimit := by have := blk.sizeLt; omega
      have hprePCM : PCMSt m (sessAbstractSpec.pre (some (b, off.toInt.toNat)) [.ptr b off]) (frameHalfPCM m (fun _ => False)) := by
        refine (of_frameHalf_emp m _).conseq ((psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _)).trans (psep_emp_right _).mp)
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_abstract) (by rw [hprotos]; exact proto_abstract) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inr ⟨_, _, rfl⟩), rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      rw [int64_ofInt_toInt_toNat hlo]
      have hmb' : m'.blocks b = some blk := (hfr.1 b (by simp [hmb]) (fun h => h)).trans hmb
      have htc' : TypedCell prog.tags m' (.ptr b off) (.ptr .void) := by
        refine ⟨b, off, blk, rfl, hmb', hrw, ?_, ?_⟩
        · have hszP : sizeofTy prog.tags (.ptr .void) = 8 := by unfold sizeofTy sizeofAux; rfl
          rw [hszP]; exact inBounds_iff.mpr ⟨hlo, by omega⟩
        · have halP : alignofTy prog.tags (.ptr .void) = 8 := by unfold alignofTy alignofAux; rfl
          rw [halP]; exact hal
      exact ⟨Or.inr ⟨b, off, rfl⟩, Or.inr ⟨b, off, rfl, rfl, htc'⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 2. libssh2_session_last_errno
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "err_code" = some (600, .int .i32) := by
      rw [htags]; exact fl_session_err_code
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["err_code"] = some (600, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_last_errno" (sessLastErrnoSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_last_errno) ⟨rfl, rfl, rfl⟩ (fun _ => sess_last_errno_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessLastErrnoSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_last_errno) (by rw [hprotos]; exact proto_last_errno) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sessLastErrnoSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_last_errno) (by rw [hprotos]; exact proto_last_errno) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 3. libssh2_session_flag
    change args.length = 3 at hlen
    obtain ⟨p, flv, valv, rfl⟩ : ∃ p flv valv, args = [p, flv, valv] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => simp at hlen | cons c tl3 => cases tl3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨fl, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨val, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hflFlag : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "flag" = some (132, .structTy "flags") := by
      rw [htags]; exact fl_session_flag
    have hflSig : fieldLayout? prog.tags (.structTy "flags") "sigpipe" = some (0, .int .i32) := by
      rw [htags]; exact fl_flags_sigpipe
    have hflCmp : fieldLayout? prog.tags (.structTy "flags") "compress" = some (4, .int .i32) := by
      rw [htags]; exact fl_flags_compress
    have hflQt : fieldLayout? prog.tags (.structTy "flags") "quote_paths" = some (8, .int .i32) := by
      rw [htags]; exact fl_flags_quote_paths
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_flag" (sessFlagSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_flag) ⟨rfl, rfl, rfl⟩
        (fun _ => sess_flag_body hflFlag hflSig hflCmp hflQt)
    rcases hpre with rfl | ⟨htc, hdisj⟩
    · have hprePCM : PCMSt m ((sessFlagSpec prog.tags).pre (none, fl, val) [.null, .int .i32 fl, .int .i32 val])
          (frameHalfPCM m (writes [.null])) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_flag) (by rw [hprotos]; exact proto_flag) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inl ⟨rfl, by decide⟩, hfr, globalsKept_of_frame_null kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
      have hszS : sizeofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 82944 := by rw [htags]; exact sz_session
      have halS : alignofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 8 := by rw [htags]; exact al_session
      have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := by unfold sizeofTy sizeofAux; rfl
      have hal4 : alignofTy prog.tags (.int .i32) = 4 := by unfold alignofTy alignofAux; rfl
      have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
      by_cases h1 : fl.toInt = 1
      · have hfl1 : fl = 1#32 := by apply BitVec.eq_of_toInt_eq; simpa using h1
        subst hfl1
        obtain ⟨_, _, hlo, _, hlim, hsA⟩ := of_frameHalf_fieldAny (allowed := writes [.ptr b off])
          (b := b) (off := off) (st := "_LIBSSH2_SESSION") (foff := 132) (fty := .int .i32) hall
          ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ (by rw [hszS, hsz4]; decide)
          (by rw [halS, hal4]; decide) (by rw [hal4]; decide)
        have hprePCM : PCMSt m ((sessFlagSpec prog.tags).pre (some (b, off.toInt.toNat, some ⟨0, by decide⟩), 1#32, val)
            [.ptr b off, .int .i32 1#32, .int .i32 val]) (frameHalfPCM m (writes [.ptr b off])) := by
          refine hsA.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
          rw [int64_ofInt_toInt_toNat hlo]
        obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
          (by rw [hfns]; exact fn_flag) (by rw [hprotos]; exact proto_flag) rfl rfl rfl rfl
          hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
          (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
        refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
        obtain ⟨rfl, hpRW⟩ := hp.elim_pure_left
        have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["flag", "sigpipe"] = some (132, .int .i32) := by
          simp [memberPath?, hflFlag, hflSig]
        exact ⟨⟨0, rfl⟩, Or.inr ⟨(by intro h; cases h), Or.inl ⟨by decide, rfl,
          readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)⟩⟩,
          hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
      · by_cases h2 : fl.toInt = 2
        · have hfl2 : fl = 2#32 := by apply BitVec.eq_of_toInt_eq; simpa using h2
          subst hfl2
          obtain ⟨_, _, hlo, _, hlim, hsA⟩ := of_frameHalf_fieldAny (allowed := writes [.ptr b off])
            (b := b) (off := off) (st := "_LIBSSH2_SESSION") (foff := 136) (fty := .int .i32) hall
            ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ (by rw [hszS, hsz4]; decide)
            (by rw [halS, hal4]; decide) (by rw [hal4]; decide)
          have hprePCM : PCMSt m ((sessFlagSpec prog.tags).pre (some (b, off.toInt.toNat, some ⟨1, by decide⟩), 2#32, val)
              [.ptr b off, .int .i32 2#32, .int .i32 val]) (frameHalfPCM m (writes [.ptr b off])) := by
            refine hsA.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
            rw [int64_ofInt_toInt_toNat hlo]
          obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
            (by rw [hfns]; exact fn_flag) (by rw [hprotos]; exact proto_flag) rfl rfl rfl rfl
            hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
            (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
            (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
          refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
          obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
          obtain ⟨rfl, hpRW⟩ := hp.elim_pure_left
          have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["flag", "compress"] = some (136, .int .i32) := by
            simp [memberPath?, hflFlag, hflCmp]
          exact ⟨⟨0, rfl⟩, Or.inr ⟨(by intro h; cases h), Or.inr (Or.inl ⟨by decide, rfl,
            readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)⟩)⟩,
            hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
        · by_cases h3 : fl.toInt = 3
          · have hfl3 : fl = 3#32 := by apply BitVec.eq_of_toInt_eq; simpa using h3
            subst hfl3
            obtain ⟨_, _, hlo, _, hlim, hsA⟩ := of_frameHalf_fieldAny (allowed := writes [.ptr b off])
              (b := b) (off := off) (st := "_LIBSSH2_SESSION") (foff := 140) (fty := .int .i32) hall
              ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ (by rw [hszS, hsz4]; decide)
              (by rw [halS, hal4]; decide) (by rw [hal4]; decide)
            have hprePCM : PCMSt m ((sessFlagSpec prog.tags).pre (some (b, off.toInt.toNat, some ⟨2, by decide⟩), 3#32, val)
                [.ptr b off, .int .i32 3#32, .int .i32 val]) (frameHalfPCM m (writes [.ptr b off])) := by
              refine hsA.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
              rw [int64_ofInt_toInt_toNat hlo]
            obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
              (by rw [hfns]; exact fn_flag) (by rw [hprotos]; exact proto_flag) rfl rfl rfl rfl
              hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
              (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
            refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
            obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
            obtain ⟨rfl, hpRW⟩ := hp.elim_pure_left
            have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["flag", "quote_paths"] = some (140, .int .i32) := by
              simp [memberPath?, hflFlag, hflQt]
            exact ⟨⟨0, rfl⟩, Or.inr ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨by decide, rfl,
              readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)⟩))⟩,
              hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
          · obtain ⟨hlo, _⟩ := inBounds_iff.mp hin
            have hprePCM : PCMSt m ((sessFlagSpec prog.tags).pre (some (b, off.toInt.toNat, none), fl, val)
                [.ptr b off, .int .i32 fl, .int .i32 val]) (frameHalfPCM m (writes [.ptr b off])) := by
              refine (of_frameHalf_emp m _).conseq ((psep_pure_intro_left ⟨?_, h1, h2, h3⟩ (Entails.refl _)).trans (psep_emp_right _).mp)
              rw [int64_ofInt_toInt_toNat hlo]
            obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
              (by rw [hfns]; exact fn_flag) (by rw [hprotos]; exact proto_flag) rfl rfl rfl rfl
              hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
              (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
              (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
            refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
            obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
            obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
            exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by decide⟩))⟩,
              hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
  · -- 4. ssh2_session_set_blocking
    change args.length = 2 at hlen
    obtain ⟨p, blv, rfl⟩ : ∃ p blv, args = [p, blv] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨bl, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨hobj, htc, hdisj⟩ := hpre
    obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32) := by
      rw [htags]; exact fl_session_api_block_mode
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["api_block_mode"] = some (172, .int .i32) := by
      simp [memberPath?, hfl]
    obtain ⟨vold, blk', hmb', hlo, hlim, hrp, _, hsHalf⟩ := of_structObj_field (allowed := writes [.ptr b off])
      hobj hmp rfl (by rw [htags, sz_session]; decide)
    obtain ⟨oldBl, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsHalf.conseq (psep_emp_right _).mpr))
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hsRW := pointsToRW_of_frameHalf hall hmb hrw hsHalf
    have hprePCM : PCMSt m ((sessSetBlockIntSpec prog.tags).pre (b, off.toInt.toNat, oldBl, bl) [.ptr b off, .int .i32 bl])
        (frameHalfPCM m (writes [.ptr b off])) := by
      refine hsRW.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_session_set_blocking" (sessSetBlockIntSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_set_block_int) ⟨rfl, rfl, rfl⟩ (fun _ => sess_set_block_int_body hfl)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_set_block_int) (by rw [hprotos]; exact proto_set_block_int) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, hpRW⟩ := hp.elim_pure_left
    exact ⟨⟨_, rfl⟩, ⟨hrp, readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)⟩,
      hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
  · -- 5. libssh2_session_set_blocking
    change args.length = 2 at hlen
    obtain ⟨p, blv, rfl⟩ : ∃ p blv, args = [p, blv] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨bl, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32) := by
      rw [htags]; exact fl_session_api_block_mode
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["api_block_mode"] = some (172, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalidInt : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_session_set_blocking" (sessSetBlockIntSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_set_block_int) ⟨rfl, rfl, rfl⟩ (fun _ => sess_set_block_int_body hfl)
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_set_blocking" (sessSetBlockSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_set_block) ⟨rfl, rfl, rfl⟩
        (fun m' => sess_set_block_body (by rw [hprotos]; exact proto_set_block_int) hluSetBlk henumSetBlk (hvalidInt m'))
    have hcalleeTerm : CalleeTerminates prog strict emptyExt "ssh2_session_set_blocking" :=
      calleeTerminates_internal (fun _ => false) (by rw [hfns]; exact fn_set_block_int) (by decide)
        (by decide) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    let okSB : String → Bool := fun s => s == "ssh2_session_set_blocking"
    rcases hpre with rfl | ⟨hobj, htc, hdisj⟩
    · have hprePCM : PCMSt m ((sessSetBlockSpec prog.tags).pre (none, bl) [.null, .int .i32 bl])
          (frameHalfPCM m (writes [.null])) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := okSB)
        (by rw [hfns]; exact fn_set_block) (by rw [hprotos]; exact proto_set_block) rfl rfl rfl rfl
        hvalid (by decide) (by decide)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact hluSetBlk)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact henumSetBlk)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact hcalleeTerm)
        (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, _, hfr⟩ := hpost rv m' os' hstar
      exact ⟨rfl, Or.inl rfl, hfr, globalsKept_of_frame_null kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
      obtain ⟨vold, _, _, hlo, hlim, _, _, hsHalf⟩ := of_structObj_field (allowed := writes [.ptr b off])
        hobj hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨oldBl, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsHalf.conseq (psep_emp_right _).mpr))
      have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
      have hsRW := pointsToRW_of_frameHalf hall hmb hrw hsHalf
      have hprePCM : PCMSt m ((sessSetBlockSpec prog.tags).pre (some (b, off.toInt.toNat, oldBl), bl) [.ptr b off, .int .i32 bl])
          (frameHalfPCM m (writes [.ptr b off])) := by
        refine hsRW.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := okSB)
        (by rw [hfns]; exact fn_set_block) (by rw [hprotos]; exact proto_set_block) rfl rfl rfl rfl
        hvalid (by decide) (by decide)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact hluSetBlk)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact henumSetBlk)
        (fun s hs => by simp only [okSB, beq_iff_eq] at hs; subst hs; exact hcalleeTerm)
        (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, ⟨_, hpRW, _⟩, hfr⟩ := hpost rv m' os' hstar
      exact ⟨rfl, Or.inr (readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)),
        hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
  · -- 6. libssh2_session_get_blocking
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32) := by
      rw [htags]; exact fl_session_api_block_mode
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["api_block_mode"] = some (172, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_get_blocking" (sessGetBlockSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_get_block) ⟨rfl, rfl, rfl⟩ (fun _ => sess_get_block_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessGetBlockSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_block) (by rw [hprotos]; exact proto_get_block) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sessGetBlockSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_block) (by rw [hprotos]; exact proto_get_block) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 7. libssh2_session_set_timeout
    change args.length = 2 at hlen
    obtain ⟨p, tv, rfl⟩ : ∃ p tv, args = [p, tv] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨t, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, .int .i64) := by
      rw [htags]; exact fl_session_api_timeout_ms
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["api_timeout_ms"] = some (176, .int .i64) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_set_timeout" (sessSetTimeoutSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_set_timeout) ⟨rfl, rfl, rfl⟩ (fun _ => sess_set_timeout_body hfl)
    rcases hpre with rfl | ⟨htc, hdisj⟩
    · have hprePCM : PCMSt m ((sessSetTimeoutSpec prog.tags).pre (none, t) [.null, .int .i64 t])
          (frameHalfPCM m (writes [.null])) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
        (by rw [hfns]; exact fn_set_timeout) (by rw [hprotos]; exact proto_set_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, _, hfr⟩ := hpost rv m' os' hstar
      exact ⟨rfl, Or.inl rfl, hfr, globalsKept_of_frame_null kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
      have hszS : sizeofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 82944 := by rw [htags]; exact sz_session
      have halS : alignofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 8 := by rw [htags]; exact al_session
      have hsz8 : sizeofTy prog.tags (.int .i64) = 8 := by unfold sizeofTy sizeofAux; rfl
      have hal8 : alignofTy prog.tags (.int .i64) = 8 := by unfold alignofTy alignofAux; rfl
      obtain ⟨_, _, hlo, _, hlim, hsA⟩ := of_frameHalf_fieldAny (allowed := writes [.ptr b off])
        (b := b) (off := off) (st := "_LIBSSH2_SESSION") (foff := 176) (fty := .int .i64)
        ⟨.ptr b off, List.Mem.head _, rfl⟩ ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩
        (by rw [hszS, hsz8]; decide) (by rw [halS, hal8]; decide) (by rw [hal8]; decide)
      have hprePCM : PCMSt m ((sessSetTimeoutSpec prog.tags).pre (some (b, off.toInt.toNat), t) [.ptr b off, .int .i64 t])
          (frameHalfPCM m (writes [.ptr b off])) := by
        refine hsA.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
        (by rw [hfns]; exact fn_set_timeout) (by rw [hprotos]; exact proto_set_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, ⟨_, hpRW, _⟩, hfr⟩ := hpost rv m' os' hstar
      exact ⟨rfl, Or.inr (readPath_of_pointsToRW hmp hlo rfl (hpRW.conseq (psep_emp_right _).mpr)),
        hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
  · -- 8. libssh2_session_get_timeout
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, .int .i64) := by
      rw [htags]; exact fl_session_api_timeout_ms
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["api_timeout_ms"] = some (176, .int .i64) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_get_timeout" (sessGetTimeoutSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_get_timeout) ⟨rfl, rfl, rfl⟩ (fun _ => sess_get_timeout_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessGetTimeoutSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_timeout) (by rw [hprotos]; exact proto_get_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i64) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sessGetTimeoutSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_timeout) (by rw [hprotos]; exact proto_get_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 9. libssh2_session_get_read_timeout
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "packet_read_timeout" = some (82936, i64Ty) := by
      rw [htags]; exact fl_session_packet_read_timeout
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["packet_read_timeout"] = some (82936, i64Ty) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_get_read_timeout" (sessGetReadTimeoutSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_get_read_timeout) ⟨rfl, rfl, rfl⟩ (fun _ => sess_get_read_timeout_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessGetReadTimeoutSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_read_timeout) (by rw [hprotos]; exact proto_get_read_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i64) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sessGetReadTimeoutSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _)))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_get_read_timeout) (by rw [hprotos]; exact proto_get_read_timeout) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), bv, readPath_of_frame_empty hrp hfr, rfl⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 10. libssh2_session_block_directions
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "socket_block_directions" = some (584, .int .i32) := by
      rw [htags]; exact fl_session_socket_block_directions
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["socket_block_directions"] = some (584, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_block_directions" (sessBlockDirSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_block_dir) ⟨rfl, rfl, rfl⟩ (fun _ => sess_block_dir_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessBlockDirSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_block_dir) (by rw [hprotos]; exact proto_block_dir) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sessBlockDirSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_block_dir) (by rw [hprotos]; exact proto_block_dir) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 11. libssh2_session_banner_get
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hflRem : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "remote" = some (296, .structTy "endpoint_data") := by
      rw [htags]; exact fl_session_remote
    have hflBan : fieldLayout? prog.tags (.structTy "endpoint_data") "banner" = some (0, .ptr (.int .i8)) := by
      rw [htags]; exact fl_endpoint_banner
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["remote", "banner"] = some (296, .ptr (.int .i8)) := by
      simp [memberPath?, hflRem, hflBan]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_session_banner_get" (sessBannerSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_banner_get) ⟨rfl, rfl, rfl⟩ (fun _ => sess_banner_body hflRem hflBan)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sessBannerSpec prog.tags).pre (none, none) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_banner_get) (by rw [hprotos]; exact proto_banner_get) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inl rfl), rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      have hvPtr := val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsF.conseq (psep_emp_right _).mpr))
      rcases hvPtr with rfl | ⟨pb, po, rfl⟩
      · have hprePCM : PCMSt m ((sessBannerSpec prog.tags).pre (some (b, off.toInt.toNat), none) [.ptr b off])
            (frameHalfPCM m (fun _ => False)) := by
          refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
          rw [int64_ofInt_toInt_toNat hlo]
        obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
          (by rw [hfns]; exact fn_banner_get) (by rw [hprotos]; exact proto_banner_get) rfl rfl rfl rfl
          hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
          (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inl rfl), rfl⟩)
        refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        exact ⟨Or.inl rfl, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
          globalsKept_of_frame_empty kept hfr⟩
      · have hprePCM : PCMSt m ((sessBannerSpec prog.tags).pre (some (b, off.toInt.toNat), some (pb, po)) [.ptr b off])
            (frameHalfPCM m (fun _ => False)) := by
          refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
          rw [int64_ofInt_toInt_toNat hlo]
        obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
          (by rw [hfns]; exact fn_banner_get) (by rw [hprotos]; exact proto_banner_get) rfl rfl rfl rfl
          hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
          (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inr ⟨pb, po, rfl⟩), rfl⟩)
        refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        exact ⟨Or.inr ⟨pb, po, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
          globalsKept_of_frame_empty kept hfr⟩
  · -- 12. libssh2_keepalive_config
    change args.length = 3 at hlen
    obtain ⟨p, wv, ivv, rfl⟩ : ∃ p wv ivv, args = [p, wv, ivv] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => simp at hlen | cons c tl3 => cases tl3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨want, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨iv, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hflIv : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "keepalive_interval" = some (82912, i64Ty) := by
      rw [htags]; exact fl_session_keepalive_interval
    have hflWr : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "keepalive_want_reply" = some (82920, .int .i32) := by
      rw [htags]; exact fl_session_keepalive_want_reply
    have hmpIv : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["keepalive_interval"] = some (82912, i64Ty) := by
      simp [memberPath?, hflIv]
    have hmpWr : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["keepalive_want_reply"] = some (82920, .int .i32) := by
      simp [memberPath?, hflWr]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_keepalive_config" (keepaliveConfigSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_keepalive_cfg) ⟨rfl, rfl, rfl⟩
        (fun _ => keepalive_cfg_body hflIv hflWr)
    rcases hpre with rfl | ⟨htc, hdisj⟩
    · have hprePCM : PCMSt m ((keepaliveConfigSpec prog.tags).pre (none, want, iv) [.null, .int .i32 want, .int .u32 iv])
          (frameHalfPCM m (writes [.null])) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
        (by rw [hfns]; exact fn_keepalive_cfg) (by rw [hprotos]; exact proto_keepalive_cfg) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, _, hfr⟩ := hpost rv m' os' hstar
      exact ⟨rfl, Or.inl rfl, hfr, globalsKept_of_frame_null kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
      have hszS : sizeofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 82944 := by rw [htags]; exact sz_session
      have halS : alignofTy prog.tags (.structTy "_LIBSSH2_SESSION") = 8 := by rw [htags]; exact al_session
      have hsz8 : sizeofTy prog.tags i64Ty = 8 := by unfold i64Ty sizeofTy; simp only [sizeofAux]; rfl
      have hal8 : alignofTy prog.tags i64Ty = 8 := by unfold i64Ty alignofTy; simp only [alignofAux]; rfl
      have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := by unfold sizeofTy sizeofAux; rfl
      have hal4 : alignofTy prog.tags (.int .i32) = 4 := by unfold alignofTy alignofAux; rfl
      obtain ⟨_, _, hlo, _, hlim, hsTwo⟩ := of_frameHalf_twoFieldsAny
        (allowed := writes [.ptr b off]) (b := b) (off := off) (st := "_LIBSSH2_SESSION")
        (foff1 := 82912) (foff2 := 82920) (fty1 := i64Ty) (fty2 := .int .i32)
        ⟨.ptr b off, List.Mem.head _, rfl⟩ ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩
        (by rw [hszS, hsz8]; decide) (by rw [hszS, hsz4]; decide) (Or.inl (by rw [hsz8]; decide))
        (by rw [halS, hal8]; decide) (by rw [hal8]; decide)
        (by rw [halS, hal4]; decide) (by rw [hal4]; decide)
      have hprePCM : PCMSt m ((keepaliveConfigSpec prog.tags).pre (some (b, off.toInt.toNat), want, iv)
          [.ptr b off, .int .i32 want, .int .u32 iv]) (frameHalfPCM m (writes [.ptr b off])) := by
        refine hsTwo.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
        (by rw [hfns]; exact fn_keepalive_cfg) (by rw [hprotos]; exact proto_keepalive_cfg) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨rfl, ⟨_, hpRW, _⟩, hfr⟩ := hpost rv m' os' hstar
      refine ⟨rfl, Or.inr ⟨?_, ?_⟩, hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
      · exact readPath_of_pointsToRW hmpIv hlo rfl hpRW
      · exact readPath_of_pointsToRW hmpWr hlo rfl (hpRW.conseq (by dsimp only [keepaliveConfigSpec]; exact (psep_comm _ _).mp))

end Libssh2.Proof.Session
