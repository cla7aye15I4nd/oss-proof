import Libssh2.Safety
import VCGen.Call

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Libssh2.Proof

open C99 Machine C99.Sem C99.Spec Libssh2.Spec Libssh2.Version

abbrev strPtrTy := CTy.ptr (.const_ (.int .i8))
private abbrev baseProg := progOfTUs Libssh2.contractedFiles

private theorem object_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy versionTU_global_ssh2_build_options.ty
        versionTU_global_ssh2_build_options.init?)) = 8 := by
  simp [baseProg, versionTU_global_ssh2_build_options, resolveDeclTy, sizeofTy]

private theorem object_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy versionTU_global_ssh2_build_options.ty
        versionTU_global_ssh2_build_options.init?)) = 8 := by
  simp [baseProg, versionTU_global_ssh2_build_options, resolveDeclTy, alignofTy]

private theorem options_len : BuildOptionsString.utf8ByteSize = 262 := rfl

private theorem str_nul_at_end (s : String) : (s.toUTF8[s.utf8ByteSize]?).getD 0 = 0 := by
  have hnone : s.toUTF8[s.utf8ByteSize]? = none := by
    apply (Array.getElem?_eq_none_iff).2
    change s.utf8ByteSize ≤ s.utf8ByteSize
    omega
  rw [hnone]
  rfl

private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev ptrMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 8 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev optionsStrMem (m : Mem) (s : UInt64) :=
  (m.alloc (BuildOptionsString.utf8ByteSize + 1) 1 .ro .global s
    (fun i => .byte ((BuildOptionsString.toUTF8[i]?).getD 0))
    (by rw [options_len]; decide) (by decide) (Nat.mod_one _)).2

private def initMem (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := ptrMem (errnoMem e he) g hg
  let m := optionsStrMem m s
  return (m.writeBytes 1 0 (Mem.encodePtr 2 0)).get (by rfl)

private abbrev initEnv : Env := [("ssh2_build_options", 1, strPtrTy), ("errno", 0, .int .i32)]

private abbrev linked : Prog := { baseProg with
  globalEnv := initEnv
  fnStatics := fun k => ([("libssh2_build_options", ([] : Env)),
    ("libssh2_crypto_engine", ([] : Env)),
    ("libssh2_version", ([] : Env))].lookup k).getD [] }

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Libssh2.contractedFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg : (gb 0).toNat % 8 = 0 then some
          (linked, initEnv, initMem eb (gb 0) (str 0) he hg, {errnoBlk := 0})
        else none
      else none := by
  conv =>
    lhs
    unfold initProg
    dsimp only
    arg 1
    change (if h : eb.toNat % 4 = 0 then some (0, errnoMem eb h) else none)
  split
  · rename_i he
    conv =>
      lhs
      change (initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)]
        (errnoMem eb he) baseProg.globals >>= _)
      arg 1
      change (do
        let (b, ty, m, ns) ← allocVarInit baseProg [("errno", 0, .int .i32)]
          (errnoMem eb he) gb str 0 0 versionTU_global_ssh2_build_options
        pure ([("ssh2_build_options", b, ty), ("errno", 0, .int .i32)], m, ns))
      arg 1
      unfold allocVarInit
      dsimp only
      arg 1
      rw [object_size, object_align]
      change (if h : (gb 0).toNat % 8 = 0 then some (1, ptrMem (errnoMem eb he) (gb 0) h) else none)
    split
    · rename_i hg
      let m := ptrMem (errnoMem eb he) (gb 0) hg
      let m1 := optionsStrMem m (str 0)
      have lit : evalConstExpr baseProg [("errno", 0, .int .i32)] m str 0 (.strLit BuildOptionsString) =
          some (.ptr 2 0, strPtrTy, m1, 1) := by
        unfold evalConstExpr
        conv =>
          lhs
          arg 1
          change (if _h : (str 0).toNat % 1 = 0 then some (2, optionsStrMem m (str 0)) else none)
          rw [dite_eq_left (Nat.mod_one _)]
        rfl
      have ptr : writeVal m1 1 0 strPtrTy (.ptr 2 0) = some (initMem eb (gb 0) (str 0) he hg) := by
        change ((guard (decide ((gb 0).toNat % 8 == 0)) : Option Unit) >>= _) = _
        simp [show (gb 0).toNat % 8 = 0 by omega]
        <;> rfl
      have hwrite : writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 strPtrTy
          (.expr (.strLit BuildOptionsString)) 0 = some (initMem eb (gb 0) (str 0) he hg, 1) := by
        unfold writeInitVal
        simp only [CTy.unqual, CTy.stripConst, bind, Option.bind, Option.map]
        rw [lit]
        dsimp only
        rw (config := {transparency := .all}) [ptr]
      conv =>
        lhs
        dsimp only [bind, Option.bind, versionTU_global_ssh2_build_options, resolveDeclTy]
        rw (config := {transparency := .all}) [hwrite]
      have hstat1 : collectFnStatics versionTU_fn_libssh2_version.body = [] := by
        simp [versionTU_fn_libssh2_version, collectFnStatics]
      have hstat2 : collectFnStatics versionTU_fn_libssh2_crypto_engine.body = [] := by
        simp [versionTU_fn_libssh2_crypto_engine, collectFnStatics]
      have hstat3 : collectFnStatics versionTU_fn_libssh2_build_options.body = [] := by
        simp [versionTU_fn_libssh2_build_options, collectFnStatics]
      change (initProg.initStatics sb str baseProg initEnv 0 1 _ []
        [versionTU_fn_libssh2_version, versionTU_fn_libssh2_crypto_engine,
         versionTU_fn_libssh2_build_options] >>= _) = _
      simp only [initProg.initStatics, hstat1, hstat2, hstat3, List.foldlM_nil,
        CTy.isReadOnly, Bool.false_eq_true, ↓reduceIte,
        bind, Option.bind, pure, Pure.pure]
      rfl
    · rfl
  · rfl

theorem init_exists : ∃ gb sb str eb, (initProg Libssh2.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  rw [init_eq]
  rfl

/-- Linkage, enum tag lookup, and readable `ssh2_build_options` pointer and string. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Libssh2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "libssh2_version" = some versionTU_fn_libssh2_version ∧
    prog.fnProtos "libssh2_version" = some (versionTU_fn_libssh2_version.retTy, [.int .i32], false) ∧
    prog.fns "libssh2_crypto_engine" = some versionTU_fn_libssh2_crypto_engine ∧
    prog.fnProtos "libssh2_crypto_engine" = some (versionTU_fn_libssh2_crypto_engine.retTy, [], false) ∧
    prog.fns "libssh2_build_options" = some versionTU_fn_libssh2_build_options ∧
    prog.fnProtos "libssh2_build_options" = some (versionTU_fn_libssh2_build_options.retTy, [], false) ∧
    (prog.fnStatics "libssh2_crypto_engine" ++ prog.globalEnv).lookup "libssh2_openssl" = none ∧
    enumConst? prog.tags "libssh2_openssl" = some 1 ∧
    (prog.fnStatics "libssh2_build_options" ++ prog.globalEnv).lookup "ssh2_build_options" = some (1, strPtrTy) ∧
    (∀ m, GlobalsKept os0.errnoBlk m0 m →
      (∃ blk, m.blocks 1 = some blk) ∧ readVal prog.tags m 1 0 strPtrTy = some (.ptr 2 0)) ∧
    (∀ m, GlobalsKept os0.errnoBlk m0 m → ConstCString m BuildOptionsString (.ptr 2 0)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg
  cases hi
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cbv, rfl, ?_, ?_⟩
  · intro m kept
    let m0 := initMem eb (gb 0) (str 0) he hg
    have hb : m.blocks 1 = m0.blocks 1 := kept 1 _ (by rfl) (by decide) rfl
    refine ⟨⟨_, hb⟩, ?_⟩
    unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 0).toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 0).toNat % 8 = 0 by omega]
    <;> rfl
  · intro m kept
    let m0 := initMem eb (gb 0) (str 0) he hg
    have hs : m.blocks 2 = m0.blocks 2 := kept 2 _ (by rfl) (by decide) rfl
    refine ⟨2, _, rfl, hs, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    exact congrArg MemByte.byte (str_nul_at_end BuildOptionsString)

end Libssh2.Proof
