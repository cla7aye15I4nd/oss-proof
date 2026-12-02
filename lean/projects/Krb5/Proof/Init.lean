import Krb5.Safety
import VCGen.Call

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Krb5.Proof

open C99 Machine C99.Sem C99.Spec Krb5.Spec Krb5.ErrorTableName

abbrev charSetTy : CTy := .array (.const_ (.int .i8)) (some 64)
abbrev bufTy : CTy := .array (.int .i8) (some 6)
abbrev constCharPtrTy : CTy := .ptr (.const_ (.int .i8))
abbrev charPtrTy : CTy := .ptr (.int .i8)

private abbrev baseProg := progOfTUs Krb5.contractedFiles

private theorem charSet_len : EtCharSet.utf8ByteSize = 63 := rfl

private theorem charSet_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy etNameTU_global_char_set.ty etNameTU_global_char_set.init?)) = 64 := by
  simp [baseProg, etNameTU_global_char_set, resolveDeclTy, sizeofTy, IntKind.bytes]
  decide

private theorem charSet_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy etNameTU_global_char_set.ty etNameTU_global_char_set.init?)) = 1 := by
  simp [baseProg, etNameTU_global_char_set, resolveDeclTy, alignofTy, IntKind.align]
  decide

private def charSetInitBytes : List MemByte :=
  (List.range EtCharSet.utf8ByteSize).map (fun i => MemByte.byte ((EtCharSet.toUTF8[i]?).getD 0)) ++
    [.byte 0]

private theorem charSetInitBytes_len : charSetInitBytes.length = 64 := by
  simp [charSetInitBytes, charSet_len]

private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2

private abbrev charSetAllocMem (e g : UInt64) (he : e.toNat % 4 = 0) :=
  ((errnoMem e he).alloc 64 1 .rw .global g (fun _ => .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2

private def charSetWrittenMem (e g : UInt64) (he : e.toNat % 4 = 0) : Mem :=
  ((charSetAllocMem e g he).writeBytes 1 0 charSetInitBytes).get (by
    have hb : (charSetAllocMem e g he).blocks 1 =
        some ⟨64, 1, .rw, .global, g, (fun _ => .byte 0), by decide, by decide, Nat.mod_one _⟩ := rfl
    have hin : Mem.inBounds
        ⟨64, 1, .rw, .global, g, (fun _ => .byte 0), by decide, by decide, Nat.mod_one _⟩
        0 charSetInitBytes.length = true := by
      rw [charSetInitBytes_len]; simp [Mem.inBounds]
    obtain ⟨m', hm'⟩ := C99.Proof.writeBytes_eq_some hb rfl hin
    simp [hm'])

private def charSetRoMem (e g : UInt64) (he : e.toNat % 4 = 0) : Mem :=
  let m2 := charSetWrittenMem e g he
  { m2 with
    blocks := fun x => if x == 1 then (m2.blocks 1).map ({ · with perm := .ro }) else m2.blocks x
    fresh := fun x hx => by
      by_cases hxb : x == 1
      · have heq : x = 1 := beq_iff_eq.mp hxb
        subst heq
        simp [m2.fresh 1 hx]
      · simp [hxb, m2.fresh x hx] }

private abbrev initMem (e g s : UInt64) (he : e.toNat % 4 = 0) : Mem :=
  ((charSetRoMem e g he).alloc 6 1 .rw .global s (fun _ => .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2

private abbrev initEnv : Env := [("char_set", 1, charSetTy), ("errno", 0, .int .i32)]

private abbrev linked : Prog := { baseProg with
  globalEnv := initEnv
  fnStatics := fun k => ([("error_table_name", ([("buf", 2, bufTy)] : Env)),
    ("error_table_name_r", ([] : Env))].lookup k).getD [] }

private theorem writeBytes_charSet (e g : UInt64) (he : e.toNat % 4 = 0) :
    (charSetAllocMem e g he).writeBytes 1 0 charSetInitBytes = some (charSetWrittenMem e g he) := by
  unfold charSetWrittenMem
  exact (Option.some_get _).symm

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Krb5.contractedFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        some (linked, initEnv, initMem eb (gb 0) (sb 0) he, { errnoBlk := 0 })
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
          (errnoMem eb he) gb str 0 0 etNameTU_global_char_set
        pure ([("char_set", b, ty), ("errno", 0, .int .i32)], m, ns))
      arg 1
      unfold allocVarInit
      dsimp only
      arg 1
      rw [charSet_size, charSet_align]
      change (if _h : (gb 0).toNat % 1 = 0 then some (1, charSetAllocMem eb (gb 0) he) else none)
      rw [dite_eq_left (Nat.mod_one _)]
    have hwrite : writeInitVal baseProg [("errno", 0, .int .i32)] (charSetAllocMem eb (gb 0) he)
        str 1 0 charSetTy (.expr (.strLit EtCharSet)) 0 =
        some (charSetWrittenMem eb (gb 0) he, 0) := by
      unfold writeInitVal
      simp only [CTy.unqual, charSetTy]
      change ((charSetAllocMem eb (gb 0) he).writeBytes 1 0 charSetInitBytes).map (·, 0) = _
      rw [writeBytes_charSet eb (gb 0) he]
      rfl
    conv =>
      lhs
      dsimp only [bind, Option.bind, etNameTU_global_char_set, resolveDeclTy]
      rw (config := { transparency := .all }) [hwrite]
    have hstat1 : collectFnStatics etNameTU_fn_error_table_name_r.body = [] := by cbv
    have hstat2 : collectFnStatics etNameTU_fn_error_table_name.body =
        [{ name := "buf", ty := bufTy, init? := none, isStatic := true }] := by cbv
    have hbuf_sz : max 1 (sizeofTy baseProg.tags (resolveDeclTy bufTy none)) = 6 := by
      simp [baseProg, bufTy, resolveDeclTy, sizeofTy, IntKind.bytes]; decide
    have hbuf_al : max 1 (alignofTy baseProg.tags (resolveDeclTy bufTy none)) = 1 := by
      simp [baseProg, bufTy, resolveDeclTy, alignofTy, IntKind.align]; decide
    have hbuf_alloc : allocVarInit baseProg initEnv (charSetRoMem eb (gb 0) he) sb str 0 0
        { name := "buf", ty := bufTy, init? := none, isStatic := true } =
        some (2, bufTy, initMem eb (gb 0) (sb 0) he, 0) := by
      unfold allocVarInit
      dsimp only
      rw [hbuf_sz, hbuf_al]
      have hro : bufTy.isReadOnly = false := rfl
      conv =>
        lhs
        arg 1
        change (if _h : (sb 0).toNat % 1 = 0 then some (2, initMem eb (gb 0) (sb 0) he) else none)
        rw [dite_eq_left (Nat.mod_one _)]
      simp only [bind, Option.bind, pure, Pure.pure, resolveDeclTy, hro,
        Bool.false_eq_true, ↓reduceIte]
    change (initProg.initStatics sb str baseProg initEnv 0 0 (charSetRoMem eb (gb 0) he) []
      [etNameTU_fn_error_table_name_r, etNameTU_fn_error_table_name] >>= _) = _
    rw [initProg.initStatics.eq_def]
    dsimp only
    rw [hstat1]
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    rw [initProg.initStatics.eq_def]
    dsimp only
    rw [hstat2]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    rw [hbuf_alloc]
    dsimp only
    rw [initProg.initStatics.eq_def]
    rfl
  · rfl

theorem init_exists : ∃ gb sb str eb, (initProg Krb5.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  rw [init_eq]
  rfl

private theorem charSet_block_eq (e g s : UInt64) (he : e.toNat % 4 = 0) :
    ∃ blk, (initMem e g s he).blocks 1 = some blk ∧
      blk.kind = .global ∧ blk.perm = .ro ∧ blk.size = 64 ∧
      (∀ i < 63, blk.bytes i = .byte ((EtCharSet.toUTF8[i]?).getD 0)) ∧
      blk.bytes 63 = .byte 0 := by
  have hwr := writeBytes_charSet e g he
  have hnb : (charSetRoMem e g he).nextBlock = 2 := by
    change (charSetWrittenMem e g he).nextBlock = 2
    rw [C99.Proof.writeBytes_nextBlock hwr]
    rfl
  have hne : (1 : BlockId) ≠ (charSetRoMem e g he).nextBlock := by rw [hnb]; decide
  have hinit1 : (initMem e g s he).blocks 1 = (charSetRoMem e g he).blocks 1 :=
    C99.Proof.alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne
  have hro1 : (charSetRoMem e g he).blocks 1 =
      ((charSetWrittenMem e g he).blocks 1).map ({ · with perm := .ro }) := by
    simp [charSetRoMem]
  have halloc1 : (charSetAllocMem e g he).blocks 1 =
      some ⟨64, 1, .rw, .global, g, (fun _ => .byte 0), by decide, by decide, Nat.mod_one _⟩ := rfl
  have hw1 := C99.Proof.writeBytes_blocks_eq halloc1 hwr
  have h1 : (initMem e g s he).blocks 1 = some
      { (⟨64, 1, .rw, .global, g,
          (fun i => if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + charSetInitBytes.length
            then charSetInitBytes[i - (0 : Int64).toInt.toNat]?.getD .undef
            else .byte 0),
          by decide, by decide, Nat.mod_one _⟩ : Block) with perm := .ro } := by
    rw [hinit1, hro1, hw1]; rfl
  refine ⟨_, h1, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hcond : (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + charSetInitBytes.length := by
      rw [charSetInitBytes_len]; change 0 ≤ i ∧ i < 0 + 64; omega
    dsimp only
    split
    · simp only [Int64.toInt_zero, Int.toNat_zero, Nat.sub_zero]
      unfold charSetInitBytes
      rw [List.getElem?_append_left (by simp [charSet_len]; omega)]
      rw [List.getElem?_map, List.getElem?_range (by rw [charSet_len]; exact hi)]
      rfl
    · contradiction
  · have hcond : (0 : Int64).toInt.toNat ≤ 63 ∧ 63 < (0 : Int64).toInt.toNat + charSetInitBytes.length := by
      rw [charSetInitBytes_len]; decide
    dsimp only
    split
    · simp only [Int64.toInt_zero, Int.toNat_zero, Nat.sub_zero]
      unfold charSetInitBytes
      rw [List.getElem?_append_right (by simp [charSet_len])]
      simp [charSet_len]
    · contradiction

private theorem buf_block_eq (e g s : UInt64) (he : e.toNat % 4 = 0) :
    ∃ blk, (initMem e g s he).blocks 2 = some blk ∧
      blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 6 := by
  have hwr := writeBytes_charSet e g he
  have hnb : (charSetRoMem e g he).nextBlock = 2 := by
    change (charSetWrittenMem e g he).nextBlock = 2
    rw [C99.Proof.writeBytes_nextBlock hwr]
    rfl
  refine ⟨⟨6, 1, .rw, .global, s, (fun _ => .byte 0), by decide, by decide, Nat.mod_one _⟩,
    ?_, rfl, rfl, rfl⟩
  rw [← hnb]
  exact C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _

/-- Complete initialization facts for `Krb5.contractedFiles`. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Krb5.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "error_table_name_r" = some etNameTU_fn_error_table_name_r ∧
    prog.fnProtos "error_table_name_r" =
      some (etNameTU_fn_error_table_name_r.retTy, [.int .u64, charPtrTy], false) ∧
    prog.fns "error_table_name" = some etNameTU_fn_error_table_name ∧
    prog.fnProtos "error_table_name" =
      some (etNameTU_fn_error_table_name.retTy, [.int .u64], false) ∧
    (prog.fnStatics "error_table_name_r" ++ prog.globalEnv).lookup "char_set" = some (1, charSetTy) ∧
    (prog.fnStatics "error_table_name" ++ prog.globalEnv).lookup "buf" = some (2, bufTy) ∧
    (prog.fnStatics "error_table_name" ++ prog.globalEnv).lookup "error_table_name_r" = none ∧
    enumConst? prog.tags "error_table_name_r" = none ∧
    LibGlobals os0.errnoBlk m0 m0 ∧
    StaticBufs os0.errnoBlk m0 2 ∧
    (∀ m, LibGlobals os0.errnoBlk m0 m →
      ∃ blk, m.blocks 1 = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ blk.size = 64 ∧
        (∀ i < 63, blk.bytes i = .byte ((EtCharSet.toUTF8[i]?).getD 0)) ∧
        blk.bytes 63 = .byte 0) ∧
    (∀ m, LibGlobals os0.errnoBlk m0 m →
      ∃ blk, m.blocks 2 = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 6) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  cases hi
  obtain ⟨cblk, hc1, hck, hcp, hcsz, hcbytes, hcnul⟩ := charSet_block_eq eb (gb 0) (sb 0) he
  obtain ⟨bblk, hb2, hbk, hbp, hbsz⟩ := buf_block_eq eb (gb 0) (sb 0) he
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cbv, ?_, ?_, ?_, ?_⟩
  · intro b blk hmb _ _
    exact ⟨fun _ => hmb, fun hpw => ⟨blk, hmb, ‹_›, hpw, rfl⟩⟩
  · exact ⟨by decide, bblk, hb2, hbk, hbp⟩
  · intro m hlg
    have h1 := (hlg 1 cblk hc1 (by decide) hck).1 hcp
    exact ⟨cblk, h1, hck, hcp, hcsz, hcbytes, hcnul⟩
  · intro m hlg
    obtain ⟨blk', h2, hk', hp', hsz'⟩ := (hlg 2 bblk hb2 (by decide) hbk).2 hbp
    exact ⟨blk', h2, hk', hp', hsz'.trans hbsz⟩

end Krb5.Proof
