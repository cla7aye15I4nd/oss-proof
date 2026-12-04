import Rtmpdump.Safety
import Rtmpdump.Proof.ParsePlaypath
import Rtmpdump.Proof.ParseURL
import Rtmpdump.Proof.Amf.Init
import Rtmpdump.Proof.Amf.Decode
import Rtmpdump.Proof.Amf.Props
import Rtmpdump.Proof.Amf.Codec
import Rtmpdump.Proof.Amf.StringsAndLookup
import Rtmpdump.Proof.Rtmp.Init
import Rtmpdump.Proof.Rtmp.Core
import C99.Proof.GlobalBindings
import VCGen.AutoCore
import VCGen.Call
import VCGen.Solve
import Rtmpdump.Proof.Inferred

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Rtmpdump.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Rtmpdump.Spec Rtmpdump.Log
  Rtmpdump.Hashswf Rtmpdump.Parseurl Rtmpdump.Amf Rtmpdump.Rtmp Rtmpdump.External.Strings

/-! ## 1. Program Initialization Helpers -/

private abbrev baseProg : Prog := progOfTUs Rtmpdump.contractedFiles
private abbrev logTags : TypeEnv := Amf.baseTags

private theorem initStatics_mem_eq_of_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fns : List FnDef}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m')) :
    m' = m := by
  induction fns generalizing idx ns m acc acc' m' with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
      exact hinit.2.symm
  | cons f rest ih =>
      unfold initProg.initStatics at hinit
      rw [hstat f (.head _)] at hinit
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
      exact ih (fun g hg => hstat g (.tail _ hg)) hinit

private theorem initStatics_some_of_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m : Mem} {acc : List (String × Env)} {fns : List FnDef}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = []) :
    ∃ acc' m', initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m') := by
  induction fns generalizing idx ns m acc with
  | nil => exact ⟨acc, m, rfl⟩
  | cons f rest ih =>
      unfold initProg.initStatics
      rw [hstat f (.head _)]
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
      exact ih (fun g hg => hstat g (.tail _ hg))

private theorem all_fn_statics_nil :
    ∀ f ∈ ((Rtmpdump.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none),
      collectFnStatics f.body = [] := by
  have hall : (((Rtmpdump.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none).all
      fun f => (collectFnStatics f.body).isEmpty) = true := by cbv
  intro f hf
  have h := List.all_eq_true.mp hall f hf
  cases hcs : collectFnStatics f.body with
  | nil => rfl
  | cons _ _ => rw [hcs] at h; cases h

private theorem mem_isAligned_zero (blk : Block) : Mem.isAligned blk 0 blk.align = true := by
  unfold Mem.isAligned
  have h0 : (0 : Int64).toInt = 0 := rfl
  simp only [h0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨Int.le_refl 0, blk.alignPos⟩, by simpa using blk.baseAligned⟩

private theorem mem_inBounds_zero (blk : Block) : Mem.inBounds blk 0 blk.size = true := by
  rw [inBounds_iff]
  have h0 : (0 : Int64).toInt = 0 := rfl
  simp [h0]

private theorem allocChecked_zero_some {m : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {init : Nat → MemByte} (hsz : sz < ptrDiffLimit) (hal : 0 < al) :
    ∃ bid m', allocChecked m sz al perm kind 0 init = some (bid, m') := by
  have hba : (0 : UInt64).toNat % al = 0 := Nat.zero_mod al
  refine ⟨(m.alloc sz al perm kind 0 init hsz hal hba).1,
    (m.alloc sz al perm kind 0 init hsz hal hba).2, ?_⟩
  unfold allocChecked
  simp only [hsz, hal, hba, ↓reduceDIte]

private theorem allocChecked_block_prop {m m' : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (h : allocChecked m sz al perm kind ba init = some (bid, m')) :
    bid = m.nextBlock ∧
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = kind ∧ blk.perm = perm ∧
      blk.size = sz ∧ blk.align = al := by
  unfold allocChecked at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, ⟨sz, al, perm, kind, ba, init, ‹_›, ‹_›, ‹_›⟩, ?_, rfl, rfl, rfl, rfl⟩
        simp
      · cases h
    · cases h
  · cases h

private theorem writeBytes_block_prop {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧
      blk'.size = blk.size ∧ blk'.align = blk.align :=
  ⟨_, writeBytes_blocks_eq hb hw, rfl, rfl, rfl, rfl⟩

private theorem bitvec_ofInt_u32_toNat (bv : BitVec 32) :
    BitVec.ofInt 32 (bv.toNat : Int) = bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : bv.toNat < 2 ^ 32 := bv.isLt
  change ((bv.toNat : Int) % (2 ^ 32 : Int)).toNat = bv.toNat
  omega

private theorem encodeInt_u32_length (bv : BitVec 32) :
    (Mem.encodeInt .u32 bv).length = 4 := by
  change (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)).length = IntKind.u32.bytes
  exact encodeInt_length .u32 bv

private theorem readVal_writeVal_logLevel (tags : TypeEnv) {m m' : Mem} {b : BlockId}
    {blk : Block} (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hsz : blk.size = 4) (hal : blk.align = 4) (bv : BitVec 32)
    (hw : Sem.writeVal m b 0 logLevelTy (.int .u32 bv) = some m') :
    Sem.readVal tags m' b 0 logLevelTy = some (.int .u32 bv) ∧
    (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = .rw ∧
      blk'.size = 4 ∧ blk'.align = 4 := by
  unfold Sem.writeVal at hw
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
    hb, CTy.unqual, CTy.intKind?, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    IntKind.bits, bitvec_ofInt_u32_toNat] at hw
  have hal4 : Mem.isAligned blk 0 IntKind.u32.align = true := by
    have : IntKind.u32.align = blk.align := by rw [hal]; rfl
    rw [this]; exact mem_isAligned_zero blk
  simp only [hal4, guard_true] at hw
  have hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x := fun x hx => writeBytes_blocks_ne hw hx
  obtain ⟨blk', hb', hk', hp', hsz', hal'⟩ := writeBytes_block_prop hb hw
  have hal4' : Mem.isAligned blk' 0 IntKind.u32.align = true := by
    have : IntKind.u32.align = blk'.align := by rw [hal', hal]; rfl
    rw [this]; exact mem_isAligned_zero blk'
  have hrd : m'.readBytes b 0 IntKind.u32.bytes = some (Mem.encodeInt .u32 bv) := by
    have h0 := readBytes_writeBytes_same hb hw
    rwa [encodeInt_u32_length] at h0
  refine ⟨?_, hne, ⟨blk', hb', hk', hp' ▸ hp, hsz' ▸ hsz, hal' ▸ hal⟩⟩
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb', hal4', guard_true,
    hrd, pure, Pure.pure]
  have hdec : Mem.decodeInt .u32 (Mem.encodeInt .u32 bv) = some bv :=
    decodeInt_encodeInt .u32 bv
  rw [hdec]

private theorem writeVal_logLevel_some {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 4) (hal : blk.align = 4)
    (bv : BitVec 32) :
    ∃ m', Sem.writeVal m b 0 logLevelTy (.int .u32 bv) = some m' := by
  have hal4 : Mem.isAligned blk 0 IntKind.u32.align = true := by
    have : IntKind.u32.align = blk.align := by rw [hal]; rfl
    rw [this]; exact mem_isAligned_zero blk
  have hin4 : Mem.inBounds blk 0 (Mem.encodeInt .u32 bv).length = true := by
    rw [encodeInt_u32_length, ← hsz]; exact mem_inBounds_zero blk
  obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hp hin4
  refine ⟨m', ?_⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
    hb, CTy.unqual, CTy.intKind?, hal4, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    IntKind.bits, bitvec_ofInt_u32_toNat, hm']

private theorem writeVal_readVal_filePtr (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 8) (hal : blk.align = 8)
    {v : Val} (hv : ValHasCTy filePtrTy v) :
    ∃ m', Sem.writeVal m b 0 filePtrTy v = some m' ∧
      Sem.readVal tags m' b 0 filePtrTy = some v ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = .rw ∧
        blk'.size = 8 ∧ blk'.align = 8 := by
  have hal8 : Mem.isAligned blk 0 8 = true := by rw [← hal]; exact mem_isAligned_zero blk
  have hin8 : Mem.inBounds blk 0 8 = true := by rw [← hsz]; exact mem_inBounds_zero blk
  simp only [ValHasCTy, filePtrTy, CTy.unqual] at hv
  rcases hv with rfl | ⟨pb, poff, rfl⟩
  · have hin : Mem.inBounds blk 0 Mem.encodeNull.length = true := by simpa using hin8
    obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp hin
    obtain ⟨blk', hb', hk', hp', hsz', hal'⟩ := writeBytes_block_prop hb hw
    have hal8' : Mem.isAligned blk' 0 8 = true := by rw [← hal, ← hal']; exact mem_isAligned_zero blk'
    have hrd : m'.readBytes b 0 8 = some Mem.encodeNull := by
      simpa using readBytes_writeBytes_same hb hw
    refine ⟨m', ?_, ?_, fun x hx => writeBytes_blocks_ne hw hx,
      ⟨blk', hb', hk', hp' ▸ hp, hsz' ▸ hsz, hal' ▸ hal⟩⟩
    · unfold Sem.writeVal
      simp only [filePtrTy, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
        hb, CTy.unqual, hal8, pointerValueBytes, hw]
    · unfold Sem.readVal
      simp only [filePtrTy, CTy.unqual, bind, Option.bind, hb', hal8', guard_true, hrd,
        decodePtr_encodeNull, pure, Pure.pure]
  · have hin : Mem.inBounds blk 0 (Mem.encodePtr pb poff).length = true := by simpa using hin8
    obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp hin
    obtain ⟨blk', hb', hk', hp', hsz', hal'⟩ := writeBytes_block_prop hb hw
    have hal8' : Mem.isAligned blk' 0 8 = true := by rw [← hal, ← hal']; exact mem_isAligned_zero blk'
    have hrd : m'.readBytes b 0 8 = some (Mem.encodePtr pb poff) := by
      simpa using readBytes_writeBytes_same hb hw
    refine ⟨m', ?_, ?_, fun x hx => writeBytes_blocks_ne hw hx,
      ⟨blk', hb', hk', hp' ▸ hp, hsz' ▸ hsz, hal' ▸ hal⟩⟩
    · unfold Sem.writeVal
      simp only [filePtrTy, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
        hb, CTy.unqual, hal8, pointerValueBytes, hw]
    · unfold Sem.readVal
      simp only [filePtrTy, CTy.unqual, bind, Option.bind, hb', hal8', guard_true, hrd,
        decodePtr_encodePtr, pure, Pure.pure]

private theorem writeVal_readVal_cbFnPtr (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 8) (hal : blk.align = 8)
    {v : Val} (hv : ValHasCTy cbFnPtrTy v) :
    ∃ m', Sem.writeVal m b 0 cbFnPtrTy v = some m' ∧
      Sem.readVal tags m' b 0 cbFnPtrTy = some v ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = .rw ∧
        blk'.size = 8 ∧ blk'.align = 8 := by
  have hal8 : Mem.isAligned blk 0 8 = true := by rw [← hal]; exact mem_isAligned_zero blk
  have hin8 : Mem.inBounds blk 0 8 = true := by rw [← hsz]; exact mem_inBounds_zero blk
  simp only [ValHasCTy, cbFnPtrTy, CTy.unqual] at hv
  rcases hv with rfl | ⟨sym, rfl⟩
  · have hin : Mem.inBounds blk 0 Mem.encodeNull.length = true := by simpa using hin8
    obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp hin
    obtain ⟨blk', hb', hk', hp', hsz', hal'⟩ := writeBytes_block_prop hb hw
    have hal8' : Mem.isAligned blk' 0 8 = true := by rw [← hal, ← hal']; exact mem_isAligned_zero blk'
    have hrd : m'.readBytes b 0 8 = some Mem.encodeNull := by
      simpa using readBytes_writeBytes_same hb hw
    refine ⟨m', ?_, ?_, fun x hx => writeBytes_blocks_ne hw hx,
      ⟨blk', hb', hk', hp' ▸ hp, hsz' ▸ hsz, hal' ▸ hal⟩⟩
    · unfold Sem.writeVal
      simp only [cbFnPtrTy, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
        hb, CTy.unqual, hal8, pointerValueBytes, hw]
    · unfold Sem.readVal
      simp only [cbFnPtrTy, CTy.unqual, bind, Option.bind, hb', hal8', guard_true, hrd,
        decodePtr_encodeNull, pure, Pure.pure]
  · have hin : Mem.inBounds blk 0 (Mem.encodeFnPtr sym).length = true := by simpa using hin8
    obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp hin
    obtain ⟨blk', hb', hk', hp', hsz', hal'⟩ := writeBytes_block_prop hb hw
    have hal8' : Mem.isAligned blk' 0 8 = true := by rw [← hal, ← hal']; exact mem_isAligned_zero blk'
    have hrd : m'.readBytes b 0 8 = some (Mem.encodeFnPtr sym) := by
      simpa using readBytes_writeBytes_same hb hw
    refine ⟨m', ?_, ?_, fun x hx => writeBytes_blocks_ne hw hx,
      ⟨blk', hb', hk', hp' ▸ hp, hsz' ▸ hsz, hal' ▸ hal⟩⟩
    · unfold Sem.writeVal
      simp only [cbFnPtrTy, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
        hb, CTy.unqual, hal8, pointerValueBytes, hw]
    · unfold Sem.readVal
      simp only [cbFnPtrTy, CTy.unqual, bind, Option.bind, hb', hal8', guard_true, hrd,
        decodePtr_encodeFnPtr, pure, Pure.pure]

/-! ## 2. Unpacking `initProg` for `Rtmpdump.contractedFiles` -/

private def LogInit (prog : Prog) (env : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  prog.tags = logTags ∧
  prog.globalEnv = env ∧
  prog.fns = baseProg.fns ∧
  prog.fnProtos = baseProg.fnProtos ∧
  (∀ fn, prog.fnStatics fn = []) ∧
  os0.errnoBlk = 0 ∧
  (∀ k, k ∉ Amf.allGlobalNames → env.lookup k = none) ∧
  ∃ b_dbg blk_dbg b_fmsg blk_fmsg b_cb blk_cb,
    (b_dbg ≠ 0 ∧ env.lookup "RTMP_debuglevel" = some (b_dbg, logLevelTy) ∧
     m0.blocks b_dbg = some blk_dbg ∧ blk_dbg.kind = .global ∧ blk_dbg.perm = .rw ∧
     blk_dbg.size = 4 ∧ blk_dbg.align = 4 ∧
     Sem.readVal logTags m0 b_dbg 0 logLevelTy = some (.int .u32 1#32)) ∧
    (b_fmsg ≠ 0 ∧ env.lookup "fmsg" = some (b_fmsg, filePtrTy) ∧
     m0.blocks b_fmsg = some blk_fmsg ∧ blk_fmsg.kind = .global ∧ blk_fmsg.perm = .rw ∧
     blk_fmsg.size = 8 ∧ blk_fmsg.align = 8) ∧
    (b_cb ≠ 0 ∧ env.lookup "cb" = some (b_cb, cbFnPtrTy) ∧
     m0.blocks b_cb = some blk_cb ∧ blk_cb.kind = .global ∧ blk_cb.perm = .rw ∧
     blk_cb.size = 8 ∧ blk_cb.align = 8)

private theorem initGlobs_lookup_none {base strBase : Nat → UInt64} {prog : Prog} {idx ns ns' : Nat}
    {m m' : Mem} {env env' : Env} {gs : List (Linkage × VarDecl)} {k : String}
    (henv : env.lookup k = none)
    (hgs : ∀ g ∈ gs, g.2.name ≠ k)
    (h : initProg.initGlobs base strBase prog idx ns env m gs = some (env', m', ns')) :
    env'.lookup k = none := by
  induction gs generalizing idx ns m env with
  | nil =>
    simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact henv
  | cons g rest ih =>
    unfold initProg.initGlobs at h
    split at h
    · exact ih henv (fun x hx => hgs x (.tail _ hx)) h
    · cases ha : allocVarInit prog env m base strBase idx ns g.2 with
      | none => rw [ha] at h; cases h
      | some r =>
        rcases r with ⟨bid, ty, m1, ns1⟩
        rw [ha] at h; dsimp only at h
        have hne : (k == g.2.name) = false := beq_false_of_ne (fun heq => hgs g (.head _) heq.symm)
        have henv1 : ((g.2.name, bid, ty) :: env).lookup k = none := by
          simp only [List.lookup, hne]; exact henv
        exact ih henv1 (fun x hx => hgs x (.tail _ hx)) h

private theorem enumConst_RTMP_LOGERROR : enumConst? logTags "RTMP_LOGERROR" = some 1 := by cbv

private theorem fnProto_rtmp_log_default :
    baseProg.fnProtos "rtmp_log_default" =
      some (.void, [.int .i32, .ptr (.const_ (.int .i8)), .vaList], false) := by
  dsimp only [baseProg, progOfTUs]; cbv

private theorem baseProg_globals_eq :
    baseProg.globals =
      [(.export_, logTU_global_RTMP_debuglevel),
       (.static_, logTU_global_neednl),
       (.static_, logTU_global_fmsg),
       (.static_, logTU_global_cb),
       (.static_, logTU_global_levels),
       (.static_, logTU_global_hexdig),
       (.static_, amfTU_global_AMFProp_Invalid),
       (.static_, amfTU_global_AMFObj_Invalid),
       (.static_, amfTU_global_AV_empty)] ++
      tuOwnGlobals Rtmp.rtmpTU.items := by
  dsimp only [baseProg, progOfTUs]; rfl

private theorem all_globals_in_names :
    baseProg.globals.all (fun g => g.2.name ∈ Amf.allGlobalNames) = true := by
  decide

private theorem allocVarInit_dbg {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (he_none : e.lookup "RTMP_LOGERROR" = none)
    (ha : allocVarInit baseProg e mem base strBase i n logTU_global_RTMP_debuglevel = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = logLevelTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      blk.size = 4 ∧ blk.align = 4 ∧
      Sem.readVal logTags mm bid 0 logLevelTy = some (.int .u32 1#32) := by
  rw [allocVarInit.eq_1] at ha
  simp only [logTU_global_RTMP_debuglevel, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy logTags logLevelTy) = 4 := by cbv
  have hal : max 1 (alignofTy logTags logLevelTy) = 4 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 4 4 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1⟩ := allocChecked_block_prop hc
    dsimp only at ha
    have hw_eq : writeInitVal baseProg e m1 strBase mem.nextBlock 0 logLevelTy
        (.expr (.var "RTMP_LOGERROR")) n =
        (Sem.writeVal m1 mem.nextBlock 0 logLevelTy (.int .u32 1#32)).map (·, n) := by
      unfold writeInitVal
      simp only [logLevelTy, evalConstExpr, Amf.baseProg_tags_eq, he_none, enumConst_RTMP_LOGERROR,
        CTy.stripConst, bind, Option.bind]
      change (Sem.writeVal m1 mem.nextBlock 0 logLevelTy (Sem.ofIntCast .i32 1)).map (·, n) = _
      unfold Sem.writeVal
      simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
        hb1, CTy.unqual, CTy.intKind?]
      have h1i : valAsInt? (Sem.ofIntCast .i32 1) = some (.i32, 1) := by decide
      have h1u : valAsInt? (.int .u32 1#32) = some (.u32, 1) := by decide
      simp [h1i, h1u]
    rw [hw_eq] at ha
    cases hwr : Sem.writeVal m1 mem.nextBlock 0 logLevelTy (.int .u32 1#32) with
    | none => rw [hwr] at ha; cases ha
    | some m2 =>
      rw [hwr] at ha
      have hro : logLevelTy.isReadOnly = false := rfl
      simp only [Option.map_some, hro, Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
      obtain ⟨hrd, _, blk2, hb2, hk2, hp2, hsz2, hal2⟩ :=
        readVal_writeVal_logLevel logTags hb1 hp1 hsz1 hal1 1#32 hwr
      exact ⟨hne0, rfl, blk2, hb2, hk2 ▸ hk1, hp2, hsz2, hal2, hrd⟩

private theorem allocVarInit_fmsg {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (ha : allocVarInit baseProg e mem base strBase i n logTU_global_fmsg = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = filePtrTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      blk.size = 8 ∧ blk.align = 8 := by
  rw [allocVarInit.eq_1] at ha
  simp only [logTU_global_fmsg, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy logTags filePtrTy) = 8 := by cbv
  have hal : max 1 (alignofTy logTags filePtrTy) = 8 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 8 8 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1⟩ := allocChecked_block_prop hc
    have hro : filePtrTy.isReadOnly = false := rfl
    simp only [hro, Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    exact ⟨hne0, rfl, blk1, hb1, hk1, hp1, hsz1, hal1⟩

private theorem allocVarInit_cb {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (he_none : e.lookup "rtmp_log_default" = none)
    (ha : allocVarInit baseProg e mem base strBase i n logTU_global_cb = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = cbFnPtrTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      blk.size = 8 ∧ blk.align = 8 := by
  rw [allocVarInit.eq_1] at ha
  simp only [logTU_global_cb, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy logTags cbFnPtrTy) = 8 := by cbv
  have hal : max 1 (alignofTy logTags cbFnPtrTy) = 8 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 8 8 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1⟩ := allocChecked_block_prop hc
    dsimp only at ha
    have henum_none : enumConst? logTags "rtmp_log_default" = none := by cbv
    have hw_eq : writeInitVal baseProg e m1 strBase mem.nextBlock 0 cbFnPtrTy
        (.expr (.var "rtmp_log_default")) n =
        (Sem.writeVal m1 mem.nextBlock 0 cbFnPtrTy (.fnPtr "rtmp_log_default")).map (·, n) := by
      unfold writeInitVal
      simp only [cbFnPtrTy, evalConstExpr, Amf.baseProg_tags_eq, he_none, henum_none,
        fnProto_rtmp_log_default, CTy.stripConst, Option.map_some, bind, Option.bind]
    rw [hw_eq] at ha
    have hv : ValHasCTy cbFnPtrTy (.fnPtr "rtmp_log_default") := Or.inr ⟨"rtmp_log_default", rfl⟩
    obtain ⟨m2, hwr, _, _, blk2, hb2, hk2, hp2, hsz2, hal2⟩ :=
      writeVal_readVal_cbFnPtr logTags hb1 hp1 hsz1 hal1 hv
    rw [hwr] at ha
    have hro : cbFnPtrTy.isReadOnly = false := rfl
    simp only [Option.map_some, hro, Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    exact ⟨hne0, rfl, blk2, hb2, hk2 ▸ hk1, hp2, hsz2, hal2⟩

private theorem writeInitList_strPtrs_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {idx ns : Nat} {strs : List String}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 48) (hal : blk.align = 8)
    (hbound : idx + strs.length ≤ 6)
    (hstrs : ∀ s ∈ strs, s.utf8ByteSize + 1 < ptrDiffLimit) :
    ∃ m' ns', writeInitList baseProg e m (fun _ => 0) b 0 (.ptr (.const_ (.int .i8))) idx
      (strs.map fun s => .expr (.strLit s)) ns = some (m', ns') := by
  induction strs generalizing m blk idx ns with
  | nil => exact ⟨m, ns, rfl⟩
  | cons s rest ih =>
    unfold writeInitList
    have hesz : sizeofTy logTags (.ptr (.const_ (.int .i8))) = 8 := by cbv
    dsimp only [List.map, bind, Option.bind]
    rw [Amf.baseProg_tags_eq, hesz]
    have hslen : s.utf8ByteSize + 1 < ptrDiffLimit := hstrs s (.head _)
    obtain ⟨sb, m1, hsalloc⟩ := allocChecked_zero_some (m := m) (sz := s.utf8ByteSize + 1) (al := 1)
      (perm := .ro) (kind := .global) (init := fun i => .byte ((s.toUTF8[i]?).getD 0)) hslen (by decide)
    have hb1 : m1.blocks b = some blk := by
      have hne : b ≠ m.nextBlock := Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hb)
      unfold allocChecked at hsalloc
      simp only [hslen, Nat.zero_lt_one, Nat.mod_one, ↓reduceDIte, Option.some.injEq] at hsalloc
      obtain ⟨_, rfl⟩ := hsalloc
      simp [hne, hb]
    have hlt : idx < 6 := by simp at hbound; omega
    let off : Int64 := Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (8 : Nat))
    have hoff_toInt : off.toInt = (idx * 8 : Int) := by
      change (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (8 : Nat))).toInt = (idx * 8 : Int)
      match idx, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    have hal8 : Mem.isAligned blk off 8 = true := by
      unfold Mem.isAligned
      simp only [hoff_toInt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      have hba : blk.baseAddr.toNat % 8 = 0 := hal ▸ blk.baseAligned
      refine ⟨⟨by omega, by decide⟩, ?_⟩
      have : ((idx * 8 : Int)).toNat = idx * 8 := by omega
      rw [this]
      omega
    have hin8 : Mem.inBounds blk off (Mem.encodePtr sb 0).length = true := by
      rw [encodePtr_length, inBounds_iff, hoff_toInt, hsz]
      omega
    obtain ⟨m2, hwr⟩ := writeBytes_eq_some hb1 hp hin8
    obtain ⟨blk2, hb2, _, hp2, hsz2, hal2⟩ := writeBytes_block_prop hb1 hwr
    have hstep : writeInitVal baseProg e m (fun _ => 0) b off (.ptr (.const_ (.int .i8)))
        (.expr (.strLit s)) ns = some (m2, ns + 1) := by
      unfold writeInitVal evalConstExpr Sem.writeVal
      simp only [CTy.unqual, CTy.stripConst, CTy.isConst, Bool.not_false, guard_true,
        bind, Option.bind, hsalloc, hb1, hal8, pointerValueBytes, hwr, pure, Pure.pure, Option.map_some]
    rw [hstep]
    exact ih hb2 (hp2 ▸ hp) (hsz2 ▸ hsz) (hal2 ▸ hal) (by simp at hbound; omega)
      (fun t ht => hstrs t (.tail _ ht))

private theorem init_exists : ∃ gb sb str eb, (initProg Rtmpdump.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, ?_⟩
  unfold initProg
  simp only [bind, Option.bind]
  -- 0. errno
  obtain ⟨eBid, mE, herr⟩ := allocChecked_zero_some (m := Mem.empty) (sz := 4) (al := 4)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [herr]
  obtain ⟨rfl, _, _, _, _, _, _⟩ := allocChecked_block_prop herr
  have hnb0 : Mem.empty.nextBlock = 0 := rfl
  rw [hnb0]
  dsimp only
  change (initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg 0 0 [("errno", 0, .int .i32)] mE
    baseProg.globals >>= _).isSome = true
  rw [baseProg_globals_eq]
  simp only [List.cons_append, List.nil_append]
  -- 1. RTMP_debuglevel
  unfold initProg.initGlobs
  have hs1 : (([("errno", 0, .int .i32)] : Env).lookup logTU_global_RTMP_debuglevel.name).isSome = false := rfl
  simp only [hs1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hdbg_some : ∃ r1, allocVarInit baseProg [("errno", 0, .int .i32)] mE (fun _ => 0) (fun _ => 0)
      0 0 logTU_global_RTMP_debuglevel = some r1 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_RTMP_debuglevel, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind]
    have hsz : max 1 (sizeofTy logTags logLevelTy) = 4 := by cbv
    have hal : max 1 (alignofTy logTags logLevelTy) = 4 := by cbv
    rw [hsz, hal]
    obtain ⟨b1, m1, hc1⟩ := allocChecked_zero_some (m := mE) (sz := 4) (al := 4)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc1]
    obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1⟩ := allocChecked_block_prop hc1
    obtain ⟨m2, hwr⟩ := writeVal_logLevel_some hb1 hp1 hsz1 hal1 1#32
    have hw_eq : writeInitVal baseProg [("errno", 0, .int .i32)] m1 (fun _ => 0) mE.nextBlock 0
        logLevelTy (.expr (.var "RTMP_LOGERROR")) 0 = some (m2, 0) := by
      unfold writeInitVal
      simp only [evalConstExpr, Amf.baseProg_tags_eq, List.lookup, enumConst_RTMP_LOGERROR, CTy.stripConst,
        bind, Option.bind]
      change (Sem.writeVal m1 mE.nextBlock 0 logLevelTy (Sem.ofIntCast .i32 1)).map (·, 0) = _
      have heq : Sem.writeVal m1 mE.nextBlock 0 logLevelTy (Sem.ofIntCast .i32 1) =
          Sem.writeVal m1 mE.nextBlock 0 logLevelTy (.int .u32 1#32) := by
        unfold Sem.writeVal
        simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
          hb1, CTy.unqual, CTy.intKind?]
        have h1i : valAsInt? (Sem.ofIntCast .i32 1) = some (.i32, 1) := by decide
        have h1u : valAsInt? (.int .u32 1#32) = some (.u32, 1) := by decide
        simp [h1i, h1u]
      rw [heq, hwr]; rfl
    dsimp only
    rw [hw_eq]; exact ⟨_, rfl⟩
  obtain ⟨⟨b1, ty1, m1, ns1⟩, ha1⟩ := hdbg_some
  rw [ha1]; dsimp only
  -- 2. neednl
  unfold initProg.initGlobs
  let e1 : Env := (logTU_global_RTMP_debuglevel.name, b1, ty1) :: [("errno", 0, .int .i32)]
  have hs2 : (e1.lookup logTU_global_neednl.name).isSome = false := rfl
  rw [hs2]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hnl_some : ∃ r2, allocVarInit baseProg e1 m1 (fun _ => 0) (fun _ => 0) (0 + 1) ns1
      logTU_global_neednl = some r2 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_neednl, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind]
    have hsz : max 1 (sizeofTy logTags (.int .i32)) = 4 := by cbv
    have hal : max 1 (alignofTy logTags (.int .i32)) = 4 := by cbv
    rw [hsz, hal]
    obtain ⟨b2, m2, hc2⟩ := allocChecked_zero_some (m := m1) (sz := 4) (al := 4)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc2]; exact ⟨_, rfl⟩
  obtain ⟨⟨b2, ty2, m2, ns2⟩, ha2⟩ := hnl_some
  rw [ha2]; dsimp only
  -- 3. fmsg
  unfold initProg.initGlobs
  let e2 : Env := (logTU_global_neednl.name, b2, ty2) :: e1
  have hs3 : (e2.lookup logTU_global_fmsg.name).isSome = false := rfl
  rw [hs3]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hfmsg_some : ∃ r3, allocVarInit baseProg e2 m2 (fun _ => 0) (fun _ => 0) (0 + 1 + 1) ns2
      logTU_global_fmsg = some r3 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_fmsg, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind]
    have hsz : max 1 (sizeofTy logTags filePtrTy) = 8 := by cbv
    have hal : max 1 (alignofTy logTags filePtrTy) = 8 := by cbv
    rw [hsz, hal]
    obtain ⟨b3, m3, hc3⟩ := allocChecked_zero_some (m := m2) (sz := 8) (al := 8)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc3]; exact ⟨_, rfl⟩
  obtain ⟨⟨b3, ty3, m3, ns3⟩, ha3⟩ := hfmsg_some
  rw [ha3]; dsimp only
  -- 4. cb
  unfold initProg.initGlobs
  let e3 : Env := (logTU_global_fmsg.name, b3, ty3) :: e2
  have hs4 : (e3.lookup logTU_global_cb.name).isSome = false := rfl
  rw [hs4]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hcb_some : ∃ r4, allocVarInit baseProg e3 m3 (fun _ => 0) (fun _ => 0) (0 + 1 + 1 + 1) ns3
      logTU_global_cb = some r4 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_cb, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind]
    have hsz : max 1 (sizeofTy logTags cbFnPtrTy) = 8 := by cbv
    have hal : max 1 (alignofTy logTags cbFnPtrTy) = 8 := by cbv
    rw [hsz, hal]
    obtain ⟨b4, m4, hc4⟩ := allocChecked_zero_some (m := m3) (sz := 8) (al := 8)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc4]
    obtain ⟨rfl, blk4, hb4, _, hp4, hsz4, hal4⟩ := allocChecked_block_prop hc4
    have he_none : e3.lookup "rtmp_log_default" = none := rfl
    have henum_none : enumConst? logTags "rtmp_log_default" = none := by cbv
    have hv : ValHasCTy cbFnPtrTy (.fnPtr "rtmp_log_default") := Or.inr ⟨"rtmp_log_default", rfl⟩
    obtain ⟨m4', hwr, _, _, _, _, _, _, _, _⟩ := writeVal_readVal_cbFnPtr logTags hb4 hp4 hsz4 hal4 hv
    have hw_eq : writeInitVal baseProg e3 m4 (fun _ => 0) m3.nextBlock 0 cbFnPtrTy
        (.expr (.var "rtmp_log_default")) ns3 = some (m4', ns3) := by
      unfold writeInitVal
      simp only [cbFnPtrTy, evalConstExpr, Amf.baseProg_tags_eq, he_none, henum_none, fnProto_rtmp_log_default,
        CTy.stripConst, Option.map_some, bind, Option.bind, hwr]
    dsimp only
    rw [hw_eq]; exact ⟨_, rfl⟩
  obtain ⟨⟨b4, ty4, m4, ns4⟩, ha4⟩ := hcb_some
  rw [ha4]; dsimp only
  -- 5. levels
  unfold initProg.initGlobs
  let e4 : Env := (logTU_global_cb.name, b4, ty4) :: e3
  have hs5 : (e4.lookup logTU_global_levels.name).isSome = false := rfl
  rw [hs5]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hlv_some : ∃ r5, allocVarInit baseProg e4 m4 (fun _ => 0) (fun _ => 0) (0 + 1 + 1 + 1 + 1) ns4
      logTU_global_levels = some r5 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_levels, resolveDeclTy, Amf.baseProg_tags_eq, List.length, bind, Option.bind]
    have h6 : (0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 6 := rfl
    rw [h6]
    have hsz : max 1 (sizeofTy logTags (.array (.ptr (.const_ (.int .i8))) (some 6))) = 48 := by cbv
    have hal : max 1 (alignofTy logTags (.array (.ptr (.const_ (.int .i8))) (some 6))) = 8 := by cbv
    rw [hsz, hal]
    obtain ⟨b5, m5, hc5⟩ := allocChecked_zero_some (m := m4) (sz := 48) (al := 8)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc5]
    obtain ⟨rfl, blk5, hb5, _, hp5, hsz5, hal5⟩ := allocChecked_block_prop hc5
    let lvStrs := ["CRIT", "ERROR", "WARNING", "INFO", "DEBUG", "DEBUG2"]
    have hstrs : ∀ s ∈ lvStrs, s.utf8ByteSize + 1 < ptrDiffLimit := by
      intro s hs
      simp only [lvStrs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨m5', ns5', hwr5⟩ := writeInitList_strPtrs_some (e := e4) (idx := 0) (ns := ns4)
      hb5 hp5 hsz5 hal5 (by decide) hstrs
    have hw_eq : writeInitVal baseProg e4 m5 (fun _ => 0) m4.nextBlock 0
        (.array (.ptr (.const_ (.int .i8))) (some 6))
        (.list (lvStrs.map fun s => .expr (.strLit s))) ns4 = some (m5', ns5') := by
      unfold writeInitVal
      simp only [CTy.unqual]
      exact hwr5
    dsimp only [lvStrs, List.map] at hw_eq
    dsimp only
    rw [hw_eq]; exact ⟨_, rfl⟩
  obtain ⟨⟨b5, ty5, m5, ns5⟩, ha5⟩ := hlv_some
  rw [ha5]; dsimp only
  -- 6. hexdig
  unfold initProg.initGlobs
  let e5 : Env := (logTU_global_levels.name, b5, ty5) :: e4
  have hs6 : (e5.lookup logTU_global_hexdig.name).isSome = false := rfl
  rw [hs6]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hhd_some : ∃ r6, allocVarInit baseProg e5 m5 (fun _ => 0) (fun _ => 0)
      (0 + 1 + 1 + 1 + 1 + 1) ns5 logTU_global_hexdig = some r6 := by
    rw [allocVarInit.eq_1]
    simp only [logTU_global_hexdig, resolveDeclTy, Amf.baseProg_tags_eq, bind, Option.bind]
    have hlen16 : "0123456789abcdef".utf8ByteSize = 16 := rfl
    rw [hlen16]
    have hsz : max 1 (sizeofTy logTags (.array (.const_ (.int .i8)) (some (16 + 1)))) = 17 := by cbv
    have hal : max 1 (alignofTy logTags (.array (.const_ (.int .i8)) (some (16 + 1)))) = 1 := by cbv
    rw [hsz, hal]
    obtain ⟨b6, m6, hc6⟩ := allocChecked_zero_some (m := m5) (sz := 17) (al := 1)
      (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
    rw [hc6]
    obtain ⟨rfl, blk6, hb6, _, hp6, hsz6, _⟩ := allocChecked_block_prop hc6
    let bs := (List.range "0123456789abcdef".utf8ByteSize).map
      (fun i => MemByte.byte (("0123456789abcdef".toUTF8[i]?).getD 0)) ++ [.byte 0]
    have hbs_len : bs.length = 17 := by simp [bs, hlen16]
    have hin17 : Mem.inBounds blk6 0 bs.length = true := by
      rw [hbs_len, ← hsz6]; exact mem_inBounds_zero blk6
    obtain ⟨m6', hwr6⟩ := writeBytes_eq_some hb6 hp6 hin17
    have hw_eq : writeInitVal baseProg e5 m6 (fun _ => 0) m5.nextBlock 0
        (.array (.const_ (.int .i8)) (some (16 + 1))) (.expr (.strLit "0123456789abcdef")) ns5 =
        some (m6', ns5) := by
      unfold writeInitVal
      simp only [CTy.unqual]
      change (m6.writeBytes m5.nextBlock 0 bs).map (·, ns5) = some (m6', ns5)
      rw [hwr6]; rfl
    dsimp only
    rw [hw_eq]; exact ⟨_, rfl⟩
  obtain ⟨⟨b6, ty6, m6, ns6⟩, ha6⟩ := hhd_some
  rw [ha6]; dsimp only
  -- 7. AMFProp_Invalid
  unfold initProg.initGlobs
  let e6 : Env := (logTU_global_hexdig.name, b6, ty6) :: e5
  have hs7 : (e6.lookup amfTU_global_AMFProp_Invalid.name).isSome = false := rfl
  rw [hs7]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  have hpi_none : e6.lookup "AMF_INVALID" = none := rfl
  obtain ⟨⟨b7, ty7, m7, ns7⟩, ha7⟩ := Amf.allocVarInit_amfPropInvalid_some (e := e6) (mem := m6)
    (i := 0 + 1 + 1 + 1 + 1 + 1 + 1) (n := ns6) hpi_none
  rw [ha7]; dsimp only
  -- 8. AMFObj_Invalid
  unfold initProg.initGlobs
  let e7 : Env := (amfTU_global_AMFProp_Invalid.name, b7, ty7) :: e6
  have hs8 : (e7.lookup amfTU_global_AMFObj_Invalid.name).isSome = false := rfl
  rw [hs8]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨⟨b8, ty8, m8, ns8⟩, ha8⟩ := Amf.allocVarInit_amfObjInvalid_some (e := e7) (mem := m7)
    (i := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (n := ns7)
  rw [ha8]; dsimp only
  -- 9. AV_empty
  unfold initProg.initGlobs
  let e8 : Env := (amfTU_global_AMFObj_Invalid.name, b8, ty8) :: e7
  have hs9 : (e8.lookup amfTU_global_AV_empty.name).isSome = false := rfl
  rw [hs9]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨⟨b9, ty9, m9, ns9⟩, ha9⟩ := Amf.allocVarInit_avEmpty_some (e := e8) (mem := m8)
    (i := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (n := ns8)
  rw [ha9]; dsimp only
  -- 10..86. librtmp/rtmp.c globals
  let e9 : Env := (amfTU_global_AV_empty.name, b9, ty9) :: e8
  have hdfv_none : e9.lookup "DEFAULT_FLASH_VER" = none := rfl
  have hopt_none : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], e9.lookup k = none := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨⟨envF, mF, nsF⟩, hrtmp⟩ := Rtmp.initGlobs_rtmp_some
    (idx := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (ns := ns9) (env := e9) (m := m9) hdfv_none hopt_none
  rw [hrtmp]; dsimp only
  obtain ⟨acc', m10, hst⟩ := initStatics_some_of_nil (prog := progOfTUs Rtmpdump.contractedFiles)
    (base := fun _ => 0) (strBase := fun _ => 0)
    (gEnv := envF) (idx := 0) (ns := nsF) (m := mF)
    (acc := []) all_fn_statics_nil
  change (Option.bind (initProg.initStatics (fun _ => 0) (fun _ => 0) (progOfTUs Rtmpdump.contractedFiles)
    envF 0 nsF mF []
    ((Rtmpdump.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none)) _).isSome = true
  rw [hst]
  rfl

private theorem unpack_init {gb sb str eb prog env m0 os0}
    (hinit : initProg Rtmpdump.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    LogInit prog env m0 os0 ∧ Amf.AmfInit prog env m0 os0 ∧ Rtmp.RtmpInit prog env m0 os0 := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  cases herr : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) with
  | none => rw [herr] at hinit; cases hinit
  | some ep =>
    rcases ep with ⟨eBid, mE⟩
    rw [herr] at hinit
    obtain ⟨rfl, blkE, hbE, _, _, _, _⟩ := allocChecked_block_prop herr
    have hnb0 : Mem.empty.nextBlock = 0 := rfl
    rw [hnb0] at hinit hbE herr
    have hmE_nb : mE.nextBlock = 1 := by
      unfold allocChecked at herr
      split at herr
      · split at herr
        · split at herr
          · simp only [Option.some.injEq] at herr
            obtain ⟨_, rfl⟩ := herr; rfl
          · cases herr
        · cases herr
      · cases herr
    dsimp only at hinit
    change (initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] mE baseProg.globals >>= _) =
      some (prog, env, m0, os0) at hinit
    cases hgl : initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] mE
        baseProg.globals with
    | none => rw [hgl] at hinit; cases hinit
    | some gp =>
      rcases gp with ⟨env1, m1, ns1⟩
      rw [hgl] at hinit
      dsimp only [bind, Option.bind] at hinit
      change Option.bind (initProg.initStatics sb str (progOfTUs Rtmpdump.contractedFiles) env1 0 ns1 m1 []
        ((Rtmpdump.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none)) _ =
        some (prog, env, m0, os0) at hinit
      rw [Option.bind_eq_some_iff] at hinit
      obtain ⟨⟨statEnv, m2⟩, hst, hinit⟩ := hinit
      simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
      have hm2_eq : m2 = m1 := initStatics_mem_eq_of_nil all_fn_statics_nil hst
      subst m2
      have hstat_nil : ∀ fn, (statEnv.lookup fn).getD [] = [] := fun fn =>
        initStatics_lookup_getD_nil all_fn_statics_nil (by simp) hst
      have henv_no : ∀ k, k ∉ Amf.allGlobalNames → env1.lookup k = none := fun k hk =>
        initGlobs_lookup_none
          (by
            have hne : (k == "errno") = false := beq_false_of_ne (fun heq => hk (by simp [heq, Amf.allGlobalNames]))
            simp only [List.lookup, hne])
          (fun g hg heq => hk (heq ▸ decide_eq_true_eq.mp (List.all_eq_true.mp all_globals_in_names g hg)))
          hgl
      rw [baseProg_globals_eq] at hgl
      simp only [List.cons_append, List.nil_append] at hgl
      unfold initProg.initGlobs at hgl
      have hdbg_skip : (([("errno", 0, .int .i32)] : Env).lookup
          logTU_global_RTMP_debuglevel.name).isSome = false := rfl
      simp only [hdbg_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
      -- 1. RTMP_debuglevel
      cases h1 : allocVarInit baseProg [("errno", 0, .int .i32)] mE gb str 0 0
          logTU_global_RTMP_debuglevel with
      | none => rw [h1] at hgl; cases hgl
      | some r1 =>
        rcases r1 with ⟨b_dbg, ty_dbg, m_dbg, ns_dbg⟩
        rw [h1] at hgl
        dsimp only at hgl
        obtain ⟨hdbg_ne0, rfl, blk_dbg, hb_dbg, hk_dbg, hp_dbg, hsz_dbg, hal_dbg, hval_dbg⟩ :=
          allocVarInit_dbg (by rw [hmE_nb]; decide) rfl h1
        have hdbg_in : env1.lookup "RTMP_debuglevel" = some (b_dbg, logLevelTy) :=
          initGlobs_preserves_lookup rfl hgl
        have hdbg_m1 : m1.blocks b_dbg = some blk_dbg :=
          initGlobs_preserves_block hb_dbg hgl
        have hval_m1 : Sem.readVal logTags m1 b_dbg 0 logLevelTy = some (.int .u32 1#32) := by
          unfold Sem.readVal Mem.readBytes at hval_dbg ⊢
          simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb_dbg, hdbg_m1] at hval_dbg ⊢
          exact hval_dbg
        -- 2. neednl
        unfold initProg.initGlobs at hgl
        have hnl_skip : (((logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
            logTU_global_neednl.name).isSome = false := rfl
        simp only [hnl_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
        cases h2 : allocVarInit baseProg _ m_dbg gb str (0 + 1) ns_dbg logTU_global_neednl with
        | none => rw [h2] at hgl; cases hgl
        | some r2 =>
          rcases r2 with ⟨b_nl, ty_nl, m_nl, ns_nl⟩
          rw [h2] at hgl
          dsimp only at hgl
          -- 3. fmsg
          unfold initProg.initGlobs at hgl
          have hfmsg_skip : (((logTU_global_neednl.name, b_nl, ty_nl) ::
              (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) ::
              [("errno", 0, .int .i32)]).lookup logTU_global_fmsg.name).isSome = false := rfl
          simp only [hfmsg_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
          cases h3 : allocVarInit baseProg _ m_nl gb str (0 + 1 + 1) ns_nl logTU_global_fmsg with
          | none => rw [h3] at hgl; cases hgl
          | some r3 =>
            rcases r3 with ⟨b_fmsg, ty_fmsg, m_fmsg, ns_fmsg⟩
            rw [h3] at hgl
            dsimp only at hgl
            have hnl_nb_ne0 : m_nl.nextBlock ≠ 0 :=
              Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some
                (allocVarInit_preserves_block (allocVarInit_preserves_block hbE h1) h2))
            obtain ⟨hfmsg_ne0, rfl, blk_fmsg, hb_fmsg, hk_fmsg, hp_fmsg, hsz_fmsg, hal_fmsg⟩ :=
              allocVarInit_fmsg hnl_nb_ne0 h3
            have hfmsg_in : env1.lookup "fmsg" = some (b_fmsg, filePtrTy) :=
              initGlobs_preserves_lookup rfl hgl
            have hfmsg_m1 : m1.blocks b_fmsg = some blk_fmsg :=
              initGlobs_preserves_block hb_fmsg hgl
            -- 4. cb
            unfold initProg.initGlobs at hgl
            have hcb_skip : (((logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                (logTU_global_neednl.name, b_nl, ty_nl) ::
                (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                logTU_global_cb.name).isSome = false := rfl
            simp only [hcb_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
            cases h4 : allocVarInit baseProg _ m_fmsg gb str (0 + 1 + 1 + 1) ns_fmsg logTU_global_cb with
            | none => rw [h4] at hgl; cases hgl
            | some r4 =>
              rcases r4 with ⟨b_cb, ty_cb, m_cb, ns_cb⟩
              rw [h4] at hgl
              dsimp only at hgl
              have hfmsg_nb_ne0 : m_fmsg.nextBlock ≠ 0 :=
                Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some
                  (allocVarInit_preserves_block
                    (allocVarInit_preserves_block (allocVarInit_preserves_block hbE h1) h2) h3))
              have hcb_none : ((logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                  (logTU_global_neednl.name, b_nl, ty_nl) ::
                  (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                  "rtmp_log_default" = none := rfl
              obtain ⟨hcb_ne0, rfl, blk_cb, hb_cb, hk_cb, hp_cb, hsz_cb, hal_cb⟩ :=
                allocVarInit_cb hfmsg_nb_ne0 hcb_none h4
              have hcb_in : env1.lookup "cb" = some (b_cb, cbFnPtrTy) :=
                initGlobs_preserves_lookup rfl hgl
              have hcb_m1 : m1.blocks b_cb = some blk_cb :=
                initGlobs_preserves_block hb_cb hgl
              -- 5. levels
              unfold initProg.initGlobs at hgl
              have hlv_skip : (((logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                  (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                  (logTU_global_neednl.name, b_nl, ty_nl) ::
                  (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                  logTU_global_levels.name).isSome = false := rfl
              simp only [hlv_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
              cases h5 : allocVarInit baseProg _ m_cb gb str (0 + 1 + 1 + 1 + 1) ns_cb logTU_global_levels with
              | none => rw [h5] at hgl; cases hgl
              | some r5 =>
                rcases r5 with ⟨b_lv, ty_lv, m_lv, ns_lv⟩
                rw [h5] at hgl; dsimp only at hgl
                -- 6. hexdig
                unfold initProg.initGlobs at hgl
                have hhd_skip : (((logTU_global_levels.name, b_lv, ty_lv) ::
                    (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                    (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                    (logTU_global_neednl.name, b_nl, ty_nl) ::
                    (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                    logTU_global_hexdig.name).isSome = false := rfl
                simp only [hhd_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                cases h6 : allocVarInit baseProg _ m_lv gb str (0 + 1 + 1 + 1 + 1 + 1) ns_lv logTU_global_hexdig with
                | none => rw [h6] at hgl; cases hgl
                | some r6 =>
                  rcases r6 with ⟨b_hd, ty_hd, m_hd, ns_hd⟩
                  rw [h6] at hgl; dsimp only at hgl
                  -- 7. AMFProp_Invalid
                  unfold initProg.initGlobs at hgl
                  have hpi_skip : (((logTU_global_hexdig.name, b_hd, ty_hd) ::
                      (logTU_global_levels.name, b_lv, ty_lv) ::
                      (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                      (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                      (logTU_global_neednl.name, b_nl, ty_nl) ::
                      (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                      amfTU_global_AMFProp_Invalid.name).isSome = false := rfl
                  simp only [hpi_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                  cases h7 : allocVarInit baseProg _ m_hd gb str (0 + 1 + 1 + 1 + 1 + 1 + 1) ns_hd amfTU_global_AMFProp_Invalid with
                  | none => rw [h7] at hgl; cases hgl
                  | some r7 =>
                    rcases r7 with ⟨b_pi, ty_pi, m_pi, ns_pi⟩
                    rw [h7] at hgl; dsimp only at hgl
                    have hbE6 : m_hd.blocks 0 = some blkE :=
                      allocVarInit_preserves_block
                        (allocVarInit_preserves_block
                          (allocVarInit_preserves_block
                            (allocVarInit_preserves_block
                              (allocVarInit_preserves_block (allocVarInit_preserves_block hbE h1) h2) h3) h4) h5) h6
                    have hhd_nb_ne0 : m_hd.nextBlock ≠ 0 := Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some hbE6)
                    obtain ⟨hpi_ne0, rfl, blk_pi, hb_pi, hk_pi, hp_pi, hsz_pi, hal_pi, hby_pi, hty_pi⟩ :=
                      Amf.allocVarInit_amfPropInvalid_prop hhd_nb_ne0 rfl h7
                    have hpi_in : env1.lookup "AMFProp_Invalid" = some (b_pi, .const_ Amf.amfPropTy) :=
                      initGlobs_preserves_lookup rfl hgl
                    have hpi_m1 : m1.blocks b_pi = some blk_pi := initGlobs_preserves_block hb_pi hgl
                    -- 8. AMFObj_Invalid
                    unfold initProg.initGlobs at hgl
                    have hoi_skip : (((amfTU_global_AMFProp_Invalid.name, b_pi, .const_ Amf.amfPropTy) ::
                        (logTU_global_hexdig.name, b_hd, ty_hd) ::
                        (logTU_global_levels.name, b_lv, ty_lv) ::
                        (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                        (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                        (logTU_global_neednl.name, b_nl, ty_nl) ::
                        (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                        amfTU_global_AMFObj_Invalid.name).isSome = false := rfl
                    simp only [hoi_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                    cases h8 : allocVarInit baseProg _ m_pi gb str (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ns_pi amfTU_global_AMFObj_Invalid with
                    | none => rw [h8] at hgl; cases hgl
                    | some r8 =>
                      rcases r8 with ⟨b_oi, ty_oi, m_oi, ns_oi⟩
                      rw [h8] at hgl; dsimp only at hgl
                      have hbE7 : m_pi.blocks 0 = some blkE := allocVarInit_preserves_block hbE6 h7
                      have hpi_nb_ne0 : m_pi.nextBlock ≠ 0 := Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some hbE7)
                      obtain ⟨hoi_ne0, rfl, blk_oi, hb_oi, hk_oi, hp_oi, hsz_oi, hal_oi, hrd_oi⟩ :=
                        Amf.allocVarInit_amfObjInvalid_prop hpi_nb_ne0 h8
                      have hoi_in : env1.lookup "AMFObj_Invalid" = some (b_oi, .const_ Amf.amfObjTy) :=
                        initGlobs_preserves_lookup rfl hgl
                      have hoi_m1 : m1.blocks b_oi = some blk_oi := initGlobs_preserves_block hb_oi hgl
                      have hrd_oi1 : m1.readBytes b_oi 0 16 =
                          some (Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull) := by
                        unfold Mem.readBytes at hrd_oi ⊢
                        rw [hb_oi] at hrd_oi; rw [hoi_m1]; exact hrd_oi
                      -- 9. AV_empty
                      unfold initProg.initGlobs at hgl
                      have hav_skip : (((amfTU_global_AMFObj_Invalid.name, b_oi, .const_ Amf.amfObjTy) ::
                          (amfTU_global_AMFProp_Invalid.name, b_pi, .const_ Amf.amfPropTy) ::
                          (logTU_global_hexdig.name, b_hd, ty_hd) ::
                          (logTU_global_levels.name, b_lv, ty_lv) ::
                          (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                          (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                          (logTU_global_neednl.name, b_nl, ty_nl) ::
                          (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                          amfTU_global_AV_empty.name).isSome = false := rfl
                      simp only [hav_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                      cases h9 : allocVarInit baseProg _ m_oi gb str (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ns_oi amfTU_global_AV_empty with
                      | none => rw [h9] at hgl; cases hgl
                      | some r9 =>
                        rcases r9 with ⟨b_av, ty_av, m_av, ns_av⟩
                        rw [h9] at hgl; dsimp only at hgl
                        have hbE8 : m_oi.blocks 0 = some blkE := allocVarInit_preserves_block hbE7 h8
                        have hoi_nb_ne0 : m_oi.nextBlock ≠ 0 := Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some hbE8)
                        obtain ⟨hav_ne0, rfl, blk_av, hb_av, hk_av, hp_av, hsz_av, hal_av, hrd_av⟩ :=
                          Amf.allocVarInit_avEmpty_prop hoi_nb_ne0 h9
                        have hav_in : env1.lookup "AV_empty" = some (b_av, .const_ Amf.avalTy) :=
                          initGlobs_preserves_lookup rfl hgl
                        have hav_m1 : m1.blocks b_av = some blk_av := initGlobs_preserves_block hb_av hgl
                        have hrd_av1 : m1.readBytes b_av 0 16 =
                            some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)) := by
                          unfold Mem.readBytes at hrd_av ⊢
                          rw [hb_av] at hrd_av; rw [hav_m1]; exact hrd_av
                        -- 10. packetSize (first global of librtmp/rtmp.c)
                        rw [Rtmp.rtmpTU_globals_split] at hgl
                        simp only [List.cons_append, List.nil_append] at hgl
                        unfold initProg.initGlobs at hgl
                        have hpkt_skip : (((amfTU_global_AV_empty.name, b_av, .const_ Amf.avalTy) ::
                            (amfTU_global_AMFObj_Invalid.name, b_oi, .const_ Amf.amfObjTy) ::
                            (amfTU_global_AMFProp_Invalid.name, b_pi, .const_ Amf.amfPropTy) ::
                            (logTU_global_hexdig.name, b_hd, ty_hd) ::
                            (logTU_global_levels.name, b_lv, ty_lv) ::
                            (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                            (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                            (logTU_global_neednl.name, b_nl, ty_nl) ::
                            (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                            rtmpTU_global_packetSize.name).isSome = false := rfl
                        simp only [hpkt_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                        cases h10 : allocVarInit baseProg _ m_av gb str (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ns_av rtmpTU_global_packetSize with
                        | none => rw [h10] at hgl; cases hgl
                        | some r10 =>
                          rcases r10 with ⟨b_pkt, ty_pkt, m_pkt, ns_pkt⟩
                          rw [h10] at hgl; dsimp only at hgl
                          -- 11. RTMP_ctrlC
                          unfold initProg.initGlobs at hgl
                          have hcc_skip : (((rtmpTU_global_packetSize.name, b_pkt, ty_pkt) ::
                              (amfTU_global_AV_empty.name, b_av, .const_ Amf.avalTy) ::
                              (amfTU_global_AMFObj_Invalid.name, b_oi, .const_ Amf.amfObjTy) ::
                              (amfTU_global_AMFProp_Invalid.name, b_pi, .const_ Amf.amfPropTy) ::
                              (logTU_global_hexdig.name, b_hd, ty_hd) ::
                              (logTU_global_levels.name, b_lv, ty_lv) ::
                              (logTU_global_cb.name, b_cb, cbFnPtrTy) ::
                              (logTU_global_fmsg.name, b_fmsg, filePtrTy) ::
                              (logTU_global_neednl.name, b_nl, ty_nl) ::
                              (logTU_global_RTMP_debuglevel.name, b_dbg, logLevelTy) :: [("errno", 0, .int .i32)]).lookup
                              rtmpTU_global_RTMP_ctrlC.name).isSome = false := rfl
                          simp only [hcc_skip, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hgl
                          cases h11 : allocVarInit baseProg _ m_pkt gb str
                              (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ns_pkt rtmpTU_global_RTMP_ctrlC with
                          | none => rw [h11] at hgl; cases hgl
                          | some r11 =>
                            rcases r11 with ⟨b_cc, ty_cc, m_cc, ns_cc⟩
                            rw [h11] at hgl; dsimp only at hgl
                            have hbE10 : m_pkt.blocks 0 = some blkE :=
                              allocVarInit_preserves_block (allocVarInit_preserves_block hbE8 h9) h10
                            have hpkt_nb_ne0 : m_pkt.nextBlock ≠ 0 :=
                              Nat.ne_of_gt (C99.Proof.lt_nextBlock_of_some hbE10)
                            obtain ⟨hcc_ne0, rfl, blk_cc, hb_cc, hk_cc, hp_cc, hsz_cc, hal_cc⟩ :=
                              Rtmp.allocVarInit_ctrlC_prop hpkt_nb_ne0 h11
                            have hcc_in : env1.lookup "RTMP_ctrlC" = some (b_cc, .int .i32) :=
                              initGlobs_preserves_lookup rfl hgl
                            have hcc_m1 : m1.blocks b_cc = some blk_cc := initGlobs_preserves_block hb_cc hgl
                            have hb_dbg10 : m_pkt.blocks b_dbg = some blk_dbg :=
                              allocVarInit_preserves_block
                                (allocVarInit_preserves_block
                                  (allocVarInit_preserves_block
                                    (allocVarInit_preserves_block
                                      (allocVarInit_preserves_block
                                        (allocVarInit_preserves_block
                                          (allocVarInit_preserves_block
                                            (allocVarInit_preserves_block
                                              (allocVarInit_preserves_block hb_dbg h2) h3) h4) h5) h6) h7) h8) h9) h10
                            have hb_cc_eq : b_cc = m_pkt.nextBlock := by
                              rw [allocVarInit.eq_1] at h11
                              simp only [rtmpTU_global_RTMP_ctrlC, resolveDeclTy, Amf.baseProg_tags_eq,
                                bind, Option.bind] at h11
                              cases hc : allocChecked m_pkt (max 1 (sizeofTy logTags (.int .i32)))
                                  (max 1 (alignofTy logTags (.int .i32))) .rw .global
                                  (gb (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (fun _ => .byte 0) with
                              | none => rw [hc] at h11; cases h11
                              | some p =>
                                rcases p with ⟨bid0, m1'⟩; rw [hc] at h11
                                have hro : (CTy.int .i32).isReadOnly = false := rfl
                                simp only [hro, Option.pure_def, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                                  Prod.mk.injEq] at h11
                                exact h11.1.symm.trans (allocChecked_bid_eq_nextBlock hc)
                            have hdbg_ne_cc : ∀ bd td, env1.lookup "RTMP_debuglevel" = some (bd, td) → bd ≠ b_cc := by
                              intro bd td hdl
                              have := hdl.symm.trans hdbg_in; cases this
                              exact Nat.ne_of_lt (hb_cc_eq ▸ C99.Proof.lt_nextBlock_of_some hb_dbg10)
                            have hamf : Amf.AmfInit { baseProg with globalEnv := env1, fnStatics := fun fn => (statEnv.lookup fn).getD [] }
                                env1 m1 { errnoBlk := 0 } :=
                              ⟨rfl, rfl, rfl, rfl, hstat_nil, rfl, henv_no,
                               ⟨b_pi, blk_pi, hpi_ne0, hpi_in, hpi_m1, hk_pi, hp_pi, hsz_pi, hal_pi, hby_pi, hty_pi⟩,
                               ⟨b_oi, blk_oi, hoi_ne0, hoi_in, hoi_m1, hk_oi, hp_oi, hsz_oi, hal_oi, hrd_oi1⟩,
                               ⟨b_av, blk_av, hav_ne0, hav_in, hav_m1, hk_av, hp_av, hsz_av, hal_av, hrd_av1⟩⟩
                            exact ⟨⟨rfl, rfl, rfl, rfl, hstat_nil, rfl, henv_no,
                              b_dbg, blk_dbg, b_fmsg, blk_fmsg, b_cb, blk_cb,
                              ⟨hdbg_ne0, hdbg_in, hdbg_m1, hk_dbg, hp_dbg, hsz_dbg, hal_dbg, hval_m1⟩,
                              ⟨hfmsg_ne0, hfmsg_in, hfmsg_m1, hk_fmsg, hp_fmsg, hsz_fmsg, hal_fmsg⟩,
                              ⟨hcb_ne0, hcb_in, hcb_m1, hk_cb, hp_cb, hsz_cb, hal_cb⟩⟩,
                              hamf,
                              ⟨hamf, b_cc, blk_cc, hcc_ne0, hcc_in, hcc_m1, hk_cc, hp_cc, hsz_cc, hal_cc, hdbg_ne_cc⟩⟩

private theorem linkedProgFacts {prog env m0 os0} (hi : LogInit prog env m0 os0) :
    ParseurlProgFacts prog env := by
  obtain ⟨htags, _, hfns, hprotos, hstat, _, henv_no, _⟩ := hi
  refine
    { aval :=
        { size := by rw [htags]; cbv
          align := by rw [htags]; cbv
          valField := by rw [htags]; cbv
          lenField := by rw [htags]; cbv }
      noGlobal := by
        intro sym hsym
        apply henv_no
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      noEnum := by
        intro sym hsym; rw [htags]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
      enumLogError := by rw [htags]; cbv
      enumLogWarning := by rw [htags]; cbv
      enumLogDebug := by rw [htags]; cbv
      noFn_ext := by
        intro sym hsym; rw [hfns]; dsimp only [baseProg, progOfTUs]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
      proto_strlen := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_strstr := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_strchr := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_strncmp := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_strncasecmp := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_malloc := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_strcpy := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_atoi := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_sscanf := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_RTMP_Log := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      proto_RTMP_ParsePlaypath := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
      fnStatics_pp := hstat "RTMP_ParsePlaypath" }

/-! ## 3. Shared `LogGlobals` Preservation & Cast Helpers -/

private theorem mem_freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

private theorem readVal_of_block_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (hb : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  simp [hb]

private theorem logGlobals_of_blocks_eq {tags : TypeEnv} {env : Env} {errno : BlockId}
    {m0 m1 m2 : Mem} (heq : ∀ x, m2.blocks x = m1.blocks x)
    (h : LogGlobals tags env errno m0 m1) : LogGlobals tags env errno m0 m2 := by
  refine ⟨fun b blk hb hne hk => ?_, ?_⟩
  · obtain ⟨hro, hrw⟩ := h.1 b blk hb hne hk
    exact ⟨fun hp => (heq b).trans (hro hp),
      fun hp => let ⟨blk', hb', rest⟩ := hrw hp; ⟨blk', (heq b).trans hb', rest⟩⟩
  · obtain ⟨b, ty, v, hl, hr⟩ := h.2
    exact ⟨b, ty, v, hl, by rw [readVal_of_block_eq (heq b)]; exact hr⟩

private theorem logEffect_of_blocks_eq {tags : TypeEnv} {env : Env} {m m1 m2 : Mem}
    {fnName : String} {args : List Val} {rv : Val}
    (heq : ∀ x, m2.blocks x = m1.blocks x)
    (h : LogEffect tags env m m1 fnName args rv) : LogEffect tags env m m2 fnName args rv := by
  unfold LogEffect at h ⊢
  split at h <;> try exact h
  · obtain ⟨hrv, b, ty, hl, hr⟩ := h
    exact ⟨hrv, b, ty, hl, by rw [readVal_of_block_eq (heq b)]; exact hr⟩
  · obtain ⟨hrv, b, ty, hl, hr⟩ := h
    exact ⟨hrv, b, ty, hl, by rw [readVal_of_block_eq (heq b)]; exact hr⟩
  · obtain ⟨hrv, b, ty, hl, hr⟩ := h
    exact ⟨hrv, b, ty, hl, by rw [readVal_of_block_eq (heq b)]; exact hr⟩

private theorem logGlobals_init {prog env m0 os0} (hi : LogInit prog env m0 os0) :
    LogGlobals prog.tags env os0.errnoBlk m0 m0 := by
  obtain ⟨htags, _, _, _, _, _, _, b_dbg, _, _, _, _, _, ⟨_, hdl, _, _, _, _, _, hdv⟩, _, _⟩ := hi
  refine ⟨fun b blk hb _ hk => ⟨fun _ => hb, fun hp => ⟨blk, hb, hk, hp, rfl, rfl⟩⟩,
    b_dbg, logLevelTy, 1#32, hdl, by rw [htags]; exact hdv⟩

private theorem logGlobals_preserve_write {tags : TypeEnv} {env : Env} {errno b b_dbg : BlockId}
    {m0 m m' : Mem} {blk blk' : Block}
    (hlg : LogGlobals tags env errno m0 m)
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hb' : m'.blocks b = some blk') (hk' : blk'.kind = blk.kind) (hp' : blk'.perm = .rw)
    (hsz' : blk'.size = blk.size) (hal' : blk'.align = blk.align)
    (hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x)
    (hdbg : ∃ ty v, env.lookup "RTMP_debuglevel" = some (b_dbg, ty) ∧
      Sem.readVal tags m' b_dbg 0 logLevelTy = some (.int .u32 v)) :
    LogGlobals tags env errno m0 m' := by
  refine ⟨fun x blk0 hx0 hne0 hk0 => ?_, b_dbg, hdbg⟩
  obtain ⟨hro, hrw⟩ := hlg.1 x blk0 hx0 hne0 hk0
  constructor
  · intro hpro
    have hmx := hro hpro
    have hxb : x ≠ b := by
      rintro rfl; rw [hb] at hmx; cases hmx; rw [hperm] at hpro; cases hpro
    exact (hne x hxb).trans hmx
  · intro hprw
    obtain ⟨blkm, hmx, hkm, hpm, hszm, halm⟩ := hrw hprw
    by_cases hxb : x = b
    · subst hxb
      have heq : blkm = blk := Option.some.inj (hmx.symm.trans hb)
      subst heq
      exact ⟨blk', hb', hk'.trans hkm, hp', hsz'.trans hszm, hal'.trans halm⟩
    · exact ⟨blkm, (hne x hxb).trans hmx, hkm, hpm, hszm, halm⟩

private theorem framePreserved_of_blocks_ne {m m' : Mem} {b : BlockId} {S : BlockSet}
    (hS : S b) (h : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    FramePreserved m m' S := by
  constructor
  · intro x _ hnot
    exact h x (fun hxb => hnot (hxb ▸ hS))
  · intro x blk habs hpres hnot
    rw [h x (fun hxb => hnot (hxb ▸ hS)), habs] at hpres
    cases hpres

private theorem vcPureCast_logLevel (v : BitVec IntKind.u32.bits) :
    vcPureCast? logLevelTy (.int .u32 v) = some (.int .u32 v) := by
  unfold vcPureCast? Sem.ofIntCast valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  exact congrArg (fun x => some (Val.int .u32 x)) (bitvec_ofInt_u32_toNat v)

private theorem vcPureCast_filePtr {v : Val} (hv : ValHasCTy filePtrTy v) :
    vcPureCast? filePtrTy v = some v := by
  simp only [ValHasCTy, filePtrTy, CTy.unqual] at hv
  rcases hv with rfl | ⟨pb, poff, rfl⟩ <;>
    (unfold vcPureCast?; simp [filePtrTy, CTy.unqual, CTy.isVoid, CTy.intKind?])

private theorem vcPureCast_cbFnPtr {v : Val} (hv : ValHasCTy cbFnPtrTy v) :
    vcPureCast? cbFnPtrTy v = some v := by
  simp only [ValHasCTy, cbFnPtrTy, CTy.unqual] at hv
  rcases hv with rfl | ⟨sym, rfl⟩ <;>
    (unfold vcPureCast?; simp [cbFnPtrTy, CTy.unqual, CTy.isVoid, CTy.intKind?])

/-! ## 4. Per-Function Verification Conditions (all 4 state-management APIs) -/

private theorem setOutput_body {prog env m0 os0} (hi : LogInit prog env m0 os0) (file : Val)
    (hfile : ValHasCTy filePtrTy file) :
    vcFn prog strict (SpecEnv.empty prog strict parseurlExt) logTU_fn_RTMP_LogSetOutput
      (annotateCStmt {} logTU_fn_RTMP_LogSetOutput.body)
      (fun m _ args => args = [file] ∧ LogGlobals prog.tags env os0.errnoBlk m0 m)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ LogEffect prog.tags env m m' "RTMP_LogSetOutput" [file] rv ∧
        FramePreserved m m' (LogModified env "RTMP_LogSetOutput") ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m') := by
  obtain ⟨_, hgenv, _, _, hstat, herrno, _, b_dbg, blk_dbg, b_fmsg, blk_fmsg, _, _,
    ⟨_, hdbg_l, hdbg_b, _, _, hdbg_sz, _, _⟩,
    ⟨hfmsg_ne0, hfmsg_l, hfmsg_b, hfmsg_k, hfmsg_p, hfmsg_sz, hfmsg_al⟩, _⟩ := hi
  intro m os args _ _ ⟨hargs, hlg⟩
  subst args
  have hne_dbg : b_fmsg ≠ b_dbg := by
    intro heq
    have h := hfmsg_b.symm.trans (heq ▸ hdbg_b)
    cases h
    omega
  obtain ⟨blk_f, hbf, hkf, hpf, hszf, half⟩ :=
    (hlg.1 b_fmsg blk_fmsg hfmsg_b (herrno ▸ hfmsg_ne0) hfmsg_k).2 hfmsg_p
  have hszf8 : blk_f.size = 8 := hszf.trans hfmsg_sz
  have half8 : blk_f.align = 8 := half.trans hfmsg_al
  obtain ⟨m', hwr, hrd, hne, blk_f', hbf', hkf', hpf', hszf', half'⟩ :=
    writeVal_readVal_filePtr prog.tags hbf hpf hszf8 half8 hfile
  dsimp only [vcStmt, logTU_fn_RTMP_LogSetOutput, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
  have hfn : ("file" == "fmsg") = false := by decide
  simp only [RegEnv.lookup, hfn, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_none]
  rw [vcExprL_var_mk]
  simp only [RegEnv.lookup, hfn, Bool.false_eq_true, ↓reduceIte, hstat, List.nil_append,
    hgenv, hfmsg_l, isAggTy]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  have hne_u : file ≠ .undef := by
    simp only [ValHasCTy, filePtrTy, CTy.unqual] at hfile
    rcases hfile with rfl | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  refine ⟨trivial, rfl, by simp, hne_u, ?_⟩
  unfold vcAssignPlaceFinish assignOpToBin? vcCast
  refine ⟨⟨blk_f, hbf⟩, by simp, ?_⟩
  simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
  rw [vcPureCast_filePtr hfile]
  dsimp only
  have hst : ValScalarTyped filePtrTy file := by
    simp only [ValHasCTy, filePtrTy, CTy.unqual] at hfile
    simp only [ValScalarTyped, filePtrTy, CTy.unqual]
    exact hfile
  refine ⟨hst, ?_⟩
  rw [hwr]
  simp only [SymState.exitBlock, SymState.exitFn,
    List.length, Nat.sub_self, List.drop, List.take, List.map, mem_freeStack_nil]
  obtain ⟨bd, td, vd, hdl, hdv⟩ := hlg.2
  have hbd_eq : bd = b_dbg := by
    have := hdl.symm.trans hdbg_l; cases this; rfl
  subst bd
  have hdv' : Sem.readVal prog.tags m' b_dbg 0 logLevelTy = some (.int .u32 vd) := by
    rw [readVal_of_block_eq (hne b_dbg hne_dbg.symm)]; exact hdv
  exact ⟨trivial, ⟨rfl, b_fmsg, filePtrTy, hfmsg_l, hrd⟩,
    framePreserved_of_blocks_ne (S := LogModified env "RTMP_LogSetOutput")
      ⟨filePtrTy, hfmsg_l⟩ hne,
    logGlobals_preserve_write hlg hbf hpf hbf' hkf' hpf' (hszf'.trans hszf8.symm)
      (half'.trans half8.symm) hne ⟨td, vd, hdl, hdv'⟩⟩

private theorem setLevel_body {prog env m0 os0} (hi : LogInit prog env m0 os0)
    (bv : BitVec IntKind.u32.bits) :
    vcFn prog strict (SpecEnv.empty prog strict parseurlExt) logTU_fn_RTMP_LogSetLevel
      (annotateCStmt {} logTU_fn_RTMP_LogSetLevel.body)
      (fun m _ args => args = [.int .u32 bv] ∧ LogGlobals prog.tags env os0.errnoBlk m0 m)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ LogEffect prog.tags env m m' "RTMP_LogSetLevel" [.int .u32 bv] rv ∧
        FramePreserved m m' (LogModified env "RTMP_LogSetLevel") ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m') := by
  obtain ⟨_, hgenv, _, _, hstat, herrno, _, b_dbg, blk_dbg, _, _, _, _,
    ⟨hdbg_ne0, hdbg_l, hdbg_b, hdbg_k, hdbg_p, hdbg_sz, hdbg_al, _⟩, _, _⟩ := hi
  intro m os args _ _ ⟨hargs, hlg⟩
  subst args
  obtain ⟨blk_d, hbd, hkd, hpd, hszd, hald⟩ :=
    (hlg.1 b_dbg blk_dbg hdbg_b (herrno ▸ hdbg_ne0) hdbg_k).2 hdbg_p
  have hszd4 : blk_d.size = 4 := hszd.trans hdbg_sz
  have hald4 : blk_d.align = 4 := hald.trans hdbg_al
  obtain ⟨m', hwr⟩ := writeVal_logLevel_some hbd hpd hszd4 hald4 bv
  obtain ⟨hrd, hne, blk_d', hbd', hkd', hpd', hszd', hald'⟩ :=
    readVal_writeVal_logLevel prog.tags hbd hpd hszd4 hald4 bv hwr
  dsimp only [vcStmt, logTU_fn_RTMP_LogSetLevel, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
  have hln : ("level" == "RTMP_debuglevel") = false := by decide
  simp only [RegEnv.lookup, hln, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_none]
  rw [vcExprL_var_mk]
  simp only [RegEnv.lookup, hln, Bool.false_eq_true, ↓reduceIte, hstat, List.nil_append,
    hgenv, hdbg_l, isAggTy]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  refine ⟨trivial, rfl, by simp, (by intro h; cases h), ?_⟩
  unfold vcAssignPlaceFinish assignOpToBin? vcCast
  refine ⟨⟨blk_d, hbd⟩, by simp, ?_⟩
  simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
  rw [vcPureCast_logLevel]
  dsimp only
  refine ⟨⟨bv, rfl⟩, ?_⟩
  rw [hwr]
  simp only [SymState.exitBlock, SymState.exitFn,
    List.length, Nat.sub_self, List.drop, List.take, List.map, mem_freeStack_nil]
  exact ⟨trivial, ⟨rfl, b_dbg, logLevelTy, hdbg_l, hrd⟩,
    framePreserved_of_blocks_ne (S := LogModified env "RTMP_LogSetLevel")
      ⟨logLevelTy, hdbg_l⟩ hne,
    logGlobals_preserve_write hlg hbd hpd hbd' hkd' hpd' (hszd'.trans hszd4.symm)
      (hald'.trans hald4.symm) hne ⟨logLevelTy, bv, hdbg_l, hrd⟩⟩

private theorem setCallback_body {prog env m0 os0} (hi : LogInit prog env m0 os0) (cbp : Val)
    (hcbp : ValHasCTy cbFnPtrTy cbp) :
    vcFn prog strict (SpecEnv.empty prog strict parseurlExt) logTU_fn_RTMP_LogSetCallback
      (annotateCStmt {} logTU_fn_RTMP_LogSetCallback.body)
      (fun m _ args => args = [cbp] ∧ LogGlobals prog.tags env os0.errnoBlk m0 m)
      (fun m _ _ rv m' _ =>
        rv = .void ∧ LogEffect prog.tags env m m' "RTMP_LogSetCallback" [cbp] rv ∧
        FramePreserved m m' (LogModified env "RTMP_LogSetCallback") ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m') := by
  obtain ⟨_, hgenv, _, _, hstat, herrno, _, b_dbg, blk_dbg, _, _, b_cb, blk_cb,
    ⟨_, hdbg_l, hdbg_b, _, _, hdbg_sz, _, _⟩, _,
    ⟨hcb_ne0, hcb_l, hcb_b, hcb_k, hcb_p, hcb_sz, hcb_al⟩⟩ := hi
  intro m os args _ _ ⟨hargs, hlg⟩
  subst args
  have hne_dbg : b_cb ≠ b_dbg := by
    intro heq
    have h := hcb_b.symm.trans (heq ▸ hdbg_b)
    cases h
    omega
  obtain ⟨blk_c, hbc, hkc, hpc, hszc, halc⟩ :=
    (hlg.1 b_cb blk_cb hcb_b (herrno ▸ hcb_ne0) hcb_k).2 hcb_p
  have hszc8 : blk_c.size = 8 := hszc.trans hcb_sz
  have halc8 : blk_c.align = 8 := halc.trans hcb_al
  obtain ⟨m', hwr, hrd, hne, blk_c', hbc', hkc', hpc', hszc', halc'⟩ :=
    writeVal_readVal_cbFnPtr prog.tags hbc hpc hszc8 halc8 hcbp
  dsimp only [vcStmt, logTU_fn_RTMP_LogSetCallback, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
  have hcn : ("cbp" == "cb") = false := by decide
  simp only [RegEnv.lookup, hcn, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_none]
  rw [vcExprL_var_mk]
  simp only [RegEnv.lookup, hcn, Bool.false_eq_true, ↓reduceIte, hstat, List.nil_append,
    hgenv, hcb_l, isAggTy]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some]
  have hne_u : cbp ≠ .undef := by
    simp only [ValHasCTy, cbFnPtrTy, CTy.unqual] at hcbp
    rcases hcbp with rfl | ⟨_, rfl⟩ <;> intro h <;> cases h
  refine ⟨trivial, rfl, by simp, hne_u, ?_⟩
  unfold vcAssignPlaceFinish assignOpToBin? vcCast
  refine ⟨⟨blk_c, hbc⟩, by simp, ?_⟩
  simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
  rw [vcPureCast_cbFnPtr hcbp]
  dsimp only
  have hst : ValScalarTyped cbFnPtrTy cbp := by
    simp only [ValHasCTy, cbFnPtrTy, CTy.unqual] at hcbp
    simp only [ValScalarTyped, cbFnPtrTy, CTy.unqual]
    exact hcbp
  refine ⟨hst, ?_⟩
  rw [hwr]
  simp only [SymState.exitBlock, SymState.exitFn,
    List.length, Nat.sub_self, List.drop, List.take, List.map, mem_freeStack_nil]
  obtain ⟨bd, td, vd, hdl, hdv⟩ := hlg.2
  have hbd_eq : bd = b_dbg := by
    have := hdl.symm.trans hdbg_l; cases this; rfl
  subst bd
  have hdv' : Sem.readVal prog.tags m' b_dbg 0 logLevelTy = some (.int .u32 vd) := by
    rw [readVal_of_block_eq (hne b_dbg hne_dbg.symm)]; exact hdv
  exact ⟨trivial, ⟨rfl, b_cb, cbFnPtrTy, hcb_l, hrd⟩,
    framePreserved_of_blocks_ne (S := LogModified env "RTMP_LogSetCallback")
      ⟨cbFnPtrTy, hcb_l⟩ hne,
    logGlobals_preserve_write hlg hbc hpc hbc' hkc' hpc' (hszc'.trans hszc8.symm)
      (halc'.trans halc8.symm) hne ⟨td, vd, hdl, hdv'⟩⟩

private theorem getLevel_body {prog env m0 os0} (hi : LogInit prog env m0 os0) :
    vcFn prog strict (SpecEnv.empty prog strict parseurlExt) logTU_fn_RTMP_LogGetLevel
      (annotateCStmt {} logTU_fn_RTMP_LogGetLevel.body)
      (fun m _ args => args = [] ∧ LogGlobals prog.tags env os0.errnoBlk m0 m)
      (fun m _ _ rv m' _ =>
        ValHasCTy logLevelTy rv ∧ LogEffect prog.tags env m m' "RTMP_LogGetLevel" [] rv ∧
        FramePreserved m m' (LogModified env "RTMP_LogGetLevel") ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m') := by
  obtain ⟨_, hgenv, _, _, hstat, herrno, _, b_dbg, blk_dbg, _, _, _, _,
    ⟨hdbg_ne0, hdbg_l, hdbg_b, hdbg_k, hdbg_p, _, _, _⟩, _, _⟩ := hi
  intro m os args _ _ ⟨hargs, hlg⟩
  subst args
  obtain ⟨bd, td, vd, hdl, hdv⟩ := hlg.2
  have hbd_eq : bd = b_dbg := by
    have := hdl.symm.trans hdbg_l; cases this; rfl
  subst bd
  obtain ⟨blk_d, hbd, _, _, _, _⟩ :=
    (hlg.1 b_dbg blk_dbg hdbg_b (herrno ▸ hdbg_ne0) hdbg_k).2 hdbg_p
  dsimp only [vcStmt, logTU_fn_RTMP_LogGetLevel, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk,
      vcExprR_var_mk]
  simp only [RegEnv.lookup, vcVarCont_none, hstat, List.nil_append, hgenv, hdbg_l]
  unfold vcReadHeapPlace
  simp only [logLevelTy, CTy.unqual, isNonAggRvalTy, List.not_mem_nil, false_implies,
    implies_true, true_and, hdv]
  refine ⟨⟨blk_d, hbd⟩, ?_⟩
  unfold vcCast
  simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcPureCast_logLevel]
  simp only [SymState.exitFn, List.map, mem_freeStack_nil]
  exact ⟨⟨vd, rfl⟩, ⟨b_dbg, logLevelTy, hdbg_l, hdv⟩, FramePreserved.refl m _, hlg⟩

private theorem hashSwf_body {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState}
    (u sz h age : Val) :
    vcFn prog strict (SpecEnv.empty prog strict parseurlExt) hashswfTU_fn_RTMP_HashSWF
      (annotateCStmt {} hashswfTU_fn_RTMP_HashSWF.body)
      (fun m _ args => args = [u, sz, h, age] ∧ LogGlobals prog.tags env os0.errnoBlk m0 m)
      (fun m _ _ rv m' _ =>
        rv = .int .i32 (-1) ∧
        FramePreserved m m' (fun _ => False) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m') := by
  intro m os args _ _ ⟨hargs, hlg⟩
  subst args
  dsimp only [vcStmt, hashswfTU_fn_RTMP_HashSWF, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 12 vc_unfold
  exact ⟨⟨by decide, by decide⟩, by decide, FramePreserved.refl m _, hlg⟩

private theorem framePreserved_weaken_left {m m' : Mem} {S1 S2 : BlockSet}
    (h : FramePreserved m m' S1) : FramePreserved m m' (fun b => S1 b ∨ S2 b) :=
  ⟨fun b hb hn => h.1 b hb (fun hm => hn (.inl hm)),
   fun b blk h0 hs hn => h.2 b blk h0 hs (fun hm => hn (.inl hm))⟩

/-! ## 5. Main Safety Theorem (`LinkedSafety ∧ ParseURLSafety`) -/

private theorem linked_safety : LinkedSafety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hinit
  obtain ⟨hi, hai, hri⟩ := unpack_init hinit
  have hgenv := hi.2.1
  have hfns := hi.2.2.1
  have hprotos := hi.2.2.2.1
  have hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd := by
    intro bd td hdl
    obtain ⟨_, _, _, _, _, herrno, _, b_dbg, blk_dbg, _, _, _, _,
      ⟨hdbg_ne0, hdbg_l, hdbg_b, hdbg_k, _⟩, _, _⟩ := hi
    have heq := hdl.symm.trans hdbg_l; cases heq
    exact ⟨blk_dbg, hdbg_b, herrno ▸ hdbg_ne0, hdbg_k⟩
  refine ⟨logGlobals_init hi, ?_⟩
  intro c hc m os args hlg hlen htyped hpre
  change c ∈ [RTMP_LogSetOutput_contract, RTMP_LogSetLevel_contract,
    RTMP_LogSetCallback_contract, RTMP_LogGetLevel_contract,
    RTMP_HashSWF_contract, RTMP_ParsePlaypath_contract,
    AMF_DecodeInt16_contract, AMF_DecodeInt24_contract,
    AMF_DecodeInt32_contract, AMF_DecodeString_contract,
    AMF_DecodeLongString_contract, AMF_DecodeNumber_contract,
    AMF_DecodeBoolean_contract, AMF_EncodeInt16_contract,
    AMF_EncodeInt24_contract, AMF_EncodeInt32_contract,
    AMF_EncodeString_contract,
    AMF_EncodeNumber_contract, AMF_EncodeBoolean_contract,
    AMF_EncodeNamedString_contract, AMF_EncodeNamedNumber_contract,
    AMF_EncodeNamedBoolean_contract,
    AMFProp_GetName_contract, AMFProp_SetName_contract,
    AMFProp_GetType_contract, AMFProp_GetNumber_contract,
    AMFProp_GetBoolean_contract, AMFProp_GetString_contract,
    AMFProp_GetObject_contract, AMFProp_IsValid_contract,
    AMF_CountProp_contract, AMF3CD_GetProp_contract,
    RTMP_UserInterrupt_contract, RTMPPacket_Reset_contract,
    RTMPPacket_Free_contract,
    RTMP_LibVersion_contract, RTMP_TLS_AllocServerContext_contract,
    RTMP_TLS_FreeServerContext_contract, 
    RTMP_Free_contract, 
    RTMP_GetDuration_contract, RTMP_IsConnected_contract,
    RTMP_Socket_contract, RTMP_IsTimedout_contract,
    RTMP_TLS_Accept_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · -- RTMP_LogSetOutput
    obtain ⟨file, rfl⟩ : ∃ a, args = [a] := by
      cases args with | nil => cases hlen | cons a rest => cases rest with | nil => exact ⟨a, rfl⟩ | cons _ _ => cases hlen
    have hfile : ValHasCTy filePtrTy file := htyped _ _ (.head _)
    have hfn : prog.fns "RTMP_LogSetOutput" = some logTU_fn_RTMP_LogSetOutput := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    have hsig : prog.fnProtos "RTMP_LogSetOutput" = some (logTU_fn_RTMP_LogSetOutput.retTy,
        logTU_fn_RTMP_LogSetOutput.params.map (·.ty), false) := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_LogSetOutput" [file] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := logTU_fn_RTMP_LogSetOutput)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [logTU_fn_RTMP_LogSetOutput] at hp; subst hp; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, logEffect_of_blocks_eq eq h.2.1, h.2.2.1.of_blocks_eq eq,
         logGlobals_of_blocks_eq eq h.2.2.2⟩)
      (setOutput_body hi file hfile) rfl
      (by intro pv hp; simp [logTU_fn_RTMP_LogSetOutput] at hp; subst hp
          simpa [ValHasCTy, ValScalarTyped, filePtrTy, CTy.unqual] using hfile)
      ⟨rfl, hlg⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, heff, hfr, hlg'⟩ := wp.post hr
    exact ⟨rfl, trivial, heff, framePreserved_weaken_left hfr, hlg'⟩
  · -- RTMP_LogSetLevel
    obtain ⟨lvl, rfl⟩ : ∃ a, args = [a] := by
      cases args with | nil => cases hlen | cons a rest => cases rest with | nil => exact ⟨a, rfl⟩ | cons _ _ => cases hlen
    obtain ⟨bv, rfl⟩ : ValHasCTy logLevelTy lvl := htyped _ _ (.head _)
    have hfn : prog.fns "RTMP_LogSetLevel" = some logTU_fn_RTMP_LogSetLevel := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    have hsig : prog.fnProtos "RTMP_LogSetLevel" = some (logTU_fn_RTMP_LogSetLevel.retTy,
        logTU_fn_RTMP_LogSetLevel.params.map (·.ty), false) := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_LogSetLevel" [.int .u32 bv] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := logTU_fn_RTMP_LogSetLevel)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [logTU_fn_RTMP_LogSetLevel] at hp; subst hp; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, logEffect_of_blocks_eq eq h.2.1, h.2.2.1.of_blocks_eq eq,
         logGlobals_of_blocks_eq eq h.2.2.2⟩)
      (setLevel_body hi bv) rfl
      (by intro pv hp; simp [logTU_fn_RTMP_LogSetLevel] at hp; subst hp; exact ⟨bv, rfl⟩)
      ⟨rfl, hlg⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, heff, hfr, hlg'⟩ := wp.post hr
    exact ⟨rfl, trivial, heff, framePreserved_weaken_left hfr, hlg'⟩
  · -- RTMP_LogSetCallback
    obtain ⟨cbp, rfl⟩ : ∃ a, args = [a] := by
      cases args with | nil => cases hlen | cons a rest => cases rest with | nil => exact ⟨a, rfl⟩ | cons _ _ => cases hlen
    have hcbp : ValHasCTy cbFnPtrTy cbp := htyped _ _ (.head _)
    have hfn : prog.fns "RTMP_LogSetCallback" = some logTU_fn_RTMP_LogSetCallback := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    have hsig : prog.fnProtos "RTMP_LogSetCallback" = some (logTU_fn_RTMP_LogSetCallback.retTy,
        logTU_fn_RTMP_LogSetCallback.params.map (·.ty), false) := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_LogSetCallback" [cbp] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := logTU_fn_RTMP_LogSetCallback)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [logTU_fn_RTMP_LogSetCallback] at hp; subst hp; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, logEffect_of_blocks_eq eq h.2.1, h.2.2.1.of_blocks_eq eq,
         logGlobals_of_blocks_eq eq h.2.2.2⟩)
      (setCallback_body hi cbp hcbp) rfl
      (by intro pv hp; simp [logTU_fn_RTMP_LogSetCallback] at hp; subst hp
          simpa [ValHasCTy, ValScalarTyped, cbFnPtrTy, CTy.unqual] using hcbp)
      ⟨rfl, hlg⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, heff, hfr, hlg'⟩ := wp.post hr
    exact ⟨rfl, trivial, heff, framePreserved_weaken_left hfr, hlg'⟩
  · -- RTMP_LogGetLevel
    obtain rfl : args = [] := by
      cases args with | nil => rfl | cons _ _ => cases hlen
    have hfn : prog.fns "RTMP_LogGetLevel" = some logTU_fn_RTMP_LogGetLevel := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    have hsig : prog.fnProtos "RTMP_LogGetLevel" = some (logTU_fn_RTMP_LogGetLevel.retTy,
        logTU_fn_RTMP_LogGetLevel.params.map (·.ty), false) := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_LogGetLevel" [] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := logTU_fn_RTMP_LogGetLevel)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [logTU_fn_RTMP_LogGetLevel] at hp)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ eq h =>
        ⟨h.1, logEffect_of_blocks_eq eq h.2.1, h.2.2.1.of_blocks_eq eq,
         logGlobals_of_blocks_eq eq h.2.2.2⟩)
      (getLevel_body hi) rfl
      (by intro pv hp; simp [logTU_fn_RTMP_LogGetLevel] at hp)
      ⟨rfl, hlg⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨⟨vd, rfl⟩, heff, hfr, hlg'⟩ := wp.post hr
    exact ⟨⟨vd, rfl⟩, trivial, heff, framePreserved_weaken_left hfr, hlg'⟩
  · -- RTMP_HashSWF
    obtain ⟨u, sz, h, age, rfl⟩ : ∃ u sz h age, args = [u, sz, h, age] := by
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        first | exact ⟨a0, a1, a2, a3, rfl⟩ | cases hlen
    obtain ⟨age_bv, rfl⟩ : ValHasCTy (.int .i32) age := htyped _ _ (.tail _ (.tail _ (.tail _ (.head _))))
    have hfn : prog.fns "RTMP_HashSWF" = some hashswfTU_fn_RTMP_HashSWF := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    have hsig : prog.fnProtos "RTMP_HashSWF" = some (hashswfTU_fn_RTMP_HashSWF.retTy,
        hashswfTU_fn_RTMP_HashSWF.params.map (·.ty), false) := by rw [hprotos]; dsimp only [baseProg, progOfTUs]; cbv
    obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_HashSWF" [u, sz, h, .int .i32 age_bv] = some s := by
      unfold callState; rw [hsig]; exact ⟨_, rfl⟩
    have hst : ∀ pv ∈ hashswfTU_fn_RTMP_HashSWF.params.zip [u, sz, h, .int .i32 age_bv], ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      simp [hashswfTU_fn_RTMP_HashSWF] at hpv
      rcases hpv with rfl | rfl | rfl | rfl
      · simpa [ValHasCTy, ValScalarTyped, CTy.unqual] using htyped _ _ (.head _)
      · simpa [ValHasCTy, ValScalarTyped, CTy.unqual] using htyped _ _ (.tail _ (.head _))
      · simpa [ValHasCTy, ValScalarTyped, CTy.unqual] using htyped _ _ (.tail _ (.tail _ (.head _)))
      · exact ⟨age_bv, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := hashswfTU_fn_RTMP_HashSWF)
      hfn hsig rfl (erase_annotateCStmt {} _)
      (by intro p hp; simp [hashswfTU_fn_RTMP_HashSWF] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨-1, h.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ eq h => ⟨h.1, h.2.1.of_blocks_eq eq, logGlobals_of_blocks_eq eq h.2.2⟩)
      (hashSwf_body u sz h (.int .i32 age_bv)) rfl hst ⟨rfl, hlg⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hfr, hlg'⟩ := wp.post hr
    exact ⟨⟨-1, rfl⟩, by simp [RTMP_HashSWF_contract]; decide, trivial,
      ⟨fun b hb _ => hfr.1 b hb id, fun b blk h0 hs' _ => hfr.2 b blk h0 hs' id⟩, hlg'⟩
  · -- RTMP_ParsePlaypath
    have hP := linkedProgFacts hi
    have hfn : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath := by rw [hfns]; dsimp only [baseProg, progOfTUs]; cbv
    exact parsePlaypath_linked hP hgenv hfn hdbg hlg hlen htyped hpre
  · -- AMF_DecodeInt16
    exact Amf.Decode.decodeInt16_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeInt24
    exact Amf.Decode.decodeInt24_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeInt32
    exact Amf.Decode.decodeInt32_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeString
    exact Amf.Codec.decodeString_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeLongString
    exact Amf.Codec.decodeLongString_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeNumber
    exact Amf.Codec.decodeNumber_linked hai hdbg hlg hlen hpre
  · -- AMF_DecodeBoolean
    exact Amf.Decode.decodeBoolean_linked hai hdbg hlg hlen hpre
  · -- AMF_EncodeInt16
    exact Amf.Codec.encodeInt16_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeInt24
    exact Amf.Codec.encodeInt24_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeInt32
    exact Amf.Codec.encodeInt32_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeString
    exact Amf.StringsAndLookup.encodeString_linked hai hdbg hlg hlen hpre
  · -- AMF_EncodeNumber
    exact Amf.Codec.encodeNumber_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeBoolean
    exact Amf.Codec.encodeBoolean_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeNamedString
    exact Amf.StringsAndLookup.encodeNamedString_linked hai hdbg hlg hlen htyped hpre
  · -- AMF_EncodeNamedNumber
    exact Amf.StringsAndLookup.encodeNamedNumber_linked hai hdbg hlg hlen hpre
  · -- AMF_EncodeNamedBoolean
    exact Amf.StringsAndLookup.encodeNamedBoolean_linked hai hdbg hlg hlen htyped hpre
  · -- AMFProp_GetName
    exact Amf.Props.getName_linked hai hdbg hlg hlen hpre
  · -- AMFProp_SetName
    exact Amf.Props.setName_linked hai hdbg hlg hlen hpre
  · -- AMFProp_GetType
    exact Amf.Props.getType_linked hai hdbg hlg hlen hpre
  · -- AMFProp_GetNumber
    exact Amf.Props.getNumber_linked hai hdbg hlg hlen hpre
  · -- AMFProp_GetBoolean
    exact Amf.Props.getBoolean_linked hai hdbg hlg hlen hpre
  · -- AMFProp_GetString
    exact Amf.Props.getString_linked hai hdbg hlg hlen hpre
  · -- AMFProp_GetObject
    exact Amf.Props.getObject_linked hai hdbg hlg hlen hpre
  · -- AMFProp_IsValid
    exact Amf.Props.isValid_linked hai hdbg hlg hlen hpre
  · -- AMF_CountProp
    exact Amf.Props.countProp_linked hai hdbg hlg hlen hpre
  · -- AMF3CD_GetProp
    exact Amf.Props.amf3cdGetProp_linked hai hdbg hlg hlen hpre
  · -- RTMP_UserInterrupt
    exact Rtmp.Core.userInterrupt_linked hri hdbg hlg hlen
  · -- RTMPPacket_Reset
    exact Rtmp.Core.pktReset_linked hai hdbg hlg hlen hpre
  · -- RTMPPacket_Free
    exact Rtmp.Core.pktFree_linked hai hdbg hlg hlen hpre
  · -- RTMP_LibVersion
    exact Rtmp.Core.libVersion_linked hai hdbg hlg hlen
  · -- RTMP_TLS_AllocServerContext
    exact Rtmp.Core.tlsAllocServerContext_linked hai hdbg hlg hlen htyped
  · -- RTMP_TLS_FreeServerContext
    exact Rtmp.Core.tlsFreeServerContext_linked hai hdbg hlg hlen htyped
  · -- RTMP_Free
    exact Rtmp.Core.rtmpFree_linked hai hdbg hlg hlen hpre
  · -- RTMP_GetDuration
    exact Rtmp.Core.getDuration_linked hai hdbg hlg hlen hpre
  · -- RTMP_IsConnected
    exact Rtmp.Core.isConnected_linked hai hdbg hlg hlen hpre
  · -- RTMP_Socket
    exact Rtmp.Core.socket_linked hai hdbg hlg hlen hpre
  · -- RTMP_IsTimedout
    exact Rtmp.Core.isTimedout_linked hai hdbg hlg hlen hpre
  · -- RTMP_TLS_Accept
    exact Rtmp.Core.tlsAccept_linked hai hdbg hlg hlen htyped

theorem safety : Goal.safety := ⟨linked_safety, parseURL_safety⟩

end Rtmpdump.Proof
