import Rtmpdump.Proof.Rtmp.Init
import Rtmpdump.Proof.Amf.StringsAndLookup

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# Verified `WPTermSep` Proofs for `librtmp/rtmp.c` Core Public APIs (12 Public APIs)

1. `RTMP_LibVersion`
2. `RTMP_TLS_AllocServerContext`
3. `RTMP_TLS_FreeServerContext`
4. `RTMP_TLS_Accept`
5. `RTMP_UserInterrupt`
6. `RTMP_IsConnected`
7. `RTMP_Socket`
8. `RTMP_IsTimedout`
9. `RTMP_GetDuration`
10. `RTMPPacket_Reset`
11. `RTMPPacket_Free`
12. `RTMP_Free`
-/

namespace Rtmpdump.Proof.Rtmp.Core

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Log Rtmpdump.Hashswf Rtmpdump.Parseurl Rtmpdump.Amf Rtmpdump.Rtmp
open Rtmpdump.External.Strings Rtmpdump.Proof.Amf Rtmpdump.Proof.Amf.Props Rtmpdump.Proof.Amf.Codec
open Rtmpdump.Proof.Rtmp

/-! ## 1. Function & Prototype Lookups -/

theorem fn_RTMP_LibVersion : baseProg.fns "RTMP_LibVersion" = some rtmpTU_fn_RTMP_LibVersion := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_LibVersion : baseProg.fnProtos "RTMP_LibVersion" =
    some (rtmpTU_fn_RTMP_LibVersion.retTy, rtmpTU_fn_RTMP_LibVersion.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_TLS_AllocServerContext :
    baseProg.fns "RTMP_TLS_AllocServerContext" = some rtmpTU_fn_RTMP_TLS_AllocServerContext := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_TLS_AllocServerContext : baseProg.fnProtos "RTMP_TLS_AllocServerContext" =
    some (rtmpTU_fn_RTMP_TLS_AllocServerContext.retTy,
      rtmpTU_fn_RTMP_TLS_AllocServerContext.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_TLS_FreeServerContext :
    baseProg.fns "RTMP_TLS_FreeServerContext" = some rtmpTU_fn_RTMP_TLS_FreeServerContext := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_TLS_FreeServerContext : baseProg.fnProtos "RTMP_TLS_FreeServerContext" =
    some (rtmpTU_fn_RTMP_TLS_FreeServerContext.retTy,
      rtmpTU_fn_RTMP_TLS_FreeServerContext.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_TLS_Accept : baseProg.fns "RTMP_TLS_Accept" = some rtmpTU_fn_RTMP_TLS_Accept := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_TLS_Accept : baseProg.fnProtos "RTMP_TLS_Accept" =
    some (rtmpTU_fn_RTMP_TLS_Accept.retTy, rtmpTU_fn_RTMP_TLS_Accept.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_UserInterrupt : baseProg.fns "RTMP_UserInterrupt" = some rtmpTU_fn_RTMP_UserInterrupt := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_UserInterrupt : baseProg.fnProtos "RTMP_UserInterrupt" =
    some (rtmpTU_fn_RTMP_UserInterrupt.retTy, rtmpTU_fn_RTMP_UserInterrupt.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_IsConnected : baseProg.fns "RTMP_IsConnected" = some rtmpTU_fn_RTMP_IsConnected := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_IsConnected : baseProg.fnProtos "RTMP_IsConnected" =
    some (rtmpTU_fn_RTMP_IsConnected.retTy, rtmpTU_fn_RTMP_IsConnected.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_Socket : baseProg.fns "RTMP_Socket" = some rtmpTU_fn_RTMP_Socket := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_Socket : baseProg.fnProtos "RTMP_Socket" =
    some (rtmpTU_fn_RTMP_Socket.retTy, rtmpTU_fn_RTMP_Socket.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_IsTimedout : baseProg.fns "RTMP_IsTimedout" = some rtmpTU_fn_RTMP_IsTimedout := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_IsTimedout : baseProg.fnProtos "RTMP_IsTimedout" =
    some (rtmpTU_fn_RTMP_IsTimedout.retTy, rtmpTU_fn_RTMP_IsTimedout.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_GetDuration : baseProg.fns "RTMP_GetDuration" = some rtmpTU_fn_RTMP_GetDuration := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_GetDuration : baseProg.fnProtos "RTMP_GetDuration" =
    some (rtmpTU_fn_RTMP_GetDuration.retTy, rtmpTU_fn_RTMP_GetDuration.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_EnableWrite : baseProg.fns "RTMP_EnableWrite" = some rtmpTU_fn_RTMP_EnableWrite := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_EnableWrite : baseProg.fnProtos "RTMP_EnableWrite" =
    some (rtmpTU_fn_RTMP_EnableWrite.retTy, rtmpTU_fn_RTMP_EnableWrite.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_SetBufferMS : baseProg.fns "RTMP_SetBufferMS" = some rtmpTU_fn_RTMP_SetBufferMS := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_SetBufferMS : baseProg.fnProtos "RTMP_SetBufferMS" =
    some (rtmpTU_fn_RTMP_SetBufferMS.retTy, rtmpTU_fn_RTMP_SetBufferMS.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMPPacket_Reset : baseProg.fns "RTMPPacket_Reset" = some rtmpTU_fn_RTMPPacket_Reset := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMPPacket_Reset : baseProg.fnProtos "RTMPPacket_Reset" =
    some (rtmpTU_fn_RTMPPacket_Reset.retTy, rtmpTU_fn_RTMPPacket_Reset.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMPPacket_Alloc : baseProg.fns "RTMPPacket_Alloc" = some rtmpTU_fn_RTMPPacket_Alloc := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMPPacket_Alloc : baseProg.fnProtos "RTMPPacket_Alloc" =
    some (rtmpTU_fn_RTMPPacket_Alloc.retTy, rtmpTU_fn_RTMPPacket_Alloc.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMPPacket_Free : baseProg.fns "RTMPPacket_Free" = some rtmpTU_fn_RTMPPacket_Free := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMPPacket_Free : baseProg.fnProtos "RTMPPacket_Free" =
    some (rtmpTU_fn_RTMPPacket_Free.retTy, rtmpTU_fn_RTMPPacket_Free.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_Alloc : baseProg.fns "RTMP_Alloc" = some rtmpTU_fn_RTMP_Alloc := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_Alloc : baseProg.fnProtos "RTMP_Alloc" =
    some (rtmpTU_fn_RTMP_Alloc.retTy, rtmpTU_fn_RTMP_Alloc.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_RTMP_Free : baseProg.fns "RTMP_Free" = some rtmpTU_fn_RTMP_Free := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_RTMP_Free : baseProg.fnProtos "RTMP_Free" =
    some (rtmpTU_fn_RTMP_Free.retTy, rtmpTU_fn_RTMP_Free.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_calloc_none : baseProg.fns "calloc" = none := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_calloc : baseProg.fnProtos "calloc" =
    some (.ptr .void, [sizeTTy, sizeTTy], false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_free_none : baseProg.fns "free" = none := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_free : baseProg.fnProtos "free" =
    some (.void, [.ptr .void], false) := by
  dsimp only [baseProg, progOfTUs]; cbv

/-! ## 2. Shared Step, Stack, Memory & Frame Helpers -/

theorem wpt_member_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {sty fty : CTy} {fld : String} {foff : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hnonagg : match fty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hconf : mods.conflicts b (Int64.ofInt (off.toInt + foff)) (sizeofTy prog.tags fty) = false)
    (hrd : Sem.readVal prog.tags m b (Int64.ofInt (off.toInt + foff)) fty = some v)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.ret (.lval b off sty) (.memberF .rval fld :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hfl]; dsimp only [bind, Option.bind, readPlace]
  cases hu : fty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [hconf, hrd]; rfl)

theorem wpt_member_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {sty fty : CTy} {fld : String} {foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.lval b (Int64.ofInt (off.toInt + foff)) fty) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.lval b off sty) (.memberF .lval fld :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hfl]; rfl) hk

theorem framePreserved_of_blocks_all {m m' : Mem} {S : BlockSet}
    (heq : ∀ b, ¬ S b → m'.blocks b = m.blocks b) :
    FramePreserved m m' S := by
  refine ⟨fun b _ hn => heq b hn, fun b blk h0 hs hn => ?_⟩
  rw [heq b hn, h0] at hs; cases hs

theorem framePreserved_of_blocks_eq {m m' : Mem} {S : BlockSet}
    (heq : ∀ b, m'.blocks b = m.blocks b) :
    FramePreserved m m' S :=
  framePreserved_of_blocks_all (fun b _ => heq b)

@[simp] theorem freeStack_nil' (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

theorem castVal_i32_self (m : Mem) (bv : BitVec 32) :
    castVal m (.int .i32) (.int .i32 bv) = some (.int .i32 bv) := by
  unfold castVal ofIntCast
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, IntKind.signed]
  change some (Val.int .i32 (BitVec.ofInt 32 bv.toInt)) = some (Val.int .i32 bv)
  rw [BitVec.ofInt_toInt]

theorem wpt_return_block_stop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v cv : Val} {ty rt : CTy} {mods : ModSet} {env savedEnv retEnv : Env}
    {blks stackBlks callBlks : List BlockId} {body : CStmt} {m : Mem} {os : OSState}
    {Φ : Val → Mem → OSState → Prop}
    (hnv : rt.isVoid = false)
    (hcast1 : castVal m rt v = some cv)
    (hcast2 : castVal ((m.freeStack blks).freeStack stackBlks) rt cv = some cv)
    (hΦ : Φ cv (((m.freeStack blks).freeStack stackBlks).freeStack callBlks) os) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os
        (.blockEnd savedEnv stackBlks (.callFrame retEnv callBlks rt body [] .returnVal (.stop rt)))) Φ := by
  refine wpt_return_callFrame hnv rfl rfl hcast1 ?_
  exact wpt_return_stop hnv hcast2 hΦ

theorem wpt_return_stmts_block_stop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v cv : Val} {ty rt : CTy} {mods : ModSet} {env savedEnv retEnv : Env}
    {blks stackBlks callBlks : List BlockId} {rem : List CStmt} {body : CStmt} {m : Mem} {os : OSState}
    {Φ : Val → Mem → OSState → Prop}
    (hnv : rt.isVoid = false)
    (hcast1 : castVal m rt v = some cv)
    (hcast2 : castVal ((m.freeStack blks).freeStack stackBlks) rt cv = some cv)
    (hΦ : Φ cv (((m.freeStack blks).freeStack stackBlks).freeStack callBlks) os) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os
        (.stmts rem (.blockEnd savedEnv stackBlks (.callFrame retEnv callBlks rt body [] .returnVal (.stop rt))))) Φ := by
  refine wpt_return_callFrame hnv rfl rfl hcast1 ?_
  exact wpt_return_stop hnv hcast2 hΦ

theorem pushCallParams_stack_blocks {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {ps : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hp : pushCallParams tags m base idx ps env blks = some (outEnv, outBlks, outM)) :
    (∀ b ∈ outBlks, b ∉ blks → m.blocks b = none ∧ ∃ blk, outM.blocks b = some blk ∧ blk.kind = .stack) ∧
    (∀ b blk, m.blocks b = some blk → outM.blocks b = some blk) := by
  induction ps generalizing m idx env blks with
  | nil =>
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact ⟨fun b hb hnb => False.elim (hnb hb), fun _ _ h => h⟩
  | cons p rest ih =>
    unfold pushCallParams at hp; dsimp only at hp
    split at hp
    · split at hp
      · split at hp
        · cases hwr : Sem.writeVal _ _ 0 _ _ with
          | none => rw [hwr] at hp; cases hp
          | some m1 =>
            rw [hwr] at hp
            obtain ⟨ih1, ih2⟩ := ih hp
            have hnb_eq : (m.alloc (max 1 (sizeofTy tags p.1.ty)) (max 1 (alignofTy tags p.1.ty))
                .rw .stack (base idx) (fun _ => .undef) ‹_› ‹_› ‹_›).1 = m.nextBlock := rfl
            have hne_alloc : ∀ x, x ≠ m.nextBlock →
                (m.alloc (max 1 (sizeofTy tags p.1.ty)) (max 1 (alignofTy tags p.1.ty))
                  .rw .stack (base idx) (fun _ => .undef) ‹_› ‹_› ‹_›).2.blocks x = m.blocks x := by
              intro x hx; simp [Mem.alloc, hx]
            have hwr_pres : ∀ x, x ≠ m.nextBlock → m1.blocks x = m.blocks x := fun x hx =>
              (C99.Proof.writeVal_blocks_ne hwr (hnb_eq ▸ hx)).trans (hne_alloc x hx)
            have hm1_nb : ∃ blk1, m1.blocks m.nextBlock = some blk1 ∧ blk1.kind = .stack := by
              have hba0 : (m.alloc (max 1 (sizeofTy tags p.1.ty)) (max 1 (alignofTy tags p.1.ty))
                  .rw .stack (base idx) (fun _ => .undef) ‹_› ‹_› ‹_›).2.blocks m.nextBlock =
                  some ⟨max 1 (sizeofTy tags p.1.ty), max 1 (alignofTy tags p.1.ty), .rw, .stack,
                    base idx, fun _ => .undef, ‹_›, ‹_›, ‹_›⟩ := by simp [Mem.alloc]
              obtain ⟨_, _, hbeq⟩ := C99.Proof.writeVal_blocks_eq (hnb_eq.symm ▸ hba0) hwr
              exact ⟨_, hnb_eq ▸ hbeq, rfl⟩
            refine ⟨fun b hb hnb => ?_, fun b blk hmb => ?_⟩
            · by_cases hbm : b = m.nextBlock
              · subst hbm
                obtain ⟨blk1, hb1, hk1⟩ := hm1_nb
                exact ⟨m.fresh _ (Nat.le_refl _), blk1, ih2 _ _ hb1, hk1⟩
              · have hnb' : b ∉ m.nextBlock :: blks := by
                  simp only [List.mem_cons, not_or]; exact ⟨hbm, hnb⟩
                obtain ⟨hnone1, blk', hb', hk'⟩ := ih1 b hb hnb'
                rw [hwr_pres b hbm] at hnone1
                exact ⟨hnone1, blk', hb', hk'⟩
            · have hne : b ≠ m.nextBlock := Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hmb)
              exact ih2 b blk ((hwr_pres b hne).trans hmb)
        · cases hp
      · cases hp
    · cases hp

theorem stack_of_pushCallParams {tags : TypeEnv} {m outM : Mem} {base : Nat → UInt64} {idx : Nat}
    {ps : List (Param × Val)} {env outEnv : Env} {outBlks : List BlockId}
    (hp : pushCallParams tags m base idx ps env [] = some (outEnv, outBlks, outM)) :
    ∀ b ∈ outBlks, m.blocks b = none ∧ ∀ blk, outM.blocks b = some blk → blk.kind = .stack := by
  intro b hb
  obtain ⟨hn, blk0, hb0, hk0⟩ := (pushCallParams_stack_blocks hp).1 b hb (by simp)
  exact ⟨hn, fun blk hmb => by rw [hb0] at hmb; cases hmb; exact hk0⟩

theorem stack_of_pushCallParams_eq {tags : TypeEnv} {m outM m' : Mem} {base : Nat → UInt64} {idx : Nat}
    {ps : List (Param × Val)} {env outEnv : Env} {outBlks : List BlockId}
    (hp : pushCallParams tags m base idx ps env [] = some (outEnv, outBlks, outM))
    (heq : ∀ b ∈ outBlks, m'.blocks b = outM.blocks b) :
    ∀ b ∈ outBlks, m.blocks b = none ∧ ∀ blk, m'.blocks b = some blk → blk.kind = .stack := by
  intro b hb
  obtain ⟨hn, hk⟩ := stack_of_pushCallParams hp b hb
  exact ⟨hn, fun blk hmb => hk blk ((heq b hb).symm.trans hmb)⟩

theorem freeStack_eq_of_fresh {m m' : Mem} {bids : List BlockId}
    (hstk : ∀ b ∈ bids, m.blocks b = none ∧ ∀ blk, m'.blocks b = some blk → blk.kind = .stack)
    (heq : ∀ b, b ∉ bids → m'.blocks b = m.blocks b) :
    ∀ b, (m'.freeStack bids).blocks b = m.blocks b := by
  intro b
  by_cases hmem : b ∈ bids
  · obtain ⟨hnone, hk⟩ := hstk b hmem
    simp only [Mem.freeStack, List.contains_eq_mem, hmem, hnone]
    cases hmb : m'.blocks b with
    | none => rfl
    | some blk => simp [hk blk hmb]
  · simp only [Mem.freeStack, List.contains_eq_mem, hmem]
    exact heq b hmem

theorem freeStack_eq_outside {m m' : Mem} {bids : List BlockId} {S : BlockSet}
    (hstk : ∀ b ∈ bids, m.blocks b = none ∧ ∀ blk, m'.blocks b = some blk → blk.kind = .stack)
    (heq : ∀ b, b ∉ bids → ¬ S b → m'.blocks b = m.blocks b) :
    ∀ b, ¬ S b → (m'.freeStack bids).blocks b = m.blocks b := by
  intro b hn
  by_cases hmem : b ∈ bids
  · obtain ⟨hnone, hk⟩ := hstk b hmem
    simp only [Mem.freeStack, List.contains_eq_mem, hmem, hnone]
    cases hmb : m'.blocks b with
    | none => rfl
    | some blk => simp [hk blk hmb]
  · simp only [Mem.freeStack, List.contains_eq_mem, hmem]
    exact heq b hmem hn

theorem readVal_of_block_eq'' {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (hb : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes; simp [hb]

theorem writeVal_readVal_stack_u32 {tags : TypeEnv} {m : Mem} {ba : UInt64} {bv : BitVec 32}
    (hba : ba.toNat % 4 = 0) :
    ∃ m2,
      Sem.writeVal (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 u32Ty (.int .u32 bv) = some m2 ∧
      Sem.readVal tags m2 (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 u32Ty = some (.int .u32 bv) ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 u32Ty (.int .u32 bv) = some m2 ∧
    Sem.readVal tags m2 p.1 0 u32Ty = some (.int .u32 bv) ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨4, 4, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal4 : Mem.isAligned blk1 0 IntKind.u32.align = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hf : (x == m.nextBlock) = false := beq_false_of_ne (hbid ▸ hx)
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x; simp [hf]
  have hlen4 : (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)).length = 4 := encodeInt_length .u32 bv
  have hin : Mem.inBounds blk1 0 (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)).length = true := by
    rw [hlen4, inBounds_iff]
    change 0 ≤ (0 : Int64).toInt ∧ (0 : Int64).toInt.toNat + 4 ≤ 4; decide
  obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
  obtain ⟨blk2, hb2', hal4'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (a := IntKind.u32.align) rfl
  have hrd : m2.readBytes p.1 0 IntKind.u32.bytes = some (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)) := by
    have := readBytes_writeBytes_same hb1 hw
    change m2.readBytes p.1 0 (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)).length = _ at this
    rw [hlen4] at this; exact this
  have hbv : BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
    have hlt := bv.isLt
    change ((bv.toNat : Int) % (2 ^ 32 : Int)).toNat = bv.toNat; omega
  refine ⟨m2, ?_, ?_, writeBytes_nextBlock_eq hw, hbid,
    fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual,
      CTy.intKind?, hal4, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    change p.2.writeBytes p.1 0 (Mem.encodeInt .u32 (BitVec.ofInt IntKind.u32.bits (bv.toNat : Int))) = some m2
    rw [hbv]; exact hw
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb2', hal4', guard_true, hrd,
      pure, Pure.pure]
    have hdec : Mem.decodeInt .u32 (Mem.encodeInt .u32 (bv : BitVec IntKind.u32.bits)) = some bv :=
      decodeInt_encodeInt .u32 bv
    rw [hdec]

private theorem sizeofTy_typedef (tags : TypeEnv) (n : String) (t : CTy) :
    sizeofTy tags (.typedef n t) = sizeofTy tags t := by
  unfold sizeofTy; simp [sizeofAux]

private theorem sizeofTy_u32Ty (tags : TypeEnv) : sizeofTy tags u32Ty = 4 := by
  simp [u32Ty, sizeofTy, sizeofAux]; rfl

private theorem alignofTy_u32Ty (tags : TypeEnv) : alignofTy tags u32Ty = 4 := by
  simp [u32Ty, alignofTy, alignofAux]; rfl

theorem pushCallParams_u32_step {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {bv : BitVec 32} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hp : pushCallParams tags m base idx (({ name := nm, ty := u32Ty }, .int .u32 bv) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 u32Ty = some (.int .u32 bv) ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, u32Ty) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp; dsimp only at hp
  have hsz : max 1 (sizeofTy tags u32Ty) = 4 := by rw [sizeofTy_u32Ty]; decide
  have hal : max 1 (alignofTy tags u32Ty) = 4 := by rw [alignofTy_u32Ty]; decide
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hnb, hbid, hne⟩ := writeVal_readVal_stack_u32 (tags := tags) (bv := bv) hba
        rw [hwr] at hp; exact ⟨_, m2, hbid, hnb, hrd, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem pushCallParams_ptr_u32_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 : String} {el : CTy} {v1 : Val} {bv : BitVec 32} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po) :
    ∃ base outEnv outBlks outM,
      pushCallParams tags m base idx
        [({ name := nm1, ty := .ptr el }, v1), ({ name := nm2, ty := u32Ty }, .int .u32 bv)] env blks =
        some (outEnv, outBlks, outM) := by
  refine ⟨fun _ => 0, ?_⟩
  obtain ⟨m1, hwr1, _, _, _, _, _⟩ := writeVal_readVal_stack_ptr_rw (tags := tags) (m := m) (el := el) (ba := 0) (by decide) hv1
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_u32 (tags := tags) (m := m1) (ba := 0) (bv := bv) (by decide)
  have hsz1 : max 1 (sizeofTy tags (.ptr el)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el)) = 8 := by simp [alignofTy, alignofAux]
  have hsz2 : max 1 (sizeofTy tags u32Ty) = 4 := by rw [sizeofTy_u32Ty]; decide
  have hal2 : max 1 (alignofTy tags u32Ty) = 4 := by rw [alignofTy_u32Ty]; decide
  have h8lt : (8 : Nat) < ptrDiffLimit := by decide
  have h4lt : (4 : Nat) < ptrDiffLimit := by decide
  have h8pos : (0 : Nat) < 8 := by decide
  have h4pos : (0 : Nat) < 4 := by decide
  have h8m : (0 : UInt64).toNat % 8 = 0 := by decide
  have h4m : (0 : UInt64).toNat % 4 = 0 := by decide
  unfold pushCallParams; simp only [hsz1, hal1, CTy.stripConst, h8lt, h8pos, h8m, ↓reduceDIte, hwr1, Option.bind]
  unfold pushCallParams; simp only [hsz2, hal2, CTy.stripConst, h4lt, h4pos, h4m, ↓reduceDIte, hwr2, Option.bind]
  exact ⟨_, _, _, rfl⟩

/-- Write an integer value into an aligned in-bounds field inside a writable struct block. -/
theorem write_field_int {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {foff : Nat} {ty : CTy} {k : IntKind} {v : Val} {vk : IntKind} {vv : Int}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (halBlk : Mem.isAligned blk off 8 = true)
    (hoLo : 0 ≤ off.toInt) (hhi : off.toInt.toNat + foff + k.bytes ≤ blk.size)
    (hdvd8 : k.align ∣ 8) (hdvdOff : foff % k.align = 0)
    (hnc : ty.isConst = false) (hu : ty.unqual = .int k)
    (hv : valAsInt? v = some (vk, vv)) :
    let pos := Int64.ofInt (off.toInt + foff)
    let bv := BitVec.ofInt k.bits vv
    ∃ m' blk',
      Sem.writeVal m b pos ty v = some m' ∧
      Sem.readVal tags m' b pos ty = some (.int k bv) ∧
      m'.blocks b = some blk' ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧
      blk'.align = blk.align ∧ blk'.baseAddr = blk.baseAddr ∧
      Mem.isAligned blk' off 8 = true ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∀ i, (i < off.toInt.toNat + foff ∨ off.toInt.toNat + foff + k.bytes ≤ i) → blk'.bytes i = blk.bytes i) := by
  have hposLt : off.toInt.toNat + foff < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hposToInt : (Int64.ofInt (off.toInt + foff)).toInt = off.toInt + foff := by
    have hEq : off.toInt + (foff : Int) = ((off.toInt.toNat + foff : Nat) : Int) := by omega
    rw [hEq]; exact int64_ofNat_toInt hposLt
  have halPos : Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) k.align = true := by
    unfold Mem.isAligned at halBlk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halBlk ⊢
    obtain ⟨⟨_, _⟩, hmod8⟩ := halBlk
    obtain ⟨c, hc⟩ := hdvd8
    have hpos : 0 < k.align := by cases k <;> decide
    have hdvdBase : k.align ∣ (blk.baseAddr.toNat + off.toInt.toNat) :=
      Nat.dvd_trans ⟨c, hc⟩ (Nat.dvd_of_mod_eq_zero hmod8)
    refine ⟨⟨by omega, hpos⟩, ?_⟩
    have htn : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
    rw [htn, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvdBase, hdvdOff]; simp
  have hinPos : Mem.inBounds blk (Int64.ofInt (off.toInt + foff)) (Mem.encodeInt k (BitVec.ofInt k.bits vv)).length = true := by
    rw [encodeInt_length, inBounds_iff, hposToInt]; omega
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hinPos
  have hb' := writeBytes_blocks_eq hb hwr
  have halPos' : ∀ blk', blk'.baseAddr = blk.baseAddr → Mem.isAligned blk' (Int64.ofInt (off.toInt + foff)) k.align = true :=
    fun blk' hba => by unfold Mem.isAligned at halPos ⊢; rwa [hba]
  have hik : ty.unqual.intKind? = some k := by rw [hu]; rfl
  have hrd : m'.readBytes b (Int64.ofInt (off.toInt + foff)) k.bytes = some (Mem.encodeInt k (BitVec.ofInt k.bits vv)) := by
    have := readBytes_writeBytes_same hb hwr; rwa [encodeInt_length] at this
  refine ⟨m', _, ?_, ?_, hb', hp, rfl, rfl, rfl, halBlk, writeBytes_nextBlock_eq hwr,
    fun x hx => writeBytes_blocks_ne hwr hx, fun i hi => ?_⟩
  · unfold Sem.writeVal
    simp only [hnc, Bool.not_false, guard_true, bind, Option.bind, hb, hu, CTy.unqual, CTy.intKind?, halPos, hv, hwr]
  · obtain ⟨blk', hb'_eq, hba'⟩ : ∃ blk', m'.blocks b = some blk' ∧ blk'.baseAddr = blk.baseAddr :=
      ⟨_, hb', rfl⟩
    unfold Sem.readVal
    simp only [hu, CTy.unqual, CTy.intKind?, bind, Option.bind, hb'_eq, halPos' blk' hba', guard_true,
      hrd, decodeInt_encodeInt, pure, Pure.pure]
  · have htn : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
    have hlen : (Mem.encodeInt k (BitVec.ofInt k.bits vv)).length = k.bytes := encodeInt_length k _
    have hnot : ¬ ((Int64.ofInt (off.toInt + foff)).toInt.toNat ≤ i ∧
        i < (Int64.ofInt (off.toInt + foff)).toInt.toNat + (Mem.encodeInt k (BitVec.ofInt k.bits vv)).length) := by omega
    dsimp only; rw [ite_eq_right_iff]; intro h; exact absurd h hnot

/-- Write a pointer value (`null` or `.ptr pb po`) into an 8-byte aligned field inside a writable struct block. -/
theorem write_field_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {foff : Nat} {el : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (halBlk : Mem.isAligned blk off 8 = true)
    (hoLo : 0 ≤ off.toInt) (hhi : off.toInt.toNat + foff + 8 ≤ blk.size)
    (hdvdOff : foff % 8 = 0) (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    let pos := Int64.ofInt (off.toInt + foff)
    ∃ m' blk',
      Sem.writeVal m b pos (.ptr el) v = some m' ∧
      Sem.readVal tags m' b pos (.ptr el) = some v ∧
      m'.blocks b = some blk' ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧
      blk'.align = blk.align ∧ blk'.baseAddr = blk.baseAddr ∧
      Mem.isAligned blk' off 8 = true ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∀ i, (i < off.toInt.toNat + foff ∨ off.toInt.toNat + foff + 8 ≤ i) → blk'.bytes i = blk.bytes i) := by
  have hposLt : off.toInt.toNat + foff < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hposToInt : (Int64.ofInt (off.toInt + foff)).toInt = off.toInt + foff := by
    have hEq : off.toInt + (foff : Int) = ((off.toInt.toNat + foff : Nat) : Int) := by omega
    rw [hEq]; exact int64_ofNat_toInt hposLt
  have halPos : Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) 8 = true := by
    unfold Mem.isAligned at halBlk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halBlk ⊢
    obtain ⟨⟨_, _⟩, hmod8⟩ := halBlk
    refine ⟨⟨by omega, by decide⟩, ?_⟩
    have htn : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
    rw [htn, ← Nat.add_assoc, Nat.add_mod, hmod8, hdvdOff]
  have halPos' : ∀ blk', blk'.baseAddr = blk.baseAddr → Mem.isAligned blk' (Int64.ofInt (off.toInt + foff)) 8 = true :=
    fun blk' hba => by unfold Mem.isAligned at halPos ⊢; rwa [hba]
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · have hin : Mem.inBounds blk (Int64.ofInt (off.toInt + foff)) Mem.encodeNull.length = true := by
      rw [encodeNull_length, inBounds_iff, hposToInt]; omega
    obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin
    have hb' := writeBytes_blocks_eq hb hwr
    have hrd : m'.readBytes b (Int64.ofInt (off.toInt + foff)) 8 = some Mem.encodeNull := by
      have := readBytes_writeBytes_same hb hwr; rwa [encodeNull_length] at this
    refine ⟨m', _, ?_, ?_, hb', hp, rfl, rfl, rfl, halBlk, writeBytes_nextBlock_eq hwr,
      fun x hx => writeBytes_blocks_ne hwr hx, fun i hi => ?_⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, halPos, hwr]
    · obtain ⟨blk', hb'_eq, hba'⟩ : ∃ blk', m'.blocks b = some blk' ∧ blk'.baseAddr = blk.baseAddr :=
        ⟨_, hb', rfl⟩
      unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hb'_eq, halPos' blk' hba', guard_true, hrd, decodePtr_encodeNull, pure, Pure.pure]
    · have htn : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
      have hlen : Mem.encodeNull.length = 8 := encodeNull_length
      have hnot : ¬ ((Int64.ofInt (off.toInt + foff)).toInt.toNat ≤ i ∧
          i < (Int64.ofInt (off.toInt + foff)).toInt.toNat + Mem.encodeNull.length) := by omega
      dsimp only; rw [ite_eq_right_iff]; intro h; exact absurd h hnot
  · have hin : Mem.inBounds blk (Int64.ofInt (off.toInt + foff)) (Mem.encodePtr pb po).length = true := by
      rw [encodePtr_length, inBounds_iff, hposToInt]; omega
    obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin
    have hb' := writeBytes_blocks_eq hb hwr
    have hrd : m'.readBytes b (Int64.ofInt (off.toInt + foff)) 8 = some (Mem.encodePtr pb po) := by
      have := readBytes_writeBytes_same hb hwr; rwa [encodePtr_length] at this
    refine ⟨m', _, ?_, ?_, hb', hp, rfl, rfl, rfl, halBlk, writeBytes_nextBlock_eq hwr,
      fun x hx => writeBytes_blocks_ne hwr hx, fun i hi => ?_⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, halPos, hwr]
    · obtain ⟨blk', hb'_eq, hba'⟩ : ∃ blk', m'.blocks b = some blk' ∧ blk'.baseAddr = blk.baseAddr :=
        ⟨_, hb', rfl⟩
      unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hb'_eq, halPos' blk' hba', guard_true, hrd, decodePtr_encodePtr, pure, Pure.pure]
    · have htn : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
      have hlen : (Mem.encodePtr pb po).length = 8 := encodePtr_length pb po
      have hnot : ¬ ((Int64.ofInt (off.toInt + foff)).toInt.toNat ≤ i ∧
          i < (Int64.ofInt (off.toInt + foff)).toInt.toNat + (Mem.encodePtr pb po).length) := by omega
      dsimp only; rw [ite_eq_right_iff]; intro h; exact absurd h hnot

/-- Preserve `Sem.readVal` inside block `b` when bytes outside `[off, off + sz)` are changed. -/
theorem readVal_of_same_slice {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {blk1 blk2 : Block}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hsz : blk2.size = blk1.size) (hba : blk2.baseAddr = blk1.baseAddr)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty → blk2.bytes i = blk1.bytes i)
    (hty : (∃ k, ty.unqual = .int k) ∨ (∃ el, ty.unqual = .ptr el))
    (hszEq : ∀ k, ty.unqual = .int k → sizeofTy tags ty = k.bytes)
    (hptrEq : ∀ el, ty.unqual = .ptr el → sizeofTy tags ty = 8) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have halEq : ∀ a, Mem.isAligned blk2 off a = Mem.isAligned blk1 off a := by
    intro a; unfold Mem.isAligned; rw [hba]
  have hrbEq : ∀ n, n = sizeofTy tags ty → m2.readBytes b off n = m1.readBytes b off n := by
    intro n hn
    unfold Mem.readBytes
    have hinEq : Mem.inBounds blk2 off n = Mem.inBounds blk1 off n := by
      unfold Mem.inBounds; rw [hsz]
    simp only [hb1, hb2, hinEq, bind, Option.bind]
    cases hin : Mem.inBounds blk1 off n with
    | false => rfl
    | true =>
      simp only [guard_true, pure, Pure.pure, Option.some.injEq]
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_map, List.getElem_range]
        have hilt : i < n := by simp at hi; exact hi
        exact hbytes (off.toInt.toNat + i) (by omega) (by omega)
  rcases hty with ⟨k, hu⟩ | ⟨el, hu⟩
  · unfold Sem.readVal
    simp only [hb1, hb2, hu, CTy.unqual, CTy.intKind?, bind, Option.bind, halEq]
    rw [hrbEq k.bytes (hszEq k hu).symm]
  · unfold Sem.readVal
    simp only [hb1, hb2, hu, bind, Option.bind, halEq]
    rw [hrbEq 8 (hptrEq el hu).symm]

/-- External call helper for `calloc(1, n)` under `rtmpExt`. -/
theorem wpt_call_calloc {prog : Prog} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {n : Nat} (hnLt : n < ptrDiffLimit)
    (hnfn : prog.fns "calloc" = none)
    (hnull : WPTermSep prog strict rtmpExt
      (.running (.expr (.ret (.rval .null (.ptr .void)) fs) ctx []) env blks m os k) Φ)
    (hok : ∀ (base : UInt64) (hba : base.toNat % 16 = 0) (bid : BlockId) (m' : Mem),
      m.alloc (1 * n) 16 .rw .heap base (fun _ => .byte 0) (by omega) (by decide) hba = (bid, m') →
      WPTermSep prog strict rtmpExt
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr .void)) fs) ctx []) env blks m' os k) Φ) :
    WPTermSep prog strict rtmpExt
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 n)) (.int .u64))
        (.callArgF "calloc" (.fnPtr (.ptr .void) [sizeTTy, sizeTTy] false)
          [(.int .i32 1, .int .i32)] [] :: fs)) ctx []) env blks m os k) Φ := by
  have hd : stepDet prog strict
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 n)) (.int .u64))
        (.callArgF "calloc" (.fnPtr (.ptr .void) [sizeTTy, sizeTTy] false)
          [(.int .i32 1, .int .i32)] [] :: fs)) ctx []) env blks m os k) =
      some (.callFn "calloc" (.fnPtr (.ptr .void) [sizeTTy, sizeTTy] false)
        [(.int .i32 1, .int .i32), (.int .u64 (BitVec.ofNat 64 n), .int .u64)] fs ctx env blks m os k) := rfl
  have hc1 : castVal m sizeTTy (.int .i32 1#IntKind.i32.bits) = some (.int .u64 (BitVec.ofNat 64 1)) := by
    unfold castVal sizeTTy ofIntCast
    simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, IntKind.signed, Option.some.injEq]
    rfl
  have hc2 : castVal m sizeTTy (.int .u64 (BitVec.ofNat 64 n)) = some (.int .u64 (BitVec.ofNat 64 n)) := by
    unfold castVal sizeTTy ofIntCast
    simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, IntKind.signed, Option.some.injEq]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 64 := (BitVec.ofNat 64 n).isLt
    change (BitVec.ofInt 64 (BitVec.ofNat 64 n).toNat).toNat = (BitVec.ofNat 64 n).toNat
    rw [BitVec.toNat_ofInt]
    change (((BitVec.ofNat 64 n).toNat : Int) % (2 ^ 64 : Int)).toNat = (BitVec.ofNat 64 n).toNat; omega
  have hco : coerceCallArgs m [sizeTTy, sizeTTy] false
      [(.int .i32 1, .int .i32), (.int .u64 (BitVec.ofNat 64 n), .int .u64)] =
      some [.int .u64 (BitVec.ofNat 64 1), .int .u64 (BitVec.ofNat 64 n)] := by
    unfold coerceCallArgs; simp [hc1, hc2]
  have hmemC : "calloc" ∈ rtmpExtSyms := by simp [rtmpExtSyms]
  have hex : ∃ ret m' os', rtmpExt "calloc" [.int .u64 (BitVec.ofNat 64 1), .int .u64 (BitVec.ofNat 64 n)] m os (.ok ret m' os') :=
    ⟨.null, m, os, by unfold rtmpExt restrictExt; simp only [hmemC, ↓reduceIte, Libc.ExtStep]; exact Libc.ExtOk.calloc_null 1 n m os⟩
  have hnoub : ¬ rtmpExt "calloc" [.int .u64 (BitVec.ofNat 64 1), .int .u64 (BitVec.ofNat 64 n)] m os .ub := by
    unfold rtmpExt restrictExt; simp only [hmemC, ↓reduceIte, Libc.ExtStep]
    intro h; exact h ⟨.null, m, os, Libc.ExtOk.calloc_null 1 n m os⟩
  refine wpt_call_ext hd hnfn rfl hco hex hnoub ?_
  intro ret m' os' hext
  unfold rtmpExt restrictExt at hext
  simp only [hmemC, ↓reduceIte, Libc.ExtStep] at hext
  generalize hfn : ("calloc" : String) = fn at hext
  generalize hargs : ([.int .u64 (BitVec.ofNat 64 1), .int .u64 (BitVec.ofNat 64 n)] : List Val) = al at hext
  cases hext with
  | calloc_null k' n' _ _ =>
    exact hnull
  | calloc_ok k' n' hsz' base hba _ _ bid _ halloc =>
    injection hargs with he1 hrest; injection hrest with he2 _
    injection he1 with _ hk1; injection he2 with _ hn1
    have hkn : k' * n' = 1 * n := by
      have hk1' : (BitVec.ofNat 64 k').toNat = (BitVec.ofNat 64 1).toNat := congrArg BitVec.toNat hk1.symm
      have hn1' : (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 n).toNat := congrArg BitVec.toNat hn1.symm
      have hlim : ptrDiffLimit = 2 ^ 63 := rfl
      have h1lt : 1 < 2 ^ 64 := by decide
      have hnlt64 : n < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt] at hk1'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt64] at hn1'
      by_cases hk0 : k' = 0
      · subst hk0; simp at hk1'
      · by_cases hn0 : n' = 0
        · subst hn0; simp at hn1'; subst hn1'; simp
        · have hklt : k' < 2 ^ 64 := by
            have : k' ≤ k' * n' := Nat.le_mul_of_pos_right k' (Nat.pos_of_ne_zero hn0); omega
          have hnlt' : n' < 2 ^ 64 := by
            have : n' ≤ k' * n' := Nat.le_mul_of_pos_left n' (Nat.pos_of_ne_zero hk0); omega
          rw [Nat.mod_eq_of_lt hklt] at hk1'
          rw [Nat.mod_eq_of_lt hnlt'] at hn1'
          rw [hk1', hn1']
    have halloc' : m.alloc (1 * n) 16 .rw .heap base (fun _ => .byte 0) (by omega) (by decide) hba = (bid, m') := by
      have heqA : ∀ (s1 s2 : Nat) (hs1 : s1 < ptrDiffLimit) (hs2 : s2 < ptrDiffLimit), s1 = s2 →
          m.alloc s1 16 .rw .heap base (fun _ => .byte 0) hs1 (by decide) hba =
          m.alloc s2 16 .rw .heap base (fun _ => .byte 0) hs2 (by decide) hba := by
        intro s1 s2 hs1 hs2 h; subst h; rfl
      exact (heqA (k' * n') (1 * n) hsz' (by omega) hkn).symm.trans halloc
    exact hok base hba bid m' halloc'
  | lseek_ok _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | printf_zero _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | printf_ok _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | _ => exact absurd hfn (by decide)

/-- External call helper for `free(v)` under `rtmpExt` (either `v = .null` or `v = .ptr bf 0` with `.heap`). -/
theorem wpt_call_free {prog : Prog} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {v : Val} {vty : CTy}
    (hnfn : prog.fns "free" = none)
    (hv : v = .null ∨ ∃ bf m', v = .ptr bf 0 ∧ m.free bf = some m')
    (hkNull : v = .null →
      WPTermSep prog strict rtmpExt (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m os k) Φ)
    (hkPtr : ∀ bf m', v = .ptr bf 0 → m.free bf = some m' →
      WPTermSep prog strict rtmpExt (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m' os k) Φ) :
    WPTermSep prog strict rtmpExt
      (.running (.expr (.ret (.rval v vty)
        (.callArgF "free" (.fnPtr .void [.ptr .void] false) [] [] :: fs)) ctx []) env blks m os k) Φ := by
  have hd : stepDet prog strict
      (.running (.expr (.ret (.rval v vty)
        (.callArgF "free" (.fnPtr .void [.ptr .void] false) [] [] :: fs)) ctx []) env blks m os k) =
      some (.callFn "free" (.fnPtr .void [.ptr .void] false) [(v, vty)] fs ctx env blks m os k) := by
    rcases hv with rfl | ⟨_, _, rfl, _⟩ <;> rfl
  have hcast : castVal m (.ptr .void) v = some v := by
    rcases hv with rfl | ⟨bf, _, rfl, _⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr .void] false [(v, vty)] = some [v] := by
    unfold coerceCallArgs; simp [hcast]
  have hmemF : "free" ∈ rtmpExtSyms := by simp [rtmpExtSyms, memExtSyms]
  have hex : ∃ ret m' os', rtmpExt "free" [v] m os (.ok ret m' os') := by
    rcases hv with rfl | ⟨bf, m', rfl, hfr⟩
    · exact ⟨.void, m, os, by unfold rtmpExt restrictExt; simp only [hmemF, ↓reduceIte, Libc.ExtStep]; exact Libc.ExtOk.free_null m os⟩
    · exact ⟨.void, m', os, by unfold rtmpExt restrictExt; simp only [hmemF, ↓reduceIte, Libc.ExtStep]; exact Libc.ExtOk.free_ok bf m m' os hfr⟩
  have hnoub : ¬ rtmpExt "free" [v] m os .ub := by
    unfold rtmpExt restrictExt; simp only [hmemF, ↓reduceIte, Libc.ExtStep]
    obtain ⟨r, m', o', h⟩ := hex
    unfold rtmpExt restrictExt at h; simp only [hmemF, ↓reduceIte, Libc.ExtStep] at h
    intro hbad; exact hbad ⟨r, m', o', h⟩
  refine wpt_call_ext hd hnfn rfl hco hex hnoub ?_
  intro ret m' os' hext
  unfold rtmpExt restrictExt at hext
  simp only [hmemF, ↓reduceIte, Libc.ExtStep] at hext
  generalize hfn : ("free" : String) = fn at hext
  generalize hargs : ([v] : List Val) = al at hext
  cases hext with
  | free_null =>
    injection hargs with hv0 _; exact hkNull hv0
  | free_ok bf _ _ _ hfr =>
    injection hargs with hv0 _; exact hkPtr bf m' hv0 hfr
  | lseek_ok _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | printf_zero _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | printf_ok _ hf => rcases hf with rfl | rfl <;> exact absurd hfn (by decide)
  | _ => exact absurd hfn (by decide)

private theorem mem_free_of_heap {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) :
    ∃ m', m.free b = some m' ∧ m'.blocks b = none ∧ (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      m'.nextBlock = m.nextBlock := by
  unfold Mem.free; simp only [hb, hk, beq_self_eq_true, ↓reduceIte]
  refine ⟨_, rfl, by simp, fun x hx => by simp [beq_eq_false_iff_ne.mpr hx], rfl⟩

/-! ## 3. Group 1 — Pure Constants & TLS Stubs (4 Public APIs) -/

theorem libVersion_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_LibVersion_contract.paramTys.length) :
    ∃ s, callState prog env m os "RTMP_LibVersion" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_LibVersion_contract.retTy rv ∧
        RTMP_LibVersion_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_LibVersion" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_LibVersion" b ∨
          RTMP_LibVersion_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  cases args with | cons _ _ => cases hlen | nil =>
  have ⟨_, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hfn : prog.fns "RTMP_LibVersion" = some rtmpTU_fn_RTMP_LibVersion := hfns ▸ fn_RTMP_LibVersion
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_LibVersion)
    (allowed := RTMP_LibVersion_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [])
    (retTy := RTMP_LibVersion_contract.retTy)
    (Post := fun rv m' _ => RTMP_LibVersion_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_LibVersion
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn (by rfl) ⟨fun _ => 0, _, [], m, rfl⟩ ?_
  intro _ callEnv callBlks m1 hp
  cases hp
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_return_block_stop (rt := .int .i32) (cv := .int .i32 131840#32) rfl (castVal_i32_self _ _) (castVal_i32_self _ _) ?_
  simp only [freeStack_nil']
  refine ⟨framePreserved_of_blocks_eq (fun _ => rfl), ⟨131840#32, rfl⟩, ?_⟩
  simp [RTMP_LibVersion_contract]

theorem tlsAllocServerContext_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_TLS_AllocServerContext_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ RTMP_TLS_AllocServerContext_contract.paramTys.zip args → ValHasCTy ty v) :
    ∃ s, callState prog env m os "RTMP_TLS_AllocServerContext" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_TLS_AllocServerContext_contract.retTy rv ∧
        RTMP_TLS_AllocServerContext_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_TLS_AllocServerContext" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_TLS_AllocServerContext" b ∨
          RTMP_TLS_AllocServerContext_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨cert, _ | ⟨key, _ | _⟩⟩ <;> try cases hlen
  have hcert : cert = .null ∨ ∃ b o, cert = .ptr b o := by
    simpa [RTMP_TLS_AllocServerContext_contract, ValHasCTy, CTy.unqual] using htyped _ _ (.head _)
  have hkey : key = .null ∨ ∃ b o, key = .ptr b o := by
    simpa [RTMP_TLS_AllocServerContext_contract, ValHasCTy, CTy.unqual] using htyped _ _ (.tail _ (.head _))
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hfn : prog.fns "RTMP_TLS_AllocServerContext" = some rtmpTU_fn_RTMP_TLS_AllocServerContext :=
    hfns ▸ fn_RTMP_TLS_AllocServerContext
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_TLS_AllocServerContext.params.map (·.ty)) false
      [(cert, .void), (key, .void)] = some [cert, key] := by
    unfold coerceCallArgs
    have hc1 : castVal m (.ptr (.const_ (.int .i8))) cert = some cert := by rcases hcert with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hc2 : castVal m (.ptr (.const_ (.int .i8))) key = some key := by rcases hkey with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp [rtmpTU_fn_RTMP_TLS_AllocServerContext, hc1, hc2]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_TLS_AllocServerContext)
    (allowed := RTMP_TLS_AllocServerContext_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [cert, key])
    (retTy := RTMP_TLS_AllocServerContext_contract.retTy)
    (Post := fun rv m' _ => RTMP_TLS_AllocServerContext_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [cert, key] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_TLS_AllocServerContext
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr2_exists (tags := prog.tags) (m := m) (idx := 0) hcert hkey) ?_
  intro base callEnv callBlks m2 hp
  have hstk12 := stack_of_pushCallParams hp
  obtain ⟨b1, m1, hb1, hnb1, _, hne1, hp1⟩ := pushCallParams_ptr_step hcert hp
  obtain ⟨b2, m2_, hb2, hnb2, _, hne2, hp2⟩ := pushCallParams_ptr_step hkey hp1
  cases hp2
  -- Body: void * ctx = ((void *)0); return ctx;
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
  have hcast0 : castVal m2 (.ptr .void) (ofIntCast .i32 0) = some .null := by
    unfold castVal ofIntCast; simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
  refine wpt_cast hcast0 ?_
  have hsz8 : max 1 (sizeofTy prog.tags (.ptr .void)) < ptrDiffLimit := by
    rw [htags]; simp [sizeofTy, sizeofAux]; decide
  have hal8 : 0 < max 1 (alignofTy prog.tags (.ptr .void)) := by
    rw [htags]; simp [alignofTy, alignofAux]
  refine wpt_local_init (d := { name := "ctx", ty := .ptr .void, init? := some (.expr (.paren (.cast (.ptr .void) (.lit 0)))) }) hsz8 hal8 ?_
  intro ba3 b3 m3 hba3 halloc3
  have hszEq : max 1 (sizeofTy prog.tags (.ptr .void)) = 8 := by simp [sizeofTy, sizeofAux]
  have halEq : max 1 (alignofTy prog.tags (.ptr .void)) = 8 := by simp [alignofTy, alignofAux]
  obtain ⟨hb3, hnb3, hblk3, hne3⟩ := alloc_eq_prop halloc3
  have hin3 : Mem.inBounds ⟨max 1 (sizeofTy prog.tags (.ptr .void)), max 1 (alignofTy prog.tags (.ptr .void)),
      .rw, .stack, ba3, fun _ => .undef, hsz8, hal8, hba3⟩ 0 Mem.encodeNull.length = true := by
    rw [encodeNull_length, inBounds_iff]
    change 0 ≤ (0 : Int64).toInt ∧ (0 : Int64).toInt.toNat + 8 ≤ max 1 (sizeofTy prog.tags (.ptr .void))
    rw [hszEq]; decide
  obtain ⟨m4, hmw⟩ := writeBytes_eq_some hblk3 rfl hin3
  have halm : Mem.isAligned ⟨max 1 (sizeofTy prog.tags (.ptr .void)), max 1 (alignofTy prog.tags (.ptr .void)),
      .rw, .stack, ba3, fun _ => .undef, hsz8, hal8, hba3⟩ 0 8 = true := by
    simpa [halEq] using mem_isAligned_zero ⟨max 1 (sizeofTy prog.tags (.ptr .void)),
      max 1 (alignofTy prog.tags (.ptr .void)), .rw, .stack, ba3, fun _ => .undef, hsz8, hal8, hba3⟩
  have hcn : castVal m3 (.ptr .void) .null = some .null := rfl
  have hwr3 : writePlace prog.tags m3 b3 0 (.ptr .void) (.rval .null (.ptr .void)) = some (.rval .null (.ptr .void), m4) := by
    unfold writePlace Sem.writeVal
    simp only [hcn, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hblk3, CTy.unqual, halm, hmw, pure, Pure.pure]
  obtain ⟨blk4, hb4, hal4⟩ := writeBytes_blocks_isAligned_zero hblk3 hmw (a := 8) halEq
  have hrd4 : Sem.readVal prog.tags m4 b3 0 (.ptr .void) = some .null := by
    have hrb := readBytes_writeBytes_same hblk3 hmw
    rw [encodeNull_length] at hrb
    unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hb4, hal4, guard_true, hrb, decodePtr_encodeNull, pure, Pure.pure]
  refine ⟨.rval .null (.ptr .void), m4, hwr3, ?_⟩
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd4 ?_
  refine wpt_return_stmts_block_stop (v := .null) (rt := .ptr .void) (cv := .null) rfl rfl rfl ?_
  have hb3_ne2 : b2 ≠ b3 := by rw [hb2, hb3, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hb3_ne1 : b1 ≠ b3 := by
    rw [hb1, hb3, hnb2, hnb1]; exact Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
  have hstk3 : ∀ x ∈ [b3, b2, b1], m.blocks x = none ∧ ∀ blk, m4.blocks x = some blk → blk.kind = .stack := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · subst x; refine ⟨m.fresh _ (by rw [hb3, hnb2, hnb1]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)), fun blk hmb => ?_⟩
      have hwb := writeBytes_blocks_eq hblk3 hmw; rw [hwb] at hmb; cases hmb; rfl
    · subst x; obtain ⟨hn, hk⟩ := hstk12 b2 (by simp)
      exact ⟨hn, fun blk hmb => hk blk (((writeBytes_blocks_ne hmw hb3_ne2).trans (hne3 b2 hb3_ne2)).symm.trans hmb)⟩
    · subst x; obtain ⟨hn, hk⟩ := hstk12 b1 (by simp)
      exact ⟨hn, fun blk hmb => hk blk (((writeBytes_blocks_ne hmw hb3_ne1).trans (hne3 b1 hb3_ne1)).symm.trans hmb)⟩
  have hfs3 : ∀ x, (((m4.freeStack [b3]).freeStack [b2, b1]).freeStack []).blocks x = m.blocks x := by
    intro x; rw [freeStack_nil']
    by_cases h12 : x ∈ [b2, b1]
    · obtain ⟨hn, hk⟩ := hstk3 x (by simp at h12 ⊢; exact Or.inr h12)
      have hxne3 : x ≠ b3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h12; rcases h12 with rfl | rfl; exact hb3_ne2; exact hb3_ne1
      simp only [Mem.freeStack, List.contains_eq_mem, h12, List.mem_singleton, hxne3, hn]
      cases hmb : m4.blocks x with
      | none => rfl
      | some blk => simp [hk blk hmb]
    · by_cases h3 : x = b3
      · subst x
        obtain ⟨hn, hk⟩ := hstk3 b3 (by simp)
        simp only [Mem.freeStack, List.contains_eq_mem, h12, List.mem_singleton, hn]
        cases hmb : m4.blocks b3 with
        | none => rfl
        | some blk => simp [hk blk hmb]
      · simp only [Mem.freeStack, List.contains_eq_mem, h12, List.mem_singleton, h3]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h12
        exact (writeBytes_blocks_ne hmw h3).trans ((hne3 x h3).trans ((hne2 x h12.1).trans (hne1 x h12.2)))
  exact ⟨framePreserved_of_blocks_eq hfs3, Or.inl rfl, rfl⟩

theorem tlsFreeServerContext_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_TLS_FreeServerContext_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ RTMP_TLS_FreeServerContext_contract.paramTys.zip args → ValHasCTy ty v) :
    ∃ s, callState prog env m os "RTMP_TLS_FreeServerContext" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_TLS_FreeServerContext_contract.retTy rv ∧
        RTMP_TLS_FreeServerContext_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_TLS_FreeServerContext" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_TLS_FreeServerContext" b ∨
          RTMP_TLS_FreeServerContext_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨ctx, _ | _⟩ <;> try cases hlen
  have hctx : ctx = .null ∨ ∃ b o, ctx = .ptr b o := by
    simpa [RTMP_TLS_FreeServerContext_contract, ValHasCTy, CTy.unqual] using htyped _ _ (.head _)
  have ⟨_, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hfn : prog.fns "RTMP_TLS_FreeServerContext" = some rtmpTU_fn_RTMP_TLS_FreeServerContext :=
    hfns ▸ fn_RTMP_TLS_FreeServerContext
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_TLS_FreeServerContext.params.map (·.ty)) false
      [(ctx, .void)] = some [ctx] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr .void) ctx = some ctx := by rcases hctx with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp [rtmpTU_fn_RTMP_TLS_FreeServerContext, hc]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_TLS_FreeServerContext)
    (allowed := RTMP_TLS_FreeServerContext_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [ctx])
    (retTy := RTMP_TLS_FreeServerContext_contract.retTy)
    (Post := fun rv m' _ => RTMP_TLS_FreeServerContext_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [ctx] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_TLS_FreeServerContext
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) hctx) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, _, hne1, hp1⟩ := pushCallParams_ptr_step hctx hp
  cases hp1
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine WPTermSep.ret ?_
  simp only [freeStack_nil']
  refine ⟨framePreserved_of_blocks_eq (freeStack_eq_of_fresh (bids := [b1]) hstk1
    (fun x hx => by simp at hx; exact hne1 x hx)), rfl, trivial⟩

theorem tlsAccept_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_TLS_Accept_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ RTMP_TLS_Accept_contract.paramTys.zip args → ValHasCTy ty v) :
    ∃ s, callState prog env m os "RTMP_TLS_Accept" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_TLS_Accept_contract.retTy rv ∧
        RTMP_TLS_Accept_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_TLS_Accept" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_TLS_Accept" b ∨
          RTMP_TLS_Accept_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | ⟨ctx, _ | _⟩⟩ <;> try cases hlen
  have hr : r = .null ∨ ∃ b o, r = .ptr b o := by
    simpa [RTMP_TLS_Accept_contract, ValHasCTy, CTy.unqual] using htyped _ _ (.head _)
  have hctx : ctx = .null ∨ ∃ b o, ctx = .ptr b o := by
    simpa [RTMP_TLS_Accept_contract, ValHasCTy, CTy.unqual] using htyped _ _ (.tail _ (.head _))
  have ⟨_, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hfn : prog.fns "RTMP_TLS_Accept" = some rtmpTU_fn_RTMP_TLS_Accept := hfns ▸ fn_RTMP_TLS_Accept
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_TLS_Accept.params.map (·.ty)) false
      [(r, .void), (ctx, .void)] = some [r, ctx] := by
    unfold coerceCallArgs
    have hc1 : castVal m (.ptr rtmpTy) r = some r := by rcases hr with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hc2 : castVal m (.ptr .void) ctx = some ctx := by rcases hctx with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp [rtmpTU_fn_RTMP_TLS_Accept, hc1, hc2]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_TLS_Accept)
    (allowed := RTMP_TLS_Accept_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [r, ctx])
    (retTy := RTMP_TLS_Accept_contract.retTy)
    (Post := fun rv m' _ => RTMP_TLS_Accept_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [r, ctx] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_TLS_Accept
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr2_exists (tags := prog.tags) (m := m) (idx := 0) hr hctx) ?_
  intro _ callEnv callBlks m2 hp
  have hstk12 := stack_of_pushCallParams hp
  obtain ⟨b1, m1, hb1, hnb1, _, hne1, hp1⟩ := pushCallParams_ptr_step hr hp
  obtain ⟨b2, m2_, hb2, _, _, hne2, hp2⟩ := pushCallParams_ptr_step hctx hp1
  cases hp2
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_return_block_stop (rt := .int .i32) (cv := .int .i32 0) rfl (castVal_i32_self _ _) (castVal_i32_self _ _) ?_
  simp only [freeStack_nil']
  refine ⟨framePreserved_of_blocks_eq (freeStack_eq_of_fresh (bids := [b2, b1]) hstk12 ?_), ⟨0, rfl⟩, ?_⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact (hne2 x hx.1).trans (hne1 x hx.2)
  · simp [RTMP_TLS_Accept_contract]; rfl

/-! ## 4. Group 2 — Global Interrupt Flag (`RTMP_UserInterrupt`) -/

theorem userInterrupt_linked {prog env m0 os0 m os args}
    (hRtmp : RtmpInit prog env m0 os0)
    (_hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_UserInterrupt_contract.paramTys.length) :
    ∃ s, callState prog env m os "RTMP_UserInterrupt" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_UserInterrupt_contract.retTy rv ∧
        RTMP_UserInterrupt_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_UserInterrupt" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_UserInterrupt" b ∨
          RTMP_UserInterrupt_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  cases args with | cons _ _ => cases hlen | nil =>
  obtain ⟨hInit, b_cc, blk_cc, hcc_ne0, hcc_lu, hcc_m0, hcc_k, hcc_p, hcc_sz, hcc_al, hdbg_ne_cc⟩ := hRtmp
  have ⟨htags, hgenv, hfns, _, hstat, herrno, _, _, _, _⟩ := hInit
  have hfn : prog.fns "RTMP_UserInterrupt" = some rtmpTU_fn_RTMP_UserInterrupt :=
    hfns ▸ fn_RTMP_UserInterrupt
  have hcc_lib : LibGlobals os0.errnoBlk m0 b_cc := ⟨blk_cc, hcc_m0, herrno ▸ hcc_ne0, hcc_k⟩
  obtain ⟨blk_cm, hcm, hcm_k, hcm_p, hcm_sz, hcm_al⟩ :=
    (hlg.1 b_cc blk_cc hcc_m0 (herrno ▸ hcc_ne0) hcc_k).2 hcc_p
  have hal4 : Mem.isAligned blk_cm 0 IntKind.i32.align = true := by
    have : IntKind.i32.align = blk_cm.align := by rw [hcm_al, hcc_al]; rfl
    rw [this]; exact mem_isAligned_zero blk_cm
  have hlen4 : (Mem.encodeInt .i32 (BitVec.ofInt 32 1)).length = 4 := encodeInt_length .i32 _
  have hin4 : Mem.inBounds blk_cm 0 (Mem.encodeInt .i32 (BitVec.ofInt 32 1)).length = true := by
    rw [hlen4, inBounds_iff, hcm_sz, hcc_sz]; decide
  obtain ⟨m1, hwr1⟩ := writeBytes_eq_some hcm hcm_p hin4
  have hwrVal : Sem.writeVal m b_cc 0 (.int .i32) (ofIntCast .i32 1) = some m1 := by
    unfold Sem.writeVal ofIntCast
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hcm, CTy.unqual,
      CTy.intKind?, hal4, valAsInt?, IntKind.signed, ↓reduceIte]
    have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
    change m.writeBytes b_cc 0 (Mem.encodeInt .i32 (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt)) = some m1
    rw [h1]; exact hwr1
  have hne1 : ∀ x, x ≠ b_cc → m1.blocks x = m.blocks x := fun x hx => writeBytes_blocks_ne hwr1 hx
  have hlg1 : LogGlobals prog.tags env os0.errnoBlk m0 m1 := by
    refine ⟨fun x blk0 hx0 hne0 hk0 => ?_, ?_⟩
    · obtain ⟨hro, hrw⟩ := hlg.1 x blk0 hx0 hne0 hk0
      constructor
      · intro hpro
        have hmx := hro hpro
        have hxne : x ≠ b_cc := by rintro rfl; rw [hcm] at hmx; cases hmx; rw [hcm_p] at hpro; cases hpro
        exact (hne1 x hxne).trans hmx
      · intro hprw
        obtain ⟨blkm, hmx, hkm, hpm, hszm, halm⟩ := hrw hprw
        by_cases hxb : x = b_cc
        · subst hxb
          have heq : blkm = blk_cm := Option.some.inj (hmx.symm.trans hcm)
          subst heq
          exact ⟨_, writeBytes_blocks_eq hcm hwr1, hkm, hpm, hszm, halm⟩
        · exact ⟨blkm, (hne1 x hxb).trans hmx, hkm, hpm, hszm, halm⟩
    · obtain ⟨bd, td, vd, hdl, hdv⟩ := hlg.2
      exact ⟨bd, td, vd, hdl, by rw [readVal_of_block_eq'' (hne1 bd (hdbg_ne_cc bd td hdl))]; exact hdv⟩
  refine rtmp_direct_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_UserInterrupt)
    (allowed := RTMP_UserInterrupt_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [])
    (retTy := RTMP_UserInterrupt_contract.retTy)
    (Post := fun rv m' _ => RTMP_UserInterrupt_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [] rv m' ())
    hInit (fun _ h => by cases h) proto_RTMP_UserInterrupt
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn (by rfl) ⟨fun _ => 0, _, [], m, rfl⟩ ?_
  intro _ callEnv callBlks m_ hp
  cases hp
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  have hluCC : (prog.fnStatics "RTMP_UserInterrupt" ++ prog.globalEnv).lookup "RTMP_ctrlC" = some (b_cc, .int .i32) := by
    rw [hstat, List.nil_append, hgenv]; exact hcc_lu
  refine wpt_var_lval hluCC (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
  have hcast1 : castVal m (.int .i32) (ofIntCast .i32 1) = some (ofIntCast .i32 1) := castVal_i32_self m _
  refine wpt_assign_scalar rfl hcast1 hwrVal ?_
  refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)))
  refine WPTermSep.ret ?_
  simp only [freeStack_nil']
  refine ⟨framePreserved_of_blocks_all (fun x hx => hne1 x (fun heq => hx (heq ▸ hcc_lib))), hlg1, rfl, trivial⟩

/-! ## 5. Group 3 — Pure `RTMP` Struct Readers (4 Public APIs) -/

theorem isConnected_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_IsConnected_contract.paramTys.length)
    (hpre : RTMP_IsConnected_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_IsConnected" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_IsConnected_contract.retTy rv ∧
        RTMP_IsConnected_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_IsConnected" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_IsConnected" b ∨
          RTMP_IsConnected_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨br, or_, blkr, rfl, hbr, _, _⟩, v, br', or', foff, fty, heqr, hmp, hrd⟩ := hpre
  cases heqr
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hmpEq : foff = 272 ∧ fty = .int .i32 := by
    rw [htags, path_RTMP_sb_socket] at hmp
    simp only [Option.some.injEq, Prod.mk.injEq] at hmp; exact ⟨hmp.1.symm, hmp.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hmpEq
  have hfn : prog.fns "RTMP_IsConnected" = some rtmpTU_fn_RTMP_IsConnected := hfns ▸ fn_RTMP_IsConnected
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_IsConnected.params.map (·.ty)) false [(.ptr br or_, .void)] = some [.ptr br or_] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpTy) (.ptr br or_) = some (.ptr br or_) := rfl
    simp [rtmpTU_fn_RTMP_IsConnected, hc]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_IsConnected)
    (allowed := RTMP_IsConnected_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_])
    (retTy := RTMP_IsConnected_contract.retTy)
    (Post := fun rv m' _ => RTMP_IsConnected_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_IsConnected
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨br, or_, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨br, or_, rfl⟩) hp
  cases hp1
  have hbr_ne : br ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
  have hadd0 : Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 0) = Int64.ofInt (or_.toInt + 272) := by
    rw [Int.add_zero]; exact Int64.ofInt_toInt _
  have hrd' : Sem.readVal prog.tags m1 br (Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 0)) (.int .i32) = some (.int .i32 v) := by
    rw [hadd0, readVal_of_block_eq'' (hne1 br hbr_ne)]; exact hrd
  have hfl1 : fieldLayout? prog.tags rtmpTy "m_sb" = some (272, rtmpSockBufTy) := by rw [htags]; exact field_RTMP_m_sb
  have hfl2 : fieldLayout? prog.tags rtmpSockBufTy "sb_socket" = some (0, .int .i32) := by rw [htags]; exact field_RTMPSockBuf_sb_socket
  -- Body: return r->m_sb.sb_socket != -1;
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  refine wpt_arrow_lval rfl hfl1 ?_
  refine wpt_member_rval hfl2 trivial rfl hrd' ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
  have hun : evalUnary .neg (ofIntCast .i32 1) = some (.int .i32 (-1 : BitVec 32), .int .i32) := rfl
  refine wpt_unary hun ?_
  let res : BitVec 32 := if v == (-1 : BitVec 32) then 0 else 1
  have hbin : applyBinary strict prog.tags m1 .ne (.int .i32 v) (.int .i32) (.int .i32 (-1 : BitVec 32)) (.int .i32) =
      some (.int .i32 res, .int .i32) := by
    have hua : IntKind.usualArith .i32 .i32 = .i32 := by decide
    unfold applyBinary evalIntBinary
    simp only [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, Bool.or_false,
      ↓reduceIte, bind, Option.bind, pure, Pure.pure, hua]
    have h1 : ((-1 : BitVec 32).toInt) = -1 := by decide
    have hbv : BitVec.ofInt 32 v.toInt = v := BitVec.ofInt_toInt
    have hneIff : (v.toInt != -1) = !(v == (-1 : BitVec 32)) := by
      by_cases h : v = (-1 : BitVec 32)
      · subst h; decide
      · have hne : v.toInt ≠ -1 := by intro heq; apply h; rw [← BitVec.ofInt_toInt (x := v), heq]; decide
        have h1' : (v.toInt != -1) = true := bne_iff_ne.mpr hne
        have h2' : (v == (-1 : BitVec 32)) = false := beq_false_of_ne h
        rw [h1', h2']; rfl
    change some (Val.int .i32 (if (BitVec.ofInt 32 v.toInt).toInt != (BitVec.ofInt 32 (-1 : BitVec 32).toInt).toInt then 1 else 0), CTy.int .i32) =
      some (Val.int .i32 res, CTy.int .i32)
    rw [hbv, h1]
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    rw [hm1, hneIff]; dsimp only [res]; cases (v == (-1 : BitVec 32)) <;> rfl
  refine wpt_bin hbin ?_
  refine wpt_return_block_stop (rt := .int .i32) (cv := .int .i32 res) rfl (castVal_i32_self _ _) (castVal_i32_self _ _) ?_
  simp only [freeStack_nil']
  have hfsEq : ∀ x, (m1.freeStack [b1]).blocks x = m.blocks x :=
    freeStack_eq_of_fresh (bids := [b1]) hstk1 (fun x hx => by simp at hx; exact hne1 x hx)
  refine ⟨framePreserved_of_blocks_eq hfsEq, ⟨res, rfl⟩, ?_⟩
  refine ⟨v, ⟨br, or_, 272, .int .i32, rfl, htags ▸ path_RTMP_sb_socket, ?_⟩, ?_⟩
  · rw [readVal_of_block_eq'' (hfsEq br)]; exact hrd
  · dsimp only [res]; cases (v == (-1 : BitVec 32)) <;> decide

theorem socket_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_Socket_contract.paramTys.length)
    (hpre : RTMP_Socket_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_Socket" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_Socket_contract.retTy rv ∧
        RTMP_Socket_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_Socket" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_Socket" b ∨
          RTMP_Socket_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨br, or_, blkr, rfl, hbr, _, _⟩, v, br', or', foff, fty, heqr, hmp, hrd⟩ := hpre
  cases heqr
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hmpEq : foff = 272 ∧ fty = .int .i32 := by
    rw [htags, path_RTMP_sb_socket] at hmp
    simp only [Option.some.injEq, Prod.mk.injEq] at hmp; exact ⟨hmp.1.symm, hmp.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hmpEq
  have hfn : prog.fns "RTMP_Socket" = some rtmpTU_fn_RTMP_Socket := hfns ▸ fn_RTMP_Socket
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_Socket.params.map (·.ty)) false [(.ptr br or_, .void)] = some [.ptr br or_] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpTy) (.ptr br or_) = some (.ptr br or_) := rfl
    simp [rtmpTU_fn_RTMP_Socket, hc]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_Socket)
    (allowed := RTMP_Socket_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_])
    (retTy := RTMP_Socket_contract.retTy)
    (Post := fun rv m' _ => RTMP_Socket_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_Socket
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨br, or_, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨br, or_, rfl⟩) hp
  cases hp1
  have hbr_ne : br ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
  have hadd0 : Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 0) = Int64.ofInt (or_.toInt + 272) := by
    rw [Int.add_zero]; exact Int64.ofInt_toInt _
  have hrd' : Sem.readVal prog.tags m1 br (Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 0)) (.int .i32) = some (.int .i32 v) := by
    rw [hadd0, readVal_of_block_eq'' (hne1 br hbr_ne)]; exact hrd
  have hfl1 : fieldLayout? prog.tags rtmpTy "m_sb" = some (272, rtmpSockBufTy) := by rw [htags]; exact field_RTMP_m_sb
  have hfl2 : fieldLayout? prog.tags rtmpSockBufTy "sb_socket" = some (0, .int .i32) := by rw [htags]; exact field_RTMPSockBuf_sb_socket
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  refine wpt_arrow_lval rfl hfl1 ?_
  refine wpt_member_rval hfl2 trivial rfl hrd' ?_
  refine wpt_return_block_stop (rt := .int .i32) (cv := .int .i32 v) rfl (castVal_i32_self _ _) (castVal_i32_self _ _) ?_
  simp only [freeStack_nil']
  have hfsEq : ∀ x, (m1.freeStack [b1]).blocks x = m.blocks x :=
    freeStack_eq_of_fresh (bids := [b1]) hstk1 (fun x hx => by simp at hx; exact hne1 x hx)
  refine ⟨framePreserved_of_blocks_eq hfsEq, ⟨v, rfl⟩, ?_⟩
  refine ⟨br, or_, 272, .int .i32, rfl, htags ▸ path_RTMP_sb_socket, ?_⟩
  rw [readVal_of_block_eq'' (hfsEq br)]
  exact hrd

theorem isTimedout_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_IsTimedout_contract.paramTys.length)
    (hpre : RTMP_IsTimedout_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_IsTimedout" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_IsTimedout_contract.retTy rv ∧
        RTMP_IsTimedout_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_IsTimedout" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_IsTimedout" b ∨
          RTMP_IsTimedout_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨br, or_, blkr, rfl, hbr, hinr, _⟩, v, br', or', foff, fty, heqr, hmp, hrd⟩ := hpre
  cases heqr
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hmpEq : foff = 16672 ∧ fty = .int .i32 := by
    rw [htags, path_RTMP_sb_timedout] at hmp
    simp only [Option.some.injEq, Prod.mk.injEq] at hmp; exact ⟨hmp.1.symm, hmp.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hmpEq
  have hszR : sizeofTy prog.tags (.structTy "RTMP") = 16984 := htags ▸ sizeof_RTMP
  rw [hszR, inBounds_iff] at hinr
  have h272Lt : or_.toInt.toNat + 272 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkr.sizeLt
  have hOffAdd : Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 16400) = Int64.ofInt (or_.toInt + 16672) := by
    have hEq1 : or_.toInt + 272 = ((or_.toInt.toNat + 272 : Nat) : Int) := by omega
    rw [hEq1, int64_ofNat_toInt h272Lt]; congr 1; omega
  have hfn : prog.fns "RTMP_IsTimedout" = some rtmpTU_fn_RTMP_IsTimedout := hfns ▸ fn_RTMP_IsTimedout
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_IsTimedout.params.map (·.ty)) false [(.ptr br or_, .void)] = some [.ptr br or_] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpTy) (.ptr br or_) = some (.ptr br or_) := rfl
    simp [rtmpTU_fn_RTMP_IsTimedout, hc]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_IsTimedout)
    (allowed := RTMP_IsTimedout_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_])
    (retTy := RTMP_IsTimedout_contract.retTy)
    (Post := fun rv m' _ => RTMP_IsTimedout_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_IsTimedout
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨br, or_, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨br, or_, rfl⟩) hp
  cases hp1
  have hbr_ne : br ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
  have hrd' : Sem.readVal prog.tags m1 br (Int64.ofInt ((Int64.ofInt (or_.toInt + 272)).toInt + 16400)) (.int .i32) = some (.int .i32 v) := by
    rw [hOffAdd, readVal_of_block_eq'' (hne1 br hbr_ne)]; exact hrd
  have hfl1 : fieldLayout? prog.tags rtmpTy "m_sb" = some (272, rtmpSockBufTy) := by rw [htags]; exact field_RTMP_m_sb
  have hfl2 : fieldLayout? prog.tags rtmpSockBufTy "sb_timedout" = some (16400, .int .i32) := by rw [htags]; exact field_RTMPSockBuf_sb_timedout
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  refine wpt_arrow_lval rfl hfl1 ?_
  refine wpt_member_rval hfl2 trivial rfl hrd' ?_
  refine wpt_return_block_stop (rt := .int .i32) (cv := .int .i32 v) rfl (castVal_i32_self _ _) (castVal_i32_self _ _) ?_
  simp only [freeStack_nil']
  have hfsEq : ∀ x, (m1.freeStack [b1]).blocks x = m.blocks x :=
    freeStack_eq_of_fresh (bids := [b1]) hstk1 (fun x hx => by simp at hx; exact hne1 x hx)
  refine ⟨framePreserved_of_blocks_eq hfsEq, ⟨v, rfl⟩, ?_⟩
  refine ⟨br, or_, 16672, .int .i32, rfl, htags ▸ path_RTMP_sb_timedout, ?_⟩
  rw [readVal_of_block_eq'' (hfsEq br)]
  exact hrd

theorem getDuration_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_GetDuration_contract.paramTys.length)
    (hpre : RTMP_GetDuration_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_GetDuration" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_GetDuration_contract.retTy rv ∧
        RTMP_GetDuration_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_GetDuration" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_GetDuration" b ∨
          RTMP_GetDuration_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨br, or_, blkr, rfl, hbr, _, _⟩, bits, hrd⟩ := hpre
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hrdRaw : Sem.readVal prog.tags m br (Int64.ofInt (or_.toInt + 128)) (.flt .f64) = some (.int .u64 bits) := by
    simpa [readField?, htags, field_RTMP_m_fDuration] using hrd
  have hfn : prog.fns "RTMP_GetDuration" = some rtmpTU_fn_RTMP_GetDuration := hfns ▸ fn_RTMP_GetDuration
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_GetDuration.params.map (·.ty)) false [(.ptr br or_, .void)] = some [.ptr br or_] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpTy) (.ptr br or_) = some (.ptr br or_) := rfl
    simp [rtmpTU_fn_RTMP_GetDuration, hc]
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMP_GetDuration)
    (allowed := RTMP_GetDuration_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_])
    (retTy := RTMP_GetDuration_contract.retTy)
    (Post := fun rv m' _ => RTMP_GetDuration_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr br or_] rv m' ())
    hInit hdbg hlg (fun _ h => False.elim h) (fun _ h => by cases h) proto_RTMP_GetDuration
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨br, or_, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨br, or_, rfl⟩) hp
  cases hp1
  have hbr_ne : br ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
  have hrd' : Sem.readVal prog.tags m1 br (Int64.ofInt (or_.toInt + 128)) (.flt .f64) = some (.int .u64 bits) := by
    rw [readVal_of_block_eq'' (hne1 br hbr_ne)]; exact hrdRaw
  have hfl : fieldLayout? prog.tags rtmpTy "m_fDuration" = some (128, .flt .f64) := by rw [htags]; exact field_RTMP_m_fDuration
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  refine wpt_arrow_rval rfl hfl trivial rfl hrd' ?_
  have hcastR : ∀ mm, castVal mm (.flt .f64) (.int .u64 bits) = some (.int .u64 bits) := fun mm => by
    unfold castVal; simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 bits.toNat).toNat = bits.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bits.isLt]
  refine wpt_return_block_stop (rt := .flt .f64) (cv := .int .u64 bits) rfl (hcastR _) (hcastR _) ?_
  simp only [freeStack_nil']
  have hfsEq : ∀ x, (m1.freeStack [b1]).blocks x = m.blocks x :=
    freeStack_eq_of_fresh (bids := [b1]) hstk1 (fun x hx => by simp at hx; exact hne1 x hx)
  refine ⟨framePreserved_of_blocks_eq hfsEq, trivial, bits, ?_, rfl⟩
  simpa [readField?, htags, field_RTMP_m_fDuration, readVal_of_block_eq'' (hfsEq br)] using hrdRaw

/-! ## 6. Group 4 — Struct Field Writers (3 Public APIs) -/

/-- Step one `p->fld = 0;` statement in `RTMPPacket_Reset`. -/
private theorem wpt_pkt_zero_stmt {prog : Prog} {ext : ExtHandler}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {bp bpSlot : BlockId} {op : Int64} {blkp : Block} {fld : String} {foff : Nat}
    {fty : CTy} {ik : IntKind}
    (hlu : env.lookup "p" = some (bpSlot, .ptr rtmpPacketTy))
    (hrdSlot : Sem.readVal prog.tags m bpSlot 0 (.ptr rtmpPacketTy) = some (.ptr bp op))
    (hfl : fieldLayout? prog.tags rtmpPacketTy fld = some (foff, fty))
    (hb : m.blocks bp = some blkp) (hp : blkp.perm = .rw)
    (hal : Mem.isAligned blkp op 8 = true)
    (hoLo : 0 ≤ op.toInt) (hhi : op.toInt.toNat + foff + ik.bytes ≤ blkp.size)
    (hdvd8 : ik.align ∣ 8) (hdvdOff : foff % ik.align = 0)
    (hnc : fty.isConst = false) (hu : fty.unqual = .int ik)
    (hk : ∀ m' blkp',
      Sem.readVal prog.tags m' bp (Int64.ofInt (op.toInt + foff)) fty = some (.int ik 0) →
      m'.blocks bp = some blkp' → blkp'.perm = .rw → blkp'.size = blkp.size →
      blkp'.align = blkp.align → blkp'.baseAddr = blkp.baseAddr →
      Mem.isAligned blkp' op 8 = true →
      (∀ x, x ≠ bp → m'.blocks x = m.blocks x) →
      (∀ i, (i < op.toInt.toNat + foff ∨ op.toInt.toNat + foff + ik.bytes ≤ i) → blkp'.bytes i = blkp.bytes i) →
      WPTermSep prog strict ext (.running (.stmt .nop) env blks m' os k) Φ) :
    WPTermSep prog strict ext
      (.running (.stmt (.expr (.assign .eq (.arrow (.var "p") fld) (.lit 0 .i32 .none .dec none))))
        env blks m os k) Φ := by
  obtain ⟨m', blkp', hwr, hrd, hb', hp', hsz', hal', hba', halOp', _, hne', hby'⟩ :=
    write_field_int (tags := prog.tags) (k := ik) (ty := fty) (foff := foff)
      (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) hb hp hal hoLo hhi hdvd8 hdvdOff hnc hu rfl
  have hcast : castVal m fty (ofIntCast .i32 0) = some (ofIntCast ik 0) := by
    unfold castVal ofIntCast
    have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
    simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, h0]
  have hwr' : Sem.writeVal m bp (Int64.ofInt (op.toInt + foff)) fty (ofIntCast ik 0) = some m' := by
    have hvv : valAsInt? (ofIntCast ik 0) = some (ik, 0) := by
      unfold valAsInt? ofIntCast; cases ik <;> decide
    unfold Sem.writeVal at hwr ⊢
    simp only [hnc, Bool.not_false, guard_true, bind, Option.bind, hb, hu, CTy.intKind?, hvv] at hwr ⊢
    simpa [show valAsInt? (ofIntCast .i32 0) = some (.i32, 0) from rfl] using hwr
  refine WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_rval hlu trivial rfl hrdSlot ?_
  refine wpt_arrow_lval rfl hfl ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_assign_scalar rfl hcast hwr' ?_ (by rw [hu]; trivial)
  refine wpt_discard (hk m' blkp' hrd hb' hp' hsz' hal' hba' halOp' hne' hby')

theorem pktReset_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMPPacket_Reset_contract.paramTys.length)
    (hpre : RTMPPacket_Reset_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMPPacket_Reset" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMPPacket_Reset_contract.retTy rv ∧
        RTMPPacket_Reset_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMPPacket_Reset" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMPPacket_Reset" b ∨
          RTMPPacket_Reset_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, hpp, hinp, halp⟩, hdisjP⟩ := hpre
  have ⟨htags, _, hfns, _, _, _, _, _, _, _⟩ := hInit
  have hszP : sizeofTy prog.tags (.structTy "RTMPPacket") = 40 := htags ▸ sizeof_RTMPPacket
  have halP8 : alignofTy prog.tags (.structTy "RTMPPacket") = 8 := htags ▸ alignof_RTMPPacket
  rw [hszP, inBounds_iff] at hinp; rw [halP8] at halp
  have hfn : prog.fns "RTMPPacket_Reset" = some rtmpTU_fn_RTMPPacket_Reset := hfns ▸ fn_RTMPPacket_Reset
  have hco : coerceCallArgs m (rtmpTU_fn_RTMPPacket_Reset.params.map (·.ty)) false [(.ptr bp op, .void)] = some [.ptr bp op] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpPacketTy) (.ptr bp op) = some (.ptr bp op) := rfl
    simp [rtmpTU_fn_RTMPPacket_Reset, hc]
  have hdisj : ∀ b, RTMPPacket_Reset_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] b →
      ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hb; simp [RTMPPacket_Reset_contract, writes, PtrBlock] at hb
    subst hb; exact hdisjP bp rfl
  refine rtmp_bridge (extSyms := []) (fn := rtmpTU_fn_RTMPPacket_Reset)
    (allowed := RTMPPacket_Reset_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op])
    (retTy := RTMPPacket_Reset_contract.retTy)
    (Post := fun rv m' _ => RTMPPacket_Reset_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] rv m' ())
    hInit hdbg hlg hdisj (fun _ h => by cases h) proto_RTMPPacket_Reset
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨bp, op, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨bp, op, rfl⟩) hp
  cases hp1
  have hbp_ne : bp ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbp)
  have hbp1 : m1.blocks bp = some blkp := (hne1 bp hbp_ne).trans hbp
  have hluP : (("p", b1, .ptr rtmpPacketTy) :: (prog.fnStatics "RTMPPacket_Reset" ++ prog.globalEnv)).lookup "p" =
      some (b1, .ptr rtmpPacketTy) := by simp [List.lookup]
  have hsz_u8 : sizeofTy prog.tags u8Ty = 1 := by rw [htags]; cbv
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [htags]; cbv
  have hsz_u32 : sizeofTy prog.tags u32Ty = 4 := by rw [htags]; cbv
  have hsz_i32t : sizeofTy prog.tags i32TdTy = 4 := by rw [htags]; cbv
  -- 8 sequential field writes at offsets 0, 1, 4, 8, 12, 2, 16, 20
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u8) hluP hrd1 (htags ▸ field_RTMPPacket_headerType) hbp1 hpp halp hinp.1 (by have : IntKind.u8.bytes = 1 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m2 blk2 hrd_0 hb2 hp2 hsz2 hal2 hba2 halOp2 hne2 hby2
  have hrdS2 : Sem.readVal prog.tags m2 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne2 b1 hbp_ne.symm)]; exact hrd1
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u8) hluP hrdS2 (htags ▸ field_RTMPPacket_packetType) hb2 hp2 halOp2 hinp.1 (by have : IntKind.u8.bytes = 1 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m3 blk3 hrd_1 hb3 hp3 hsz3 hal3 hba3 halOp3 hne3 hby3
  have hrdS3 : Sem.readVal prog.tags m3 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne3 b1 hbp_ne.symm)]; exact hrdS2
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .i32) hluP hrdS3 (htags ▸ field_RTMPPacket_nChannel) hb3 hp3 halOp3 hinp.1 (by have : IntKind.i32.bytes = 4 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m4 blk4 hrd_4 hb4 hp4 hsz4 hal4 hba4 halOp4 hne4 hby4
  have hrdS4 : Sem.readVal prog.tags m4 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne4 b1 hbp_ne.symm)]; exact hrdS3
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u32) hluP hrdS4 (htags ▸ field_RTMPPacket_nTimeStamp) hb4 hp4 halOp4 hinp.1 (by have : IntKind.u32.bytes = 4 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m5 blk5 hrd_8 hb5 hp5 hsz5 hal5 hba5 halOp5 hne5 hby5
  have hrdS5 : Sem.readVal prog.tags m5 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne5 b1 hbp_ne.symm)]; exact hrdS4
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .i32) hluP hrdS5 (htags ▸ field_RTMPPacket_nInfoField2) hb5 hp5 halOp5 hinp.1 (by have : IntKind.i32.bytes = 4 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m6 blk6 hrd_12 hb6 hp6 hsz6 hal6 hba6 halOp6 hne6 hby6
  have hrdS6 : Sem.readVal prog.tags m6 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne6 b1 hbp_ne.symm)]; exact hrdS5
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u8) hluP hrdS6 (htags ▸ field_RTMPPacket_hasAbsTimestamp) hb6 hp6 halOp6 hinp.1 (by have : IntKind.u8.bytes = 1 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m7 blk7 hrd_2 hb7 hp7 hsz7 hal7 hba7 halOp7 hne7 hby7
  have hrdS7 : Sem.readVal prog.tags m7 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne7 b1 hbp_ne.symm)]; exact hrdS6
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u32) hluP hrdS7 (htags ▸ field_RTMPPacket_nBodySize) hb7 hp7 halOp7 hinp.1 (by have : IntKind.u32.bytes = 4 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m8 blk8 hrd_16 hb8 hp8 hsz8 hal8 hba8 halOp8 hne8 hby8
  have hrdS8 : Sem.readVal prog.tags m8 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by rw [readVal_of_block_eq'' (hne8 b1 hbp_ne.symm)]; exact hrdS7
  refine WPTermSep.of_det rfl ?_
  refine wpt_pkt_zero_stmt (ik := .u32) hluP hrdS8 (htags ▸ field_RTMPPacket_nBytesRead) hb8 hp8 halOp8 hinp.1 (by have : IntKind.u32.bytes = 4 := rfl; omega) (by decide) (by decide) rfl rfl ?_
  intro m9 blk9 hrd_20 hb9 _ hsz9 hal9 hba9 _ hne9 hby9
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_return_void_stop ?_
  simp only [freeStack_nil']
  have hstk9 := stack_of_pushCallParams_eq hp (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst x
    exact (hne9 b1 hbp_ne.symm).trans ((hne8 b1 hbp_ne.symm).trans ((hne7 b1 hbp_ne.symm).trans
      ((hne6 b1 hbp_ne.symm).trans ((hne5 b1 hbp_ne.symm).trans ((hne4 b1 hbp_ne.symm).trans
        ((hne3 b1 hbp_ne.symm).trans (hne2 b1 hbp_ne.symm))))))))
  have hfsEq : ∀ x, ¬ RTMPPacket_Reset_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] x →
      (m9.freeStack [b1]).blocks x = m.blocks x :=
    freeStack_eq_outside (bids := [b1]) hstk9
      (fun x hx hnot => by
        simp at hx
        have hxbp : x ≠ bp := fun heq => hnot (by subst heq; simp [RTMPPacket_Reset_contract, writes, PtrBlock])
        exact (hne9 x hxbp).trans ((hne8 x hxbp).trans ((hne7 x hxbp).trans ((hne6 x hxbp).trans
          ((hne5 x hxbp).trans ((hne4 x hxbp).trans ((hne3 x hxbp).trans ((hne2 x hxbp).trans (hne1 x hx)))))))))
  have hfsBp : (m9.freeStack [b1]).blocks bp = m9.blocks bp := freeStack_blocks_of_not_mem (by simp [hbp_ne])
  have hto : ∀ k : Int, 0 ≤ k → k < 24 → (Int64.ofInt (op.toInt + k)).toInt.toNat = op.toInt.toNat + k.toNat := by
    intro k hk1 hk2
    have hlt : op.toInt.toNat + k.toNat < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkp.sizeLt
    have hEq : op.toInt + k = ((op.toInt.toNat + k.toNat : Nat) : Int) := by omega
    rw [hEq, int64_ofNat_toInt hlt]; omega
  -- Lift all 8 non-overlapping field reads to `m9`
  have h0_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 0)) u8Ty = some (.int .u8 0) := by
    rw [readVal_of_same_slice hb2 hb9 (by omega) (by rw [hba9, hba8, hba7, hba6, hba5, hba4, hba3])
      (fun i hi1 hi2 => by
        rw [hto 0 (by decide) (by decide)] at hi1 hi2; rw [hsz_u8] at hi2
        have hb1s : IntKind.u8.bytes = 1 := rfl; have hb4s : IntKind.i32.bytes = 4 := rfl; have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega), hby7 i (by omega), hby6 i (by omega),
            hby5 i (by omega), hby4 i (by omega), hby3 i (by omega)])
      (Or.inl ⟨.u8, rfl⟩)
      (fun k hk => by cases hk; exact hsz_u8) (fun _ hk => by cases hk)]
    exact hrd_0
  have h1_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 1)) u8Ty = some (.int .u8 0) := by
    rw [readVal_of_same_slice hb3 hb9 (by omega) (by rw [hba9, hba8, hba7, hba6, hba5, hba4])
      (fun i hi1 hi2 => by
        rw [hto 1 (by decide) (by decide)] at hi1 hi2; rw [hsz_u8] at hi2
        have hb1s : IntKind.u8.bytes = 1 := rfl; have hb4s : IntKind.i32.bytes = 4 := rfl; have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega), hby7 i (by omega), hby6 i (by omega),
            hby5 i (by omega), hby4 i (by omega)])
      (Or.inl ⟨.u8, rfl⟩)
      (fun k hk => by cases hk; exact hsz_u8) (fun _ hk => by cases hk)]
    exact hrd_1
  have h2_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 2)) u8Ty = some (.int .u8 0) := by
    rw [readVal_of_same_slice hb7 hb9 (by omega) (by rw [hba9, hba8])
      (fun i hi1 hi2 => by
        rw [hto 2 (by decide) (by decide)] at hi1 hi2; rw [hsz_u8] at hi2
        have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega)])
      (Or.inl ⟨.u8, rfl⟩)
      (fun k hk => by cases hk; exact hsz_u8) (fun _ hk => by cases hk)]
    exact hrd_2
  have h4_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 4)) (.int .i32) = some (.int .i32 0) := by
    rw [readVal_of_same_slice hb4 hb9 (by omega) (by rw [hba9, hba8, hba7, hba6, hba5])
      (fun i hi1 hi2 => by
        rw [hto 4 (by decide) (by decide)] at hi1 hi2; rw [hsz_i32] at hi2
        have hb1s : IntKind.u8.bytes = 1 := rfl; have hb4s : IntKind.i32.bytes = 4 := rfl; have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega), hby7 i (by omega), hby6 i (by omega), hby5 i (by omega)])
      (Or.inl ⟨.i32, rfl⟩)
      (fun k hk => by cases hk; exact hsz_i32) (fun _ hk => by cases hk)]
    exact hrd_4
  have h8_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 8)) u32Ty = some (.int .u32 0) := by
    rw [readVal_of_same_slice hb5 hb9 (by omega) (by rw [hba9, hba8, hba7, hba6])
      (fun i hi1 hi2 => by
        rw [hto 8 (by decide) (by decide)] at hi1 hi2; rw [hsz_u32] at hi2
        have hb1s : IntKind.u8.bytes = 1 := rfl; have hb4s : IntKind.i32.bytes = 4 := rfl; have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega), hby7 i (by omega), hby6 i (by omega)])
      (Or.inl ⟨.u32, rfl⟩)
      (fun k hk => by cases hk; exact hsz_u32) (fun _ hk => by cases hk)]
    exact hrd_8
  have h12_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 12)) i32TdTy = some (.int .i32 0) := by
    rw [readVal_of_same_slice hb6 hb9 (by omega) (by rw [hba9, hba8, hba7])
      (fun i hi1 hi2 => by
        rw [hto 12 (by decide) (by decide)] at hi1 hi2; rw [hsz_i32t] at hi2
        have hb1s : IntKind.u8.bytes = 1 := rfl; have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega), hby8 i (by omega), hby7 i (by omega)])
      (Or.inl ⟨.i32, rfl⟩)
      (fun k hk => by cases hk; exact hsz_i32t) (fun _ hk => by cases hk)]
    exact hrd_12
  have h16_9 : Sem.readVal prog.tags m9 bp (Int64.ofInt (op.toInt + 16)) u32Ty = some (.int .u32 0) := by
    rw [readVal_of_same_slice hb8 hb9 (by omega) (by rw [hba9])
      (fun i hi1 hi2 => by
        rw [hto 16 (by decide) (by decide)] at hi1 hi2; rw [hsz_u32] at hi2
        have hbu4 : IntKind.u32.bytes = 4 := rfl
        rw [hby9 i (by omega)])
      (Or.inl ⟨.u32, rfl⟩)
      (fun k hk => by cases hk; exact hsz_u32) (fun _ hk => by cases hk)]
    exact hrd_16
  refine ⟨framePreserved_of_blocks_all hfsEq, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readField?, htags, field_RTMPPacket_headerType, readVal_of_block_eq'' hfsBp] using h0_9
  · simpa [readField?, htags, field_RTMPPacket_packetType, readVal_of_block_eq'' hfsBp] using h1_9
  · simpa [readField?, htags, field_RTMPPacket_hasAbsTimestamp, readVal_of_block_eq'' hfsBp] using h2_9
  · simpa [readField?, htags, field_RTMPPacket_nChannel, readVal_of_block_eq'' hfsBp] using h4_9
  · simpa [readField?, htags, field_RTMPPacket_nTimeStamp, readVal_of_block_eq'' hfsBp] using h8_9
  · simpa [readField?, htags, field_RTMPPacket_nInfoField2, readVal_of_block_eq'' hfsBp] using h12_9
  · simpa [readField?, htags, field_RTMPPacket_nBodySize, readVal_of_block_eq'' hfsBp] using h16_9
  · simpa [readField?, htags, field_RTMPPacket_nBytesRead, readVal_of_block_eq'' hfsBp] using hrd_20

/-! ## 7. Group 5 — Heap Lifecycle (`RTMP_Alloc`, `RTMP_Free`, `RTMPPacket_Alloc`, `RTMPPacket_Free`) -/

theorem rtmpFree_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_Free_contract.paramTys.length)
    (hpre : RTMP_Free_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_Free" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_Free_contract.retTy rv ∧
        RTMP_Free_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_Free" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_Free" b ∨
          RTMP_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨r, _ | _⟩ <;> try cases hlen
  have ⟨htags, hgenv, hfns, hprotos, hstat, _, hno, _, _, _⟩ := hInit
  have hrVal : r = .null ∨ ∃ b o, r = .ptr b o := by
    rcases hpre with rfl | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hdisj : ∀ b, RTMP_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [r] b →
      ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hb
    simp [RTMP_Free_contract, writes] at hb
    rcases hpre with rfl | ⟨br, _, rfl, _, _, hnoL⟩
    · simp [PtrBlock] at hb
    · simp [PtrBlock] at hb; subst hb; exact hnoL
  have hfn : prog.fns "RTMP_Free" = some rtmpTU_fn_RTMP_Free := hfns ▸ fn_RTMP_Free
  have hco : coerceCallArgs m (rtmpTU_fn_RTMP_Free.params.map (·.ty)) false [(r, .void)] = some [r] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpTy) r = some r := by rcases hrVal with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp [rtmpTU_fn_RTMP_Free, hc]
  refine rtmp_bridge (extSyms := rtmpExtSyms) (fn := rtmpTU_fn_RTMP_Free)
    (allowed := RTMP_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [r])
    (retTy := RTMP_Free_contract.retTy)
    (Post := fun rv m' _ => RTMP_Free_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [r] rv m' ())
    hInit hdbg hlg hdisj rtmpExtSyms_disj proto_RTMP_Free
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) hrVal) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step hrVal hp
  cases hp1
  have hluFree : (("r", b1, .ptr rtmpTy) :: (prog.fnStatics "RTMP_Free" ++ prog.globalEnv)).lookup "free" = none := by
    rw [hstat, List.nil_append, hgenv]; exact hno "free" (by decide)
  have henumFree : enumConst? prog.tags "free" = none := by rw [htags]; cbv
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_fn hluFree henumFree (hprotos ▸ proto_free) ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  have hvFree : r = .null ∨ ∃ bf m2, r = .ptr bf 0 ∧ m1.free bf = some m2 := by
    rcases hpre with rfl | ⟨br, blkr, rfl, hbr, hkr, _⟩
    · exact Or.inl rfl
    · have hne : br ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
      obtain ⟨m2, hfr, _, _, _⟩ := mem_free_of_heap ((hne1 br hne).trans hbr) hkr
      exact Or.inr ⟨br, m2, rfl, hfr⟩
  refine wpt_call_free (hfns ▸ fn_free_none) hvFree ?_ ?_
  · intro hr0; subst hr0
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)))
    refine WPTermSep.ret ?_
    simp only [freeStack_nil']
    refine ⟨framePreserved_of_blocks_eq (freeStack_eq_of_fresh (bids := [b1]) hstk1
      (fun x hx => by simp at hx; exact hne1 x hx)), rfl, Or.inl rfl⟩
  · intro bf m2 hrp hfr
    subst hrp
    rcases hpre with hc | ⟨_, blkr, heq, hbr, hkr, _⟩
    · cases hc
    · injection heq with hbf _; subst hbf
      have hne : bf ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbr)
      obtain ⟨m2', hfr', hnone2, hne2, _⟩ := mem_free_of_heap ((hne1 bf hne).trans hbr) hkr
      rw [hfr'] at hfr; injection hfr with hm2; subst hm2
      refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)))
      refine WPTermSep.ret ?_
      simp only [freeStack_nil']
      have hstk2 := stack_of_pushCallParams_eq hp (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst x; exact hne2 b1 hne.symm)
      have hfsEq : ∀ x, ¬ RTMP_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bf 0] x →
          (m2'.freeStack [b1]).blocks x = m.blocks x :=
        freeStack_eq_outside (bids := [b1]) hstk2
          (fun x hx hnot => by
            simp at hx
            have hxbf : x ≠ bf := fun heq => hnot (by subst heq; simp [RTMP_Free_contract, writes, PtrBlock])
            exact (hne2 x hxbf).trans (hne1 x hx))
      refine ⟨framePreserved_of_blocks_all hfsEq, rfl, Or.inr ⟨bf, rfl, ?_⟩⟩
      rw [freeStack_blocks_of_not_mem (by simp [hne])]; exact hnone2

theorem pktFree_linked {prog env m0 os0 m os args}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMPPacket_Free_contract.paramTys.length)
    (hpre : RTMPPacket_Free_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMPPacket_Free" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMPPacket_Free_contract.retTy rv ∧
        RTMPPacket_Free_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMPPacket_Free" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMPPacket_Free" b ∨
          RTMPPacket_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
  obtain ⟨⟨⟨bp, op, blkp, rfl, hbp, hpp, hinp, halp⟩, hdisjP⟩, vBody, hrdBody, hvBody⟩ := hpre
  have ⟨htags, hgenv, hfns, hprotos, hstat, _, hno, _, _, _⟩ := hInit
  have hszP : sizeofTy prog.tags (.structTy "RTMPPacket") = 40 := htags ▸ sizeof_RTMPPacket
  have halP8 : alignofTy prog.tags (.structTy "RTMPPacket") = 8 := htags ▸ alignof_RTMPPacket
  rw [hszP, inBounds_iff] at hinp; rw [halP8] at halp
  have hrdRaw : Sem.readVal prog.tags m bp (Int64.ofInt (op.toInt + 32)) (.ptr (.int .i8)) = some vBody := by
    simpa [readField?, htags, field_RTMPPacket_body] using hrdBody
  have hfn : prog.fns "RTMPPacket_Free" = some rtmpTU_fn_RTMPPacket_Free := hfns ▸ fn_RTMPPacket_Free
  have hco : coerceCallArgs m (rtmpTU_fn_RTMPPacket_Free.params.map (·.ty)) false [(.ptr bp op, .void)] = some [.ptr bp op] := by
    unfold coerceCallArgs
    have hc : castVal m (.ptr rtmpPacketTy) (.ptr bp op) = some (.ptr bp op) := rfl
    simp [rtmpTU_fn_RTMPPacket_Free, hc]
  have hdisj : ∀ b, RTMPPacket_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] b →
      ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hb
    rcases hb with hpb | ⟨bm, hrb, rfl⟩
    · simp [PtrBlock] at hpb; subst hpb; exact hdisjP bp rfl
    · rw [hrdBody] at hrb; injection hrb with heqv
      rcases hvBody with rfl | ⟨bm', _, heqv', _, _, _, hnoL, _⟩
      · cases heqv
      · rw [heqv'] at heqv; injection heqv with hbm _; subst hbm; exact hnoL
  refine rtmp_bridge (extSyms := rtmpExtSyms) (fn := rtmpTU_fn_RTMPPacket_Free)
    (allowed := RTMPPacket_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op])
    (retTy := RTMPPacket_Free_contract.retTy)
    (Post := fun rv m' _ => RTMPPacket_Free_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] rv m' ())
    hInit hdbg hlg hdisj rtmpExtSyms_disj proto_RTMPPacket_Free
    (fun s _ hd => ?_) (by decide) (by decide) (by decide) (by decide)
  refine wpt_call_internal hd hfn hco
    (pushCallParams_ptr_exists (tags := prog.tags) (m := m) (idx := 0) (Or.inr ⟨bp, op, rfl⟩)) ?_
  intro _ callEnv callBlks m1 hp
  have hstk1 := stack_of_pushCallParams hp
  obtain ⟨b1, m1_, hb1, _, hrd1, hne1, hp1⟩ := pushCallParams_ptr_step (Or.inr ⟨bp, op, rfl⟩) hp
  cases hp1
  have hbp_ne : bp ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbp)
  have hrdRaw1 : Sem.readVal prog.tags m1 bp (Int64.ofInt (op.toInt + 32)) (.ptr (.int .i8)) = some vBody := by
    rw [readVal_of_block_eq'' (hne1 bp hbp_ne)]; exact hrdRaw
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
  refine wpt_arrow_rval rfl (htags ▸ field_RTMPPacket_body) trivial rfl hrdRaw1 ?_
  rcases hvBody with rfl | ⟨bm, blkm, rfl, hbm, hkm, h18m, _, hneBpBm⟩
  · -- Case 1: p->m_body == NULL -> no-op
    refine wpt_branch (b := false) rfl ?_
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
    refine WPTermSep.ret ?_
    simp only [freeStack_nil']
    have hfsEq : ∀ x, (m1.freeStack [b1]).blocks x = m.blocks x :=
      freeStack_eq_of_fresh (bids := [b1]) hstk1 (fun x hx => by simp at hx; exact hne1 x hx)
    refine ⟨framePreserved_of_blocks_eq hfsEq, rfl, ?_, fun _ h => by rw [hrdBody] at h; cases h⟩
    simpa [readField?, htags, field_RTMPPacket_body, readVal_of_block_eq'' (hfsEq bp)] using hrdRaw
  · -- Case 2: p->m_body == .ptr bm 18 -> free(p->m_body - 18); p->m_body = NULL;
    have hbm_neBp : bm ≠ bp := fun heq => hneBpBm (by subst heq; rfl)
    have hbm_ne1 : bm ≠ b1 := hb1 ▸ Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hbm)
    have hbm1 : m1.blocks bm = some blkm := (hne1 bm hbm_ne1).trans hbm
    have hluFree : (("p", b1, .ptr rtmpPacketTy) :: (prog.fnStatics "RTMPPacket_Free" ++ prog.globalEnv)).lookup "free" = none := by
      rw [hstat, List.nil_append, hgenv]; exact hno "free" (by decide)
    have henumFree : enumConst? prog.tags "free" = none := by rw [htags]; cbv
    refine wpt_branch (b := true) rfl ?_
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_fn hluFree henumFree (hprotos ▸ proto_free) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1 ?_
    refine wpt_arrow_rval rfl (htags ▸ field_RTMPPacket_body) trivial rfl hrdRaw1 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have hptrSub : applyBinary strict prog.tags m1 .sub (.ptr bm 18) (.ptr (.int .i8)) (ofIntCast .i32 18) (.int .i32) =
        some (.ptr bm 0, .ptr (.int .i8)) := by
      unfold applyBinary evalPtrAdd ofIntCast
      have h18i : (BitVec.ofInt IntKind.i32.bits 18).toInt = 18 := by decide
      have h18o : (18 : Int64).toInt = 18 := by decide
      have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := by rw [htags]; cbv
      have h0 : (-(18 : Int) == 0 && strict.allowAddZeroAny) = false := by decide
      have hm1 : max (1 : Int) ((1 : Nat) : Int) = 1 := by decide
      simp only [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, h18i, hbm1, hsz1, h18o,
        Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0, hm1]
      have hcond : (decide ((0 : Int) ≤ 18 + -18 * 1) && decide (18 + -18 * 1 ≤ (blkm.size : Int))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcond, guard_true, bind, Option.bind, pure, Pure.pure]
      rfl
    refine wpt_bin hptrSub ?_
    obtain ⟨m2, hfr2, hnone2, hne2, _⟩ := mem_free_of_heap hbm1 hkm
    refine wpt_call_free (hfns ▸ fn_free_none) (Or.inr ⟨bm, m2, rfl, hfr2⟩) (fun hc => by cases hc) ?_
    intro bm' m2' heq hfr'
    injection heq with hbmEq _; subst hbmEq
    rw [hfr2] at hfr'; injection hfr' with hm2; subst hm2
    refine wpt_discard ?_
    -- p->m_body = ((void *)0);
    have hrd1_2 : Sem.readVal prog.tags m2 b1 0 (.ptr rtmpPacketTy) = some (.ptr bp op) := by
      rw [readVal_of_block_eq'' (hne2 b1 hbm_ne1.symm)]; exact hrd1
    have hbp2 : m2.blocks bp = some blkp := (hne2 bp hbm_neBp.symm).trans ((hne1 bp hbp_ne).trans hbp)
    obtain ⟨m3, _, hwr3, hrd3, _, _, _, _, _, _, _, hne3, _⟩ :=
      write_field_ptr (tags := prog.tags) (el := .int .i8) (foff := 32) (v := .null)
        hbp2 hpp halp hinp.1 (by omega) (by decide) (Or.inl rfl)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by simp [List.lookup]) trivial rfl hrd1_2 ?_
    refine wpt_arrow_lval rfl (htags ▸ field_RTMPPacket_body) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    have hcast0 : castVal m2 (.ptr .void) (ofIntCast .i32 0) = some .null := by
      unfold castVal ofIntCast; simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
    refine wpt_cast hcast0 ?_
    refine wpt_assign_scalar rfl rfl hwr3 ?_
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)))))
    refine WPTermSep.ret ?_
    simp only [freeStack_nil']
    have hstk3 := stack_of_pushCallParams_eq hp (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst x
      exact (hne3 b1 hbp_ne.symm).trans (hne2 b1 hbm_ne1.symm))
    have hfsEq : ∀ x, ¬ RTMPPacket_Free_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp op] x →
        (m3.freeStack [b1]).blocks x = m.blocks x :=
      freeStack_eq_outside (bids := [b1]) hstk3
        (fun x hx hnot => by
          simp at hx
          have hxbp : x ≠ bp := fun heq => hnot (Or.inl (by subst heq; rfl))
          have hxbm : x ≠ bm := fun heq => hnot (Or.inr ⟨bm, hrdBody, heq⟩)
          exact (hne3 x hxbp).trans ((hne2 x hxbm).trans (hne1 x hx)))
    have hfsBp : (m3.freeStack [b1]).blocks bp = m3.blocks bp := freeStack_blocks_of_not_mem (by simp [hbp_ne])
    have hfsBm : (m3.freeStack [b1]).blocks bm = none := by
      rw [freeStack_blocks_of_not_mem (by simp [hbm_ne1]), hne3 bm hbm_neBp]; exact hnone2
    refine ⟨framePreserved_of_blocks_all hfsEq, rfl, ?_, fun bm' hrb => ?_⟩
    · simpa [readField?, htags, field_RTMPPacket_body, readVal_of_block_eq'' hfsBp] using hrd3
    · rw [hrdBody] at hrb; injection hrb with h; injection h with hbm' _; subst hbm'; exact hfsBm

end Rtmpdump.Proof.Rtmp.Core
