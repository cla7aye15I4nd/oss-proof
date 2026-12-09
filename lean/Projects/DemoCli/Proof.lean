import Logic.Interface
import DemoCli.Code
import DemoCli.Math

/-!
# Opaque-Barrier Proof for `DemoCli` (`DemoCli.Proof`)

Demonstrates all four architectural pillars simultaneously on mechanically translated C:
1. **Opaque Barrier**: parameterized over abstract `L : CProgramLogic`; NEVER imports
   `Semantics` or `Logic.Soundness`.
2. **Algebraic Resource Discipline**: splits and recovers `L.StackFuel 1` across the
   internal call to `clamp_count`, preserving `L.StackFuel 62` as an untouched frame.
3. **Pure-Math Proof-Producing VCGen**: verifies `clamp_count`, loop initialization,
   loop body, and `return acc` via `VCGen.pureVC_sound` (pure `Int` arithmetic goals).
4. **Two-Stage Refinement**: connects `main`'s `while (i < limit)` loop to the pure
   functional `DemoCli.Math.LoopState` model via `Refine.while_refines`.
-/

namespace DemoCli.Proof

open Core Logic.Interface Logic.Interface.VCGen DemoCli.Code DemoCli.Math

/-- Internal (0 TCB) function summary for `static int clamp_count(int n)`. -/
def clampSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .i32]
  retTy := .int .i32
  pre := fun args _ => ∃ n, args = [.int .i32 n] ∧ -2147483648 ≤ n ∧ n ≤ 2147483647
  post := fun args rv _ =>
    match args with
    | [.int .i32 n] => rv = .int .i32 (clampMath n)
    | _ => False

/-- Verify `clamp_count` strictly via `L.fnValid_of_wp` + pure-math `VCGen.pureVC_sound`. -/
theorem clamp_summary_valid (L : CProgramLogic) :
    let prog := linkTUs tus
    let clampFn := demoTU.fns[0]!
    L.FnValid prog clampFn.sym (clampSummary L) := by
  dsimp only
  let prog := linkTUs tus
  let clampFn := demoTU.fns[0]!
  apply L.fnValid_of_wp prog clampFn (clampSummary L)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro args hlen hcast
    dsimp only
    intro h ⟨n, hargs, hlo, hhi⟩
    subst hargs
    let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((clampFn.params.map (·.1)).zip [.int .i32 n]).lookup name)
    have hvc : pureVC clampFn clampFn.body (fun _ => False) (fun rv => rv = .int .i32 (clampMath n)) initEnv := by
      have hn : initEnv "n" = some (.int .i32 n) := rfl
      refine ⟨.int .i32 (if n < 0 then 1 else 0), decide (n < 0), ?_, ?_, ?_⟩
      · simp [PureEval.evalExpr, hn, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
          evalIntBin_i32_lt (b := 0) hlo hhi (by omega) (by omega)]
      · by_cases hlt : n < 0 <;> simp [hlt, PureEval.isTruthy]
      · by_cases hlt : n < 0
        · simp only [hlt, decide_true, ↓reduceIte]
          refine ⟨.int .i32 0, .int .i32 0, ?_, ?_, ?_⟩
          · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
          · exact evalCast_i32_of_bounds (by omega) (by omega)
          · simp [clampMath, hlt]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨.int .i32 (if n > 10 then 1 else 0), decide (n > 10), ?_, ?_, ?_⟩
          · simp [PureEval.evalExpr, hn, ofIntExact_i32_of_bounds (v := 10) (by omega) (by omega),
              evalIntBin_i32_gt (b := 10) hlo hhi (by omega) (by omega)]
          · by_cases hgt : n > 10 <;> simp [hgt, PureEval.isTruthy]
          · by_cases hgt : n > 10
            · simp only [hgt, decide_true, ↓reduceIte]
              refine ⟨.int .i32 10, .int .i32 10, ?_, ?_, ?_⟩
              · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 10) (by omega) (by omega)]
              · exact evalCast_i32_of_bounds (by omega) (by omega)
              · simp [clampMath, hlt, hgt]
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨.int .i32 n, .int .i32 n, ?_, ?_, ?_⟩
              · simp [PureEval.evalExpr, hn]
              · exact evalCast_i32_of_bounds hlo hhi
              · simp [clampMath, hlt, hgt]
    have hwp := pureVC_sound L prog clampFn clampFn.body
      (fun _ => False) (fun rv => rv = .int .i32 (clampMath n)) (fun _ => True) initEnv hvc h trivial
    exact L.wp_conseq prog clampFn clampFn.body _ _ _ _ initEnv
      (fun _ _ hq => hq.1) (fun _ _ hr => hr.1) h hwp

/-- Pure mathematical transition model wrapping `DemoCli.Math.LoopState`. -/
def loopPureModel : PureModel LoopState Unit Unit where
  inv := fun s => s.inv
  step := fun s _ => ((), if s.i < s.limit then s.step else s)
  preserves := fun s _ hinv => by
    dsimp only
    by_cases hlt : s.i < s.limit
    · simp only [hlt, ↓reduceIte]; exact LoopState.inv_step hinv hlt
    · simp only [hlt, ↓reduceIte]; exact hinv

/-- Representation invariant relating abstract C locals `(limit, i, acc)` to `LoopState`. -/
def loopRep (L : CProgramLogic) (s : LoopState) : Assert L.Heap :=
  fun env _ =>
    env "limit" = some (.int .i32 s.limit) ∧
    env "i" = some (.int .i32 s.i) ∧
    env "acc" = some (.int .i32 s.acc)

/-- Stage-1 loop refinement: the mechanically translated C `while (i < limit)` loop in `main`
refines `loopPureModel` and exits with `acc ∈ [0, 100]`, proved strictly via
`Refine.while_refines` + `VCGen.pureVC_sound`. -/
theorem main_loop_refines (L : CProgramLogic)
    (cond : Expr) (body : Stmt)
    (hcond : cond = .binary .lt (.var "i" (.int .i32)) (.var "limit" (.int .i32)) (.int .i32))
    (hbody : body = .seq
      (.seq
        (.setLocal "acc" (.binary .add (.var "acc" (.int .i32)) (.var "i" (.int .i32)) (.int .i32)))
        (.setLocal "__t2" (.var "acc" (.int .i32))))
      (.seq
        (.setLocal "i" (.binary .add (.var "i" (.int .i32)) (.intLit .i32 1) (.int .i32)))
        (.setLocal "__t3" (.var "i" (.int .i32))))) :
    let prog := linkTUs tus
    let mainFn := demoTU.fns[1]!
    ∀ (R : AbsVal → IProp L.Heap) (s : LoopState) (env : AbsEnv),
      s.inv →
      IProp.entails (loopRep L s env)
        (L.wp prog mainFn (.whileLoop cond body)
          (fun e _ => ∃ acc, e "acc" = some (.int .i32 acc) ∧ 0 ≤ acc ∧ acc ≤ 100) R env) := by
  dsimp only
  let prog := linkTUs tus
  let mainFn := demoTU.fns[1]!
  intro R
  apply while_refines L loopPureModel (loopRep L) prog mainFn cond body
    (fun e _ => ∃ acc, e "acc" = some (.int .i32 acc) ∧ 0 ≤ acc ∧ acc ≤ 100) R
  intro s env h hinv ⟨hlim, hi, hacc⟩
  have hbounds := LoopState.inv_exit_bounds hinv
  have hiB : -2147483648 ≤ s.i ∧ s.i ≤ 2147483647 := by rcases hinv with ⟨_, _, _, _, _, _⟩; omega
  have hlB : -2147483648 ≤ s.limit ∧ s.limit ≤ 2147483647 := by rcases hinv with ⟨_, _, _, _, _, _⟩; omega
  have haB : -2147483648 ≤ s.acc ∧ s.acc ≤ 2147483647 := by omega
  refine ⟨.int .i32 (if s.i < s.limit then 1 else 0), decide (s.i < s.limit), ?_, ?_, ?_⟩
  · subst hcond
    simp [PureEval.evalExpr, hi, hlim, evalIntBin_i32_lt hiB.1 hiB.2 hlB.1 hlB.2]
  · by_cases hlt : s.i < s.limit <;> simp [hlt, PureEval.isTruthy]
  · by_cases hlt : s.i < s.limit
    · simp only [hlt, decide_true, ↓reduceIte]
      refine ⟨(), ?_⟩
      have hno := LoopState.inv_step_no_overflow hinv hlt
      have hvc : pureVC mainFn body (fun e => loopRep L (loopPureModel.step s ()).2 e h) (fun _ => False) env := by
        subst hbody
        refine ⟨.int .i32 (s.acc + s.i), .int .i32 (s.acc + s.i), ?_, ?_, ?_⟩
        · simp [PureEval.evalExpr, hacc, hi, evalIntBin_i32_add haB.1 haB.2 hiB.1 hiB.2 (by omega) (by omega)]
        · change PureEval.evalCast (.int .i32) (.int .i32 (s.acc + s.i)) = some (.int .i32 (s.acc + s.i))
          exact evalCast_i32_of_bounds (by omega) (by omega)
        · refine ⟨.int .i32 (s.acc + s.i), .int .i32 (s.acc + s.i), ?_, ?_, ?_⟩
          · simp [PureEval.evalExpr, AbsEnv.update]
          · change PureEval.evalCast (.int .i32) (.int .i32 (s.acc + s.i)) = some (.int .i32 (s.acc + s.i))
            exact evalCast_i32_of_bounds (by omega) (by omega)
          · refine ⟨.int .i32 (s.i + 1), .int .i32 (s.i + 1), ?_, ?_, ?_⟩
            · simp [PureEval.evalExpr, AbsEnv.update, hi,
                ofIntExact_i32_of_bounds (v := 1) (by omega) (by omega),
                evalIntBin_i32_add (b := 1) hiB.1 hiB.2 (by omega) (by omega) (by omega) (by omega)]
            · change PureEval.evalCast (.int .i32) (.int .i32 (s.i + 1)) = some (.int .i32 (s.i + 1))
              exact evalCast_i32_of_bounds (by omega) (by omega)
            · refine ⟨.int .i32 (s.i + 1), .int .i32 (s.i + 1), ?_, ?_, ?_⟩
              · simp [PureEval.evalExpr, AbsEnv.update]
              · change PureEval.evalCast (.int .i32) (.int .i32 (s.i + 1)) = some (.int .i32 (s.i + 1))
                exact evalCast_i32_of_bounds (by omega) (by omega)
              · simp [loopRep, loopPureModel, hlt, LoopState.step, AbsEnv.update, hlim]
      have hwp := pureVC_sound L prog mainFn body
        (fun e => loopRep L (loopPureModel.step s ()).2 e h) (fun _ => False) (fun _ => True) env hvc h trivial
      exact L.wp_conseq prog mainFn body _ _ _ _ env
        (fun e' h' hq => hq.1) (fun _ _ hr => False.elim hr.1) h hwp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s.acc, hacc, hbounds.1, hbounds.2⟩

/-- Main abstract verification theorem: all public contracts in `DemoCli.Code.contracts`
hold on `DemoCli.Code.tus` under ANY `L : CProgramLogic`, with ZERO imports of
`Semantics` or `Logic.Soundness`. -/
theorem demo_all_contracts_abstract (L : CProgramLogic) :
    AllContractsHold L tus contracts := by
  intro c hc
  simp only [contracts, List.mem_singleton] at hc
  subst hc
  let prog := linkTUs tus
  let mainFn := demoTU.fns[1]!
  let clampFn := demoTU.fns[0]!
  apply L.contract_of_wp prog mainFn mainContract 63
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro args hlen hcast
    dsimp only
    intro h ⟨hf63, hspec, hcf, heq, hfuel, hpre⟩
    match args with
    | [a0, a1] =>
      have hcast0 : PureEval.evalCast (.int .i32) a0 = some a0 :=
        hcast (.int .i32) a0 (by simp [mainContract])
      have hcast1 : PureEval.evalCast (.ptr (.ptr (.int .i8))) a1 = some a1 :=
        hcast (.ptr (.ptr (.int .i8))) a1 (by simp [mainContract])
      obtain ⟨argc, rfl, hargcLo, hargcHi⟩ := evalCast_i32_inv hcast0
      have _hargcGe0 : argc ≥ 0 := by
        have hp := L.specPred_pure_elim [.int .i32 argc, a1] none
          mainContract.pre hspec hpre
        rcases hp with ⟨⟨ia, ib, ha, hb, hge⟩, _⟩
        simp [PureEval.evalSpecInt?, PureEval.asInt?] at ha hb
        omega
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((mainFn.params.map (·.1)).zip [.int .i32 argc, a1]).lookup name)
      have hsfSplit : (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1) (L.StackFuel 62)) hf63 :=
        L.stackFuel_split 1 62 hf63 hfuel
      rcases hsfSplit with ⟨hf1, hf62, hc162, heq63, h1, h62⟩
      -- 1. `(void)argv;` (`__t0 = argv`)
      apply L.wp_seq prog mainFn
      apply L.wp_setLocal prog mainFn "__t0" (.var "argv" (.ptr (.ptr (.int .i8)))) a1 a1
      · rfl
      · exact hcast1
      let env0 := initEnv.update "__t0" a1
      -- 2. `__t1 = clamp_count(argc); limit = __t1;`
      apply L.wp_seq prog mainFn
      apply L.wp_seq prog mainFn
      have hcallPre :
          (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1)
            (@IProp.sep L.Heap L.sepAlg ((clampSummary L).pre [.int .i32 argc])
              (fun hk => ∀ rv h', L.sepAlg.compat hk h' →
                (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1) ((clampSummary L).post [.int .i32 argc] rv)) h' →
                L.wp prog mainFn
                  (.setLocal "limit" (.var "__t1" (.int .i32)))
                  (fun e => L.wp prog mainFn
                    (.seq (.setLocal "i" (.intLit .i32 0))
                      (.seq (.setLocal "acc" (.intLit .i32 0))
                        (.seq (.whileLoop
                          (.binary .lt (.var "i" (.int .i32)) (.var "limit" (.int .i32)) (.int .i32))
                          (.seq
                            (.seq
                              (.setLocal "acc" (.binary .add (.var "acc" (.int .i32)) (.var "i" (.int .i32)) (.int .i32)))
                              (.setLocal "__t2" (.var "acc" (.int .i32))))
                            (.seq
                              (.setLocal "i" (.binary .add (.var "i" (.int .i32)) (.intLit .i32 1) (.int .i32)))
                              (.setLocal "__t3" (.var "i" (.int .i32))))))
                          (.returnStmt (some (.var "acc" (.int .i32)))))))
                    (fun _ => fun _ => False)
                    (fun rv => @IProp.sep L.Heap L.sepAlg (fun _ => True)
                      (L.SpecPred [.int .i32 argc, a1] (some rv) mainContract.post)) e)
                  (fun rv => @IProp.sep L.Heap L.sepAlg (fun _ => True)
                    (L.SpecPred [.int .i32 argc, a1] (some rv) mainContract.post))
                  (env0.update "__t1" rv) (L.sepAlg.op hk h')))) h := by
        have hcEmp62 : L.sepAlg.compat L.sepAlg.emp (L.sepAlg.op hf62 hspec) :=
          L.sepAlg.compat_emp_left _
        have hc62s : L.sepAlg.compat hf62 hspec :=
          (L.sepAlg.compat_assoc hf1 hf62 hspec hc162 (by rwa [← heq63])).1
        have hc1_62s : L.sepAlg.compat hf1 (L.sepAlg.op hf62 hspec) :=
          (L.sepAlg.compat_assoc hf1 hf62 hspec hc162 (by rwa [← heq63])).2
        refine ⟨hf1, L.sepAlg.op hf62 hspec, hc1_62s, ?_, h1, ?_⟩
        · rw [heq, heq63, L.sepAlg.op_assoc hf1 hf62 hspec hc162 (by rwa [← heq63])]
        · refine ⟨L.sepAlg.emp, L.sepAlg.op hf62 hspec, hcEmp62, (L.sepAlg.op_emp_left _).symm,
            ⟨argc, rfl, hargcLo, hargcHi⟩, ?_⟩
          intro rv h' _ ⟨_, _, _, _, _, hrvEq⟩
          dsimp only [clampSummary] at hrvEq
          subst hrvEq
          have hclB := clampMath_bounds argc
          let env1 := env0.update "__t1" (.int .i32 (clampMath argc))
          let hret := L.sepAlg.op (L.sepAlg.op hf62 hspec) h'
          -- `limit = __t1;`
          apply L.wp_setLocal prog mainFn "limit" (.var "__t1" (.int .i32))
            (.int .i32 (clampMath argc)) (.int .i32 (clampMath argc))
          · simp [PureEval.evalExpr, AbsEnv.update]
          · change PureEval.evalCast (.int .i32) (.int .i32 (clampMath argc)) = some (.int .i32 (clampMath argc))
            exact evalCast_i32_of_bounds (by omega) (by omega)
          let env1' := env1.update "limit" (.int .i32 (clampMath argc))
          -- `i = 0; acc = 0;`
          apply L.wp_seq prog mainFn
          have hinitVC : pureVC mainFn (.setLocal "i" (.intLit .i32 0))
              (fun e => e "limit" = some (.int .i32 (clampMath argc)) ∧ e "i" = some (.int .i32 0))
              (fun _ => False) env1' := by
            refine ⟨.int .i32 0, .int .i32 0, ?_, ?_, ?_⟩
            · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
            · change PureEval.evalCast (.int .i32) (.int .i32 0) = some (.int .i32 0)
              exact evalCast_i32_of_bounds (by omega) (by omega)
            · simp [AbsEnv.update, env1']
          have hwpI := pureVC_sound L prog mainFn (.setLocal "i" (.intLit .i32 0)) _ _ (fun _ => True)
            env1' hinitVC hret trivial
          refine L.wp_conseq prog mainFn _ _ _ _ _ env1' ?_ (fun _ _ hr => False.elim hr.1) hret hwpI
          intro env2 h2 ⟨⟨hlim2, hi2⟩, _⟩
          apply L.wp_seq prog mainFn
          have haccVC : pureVC mainFn (.setLocal "acc" (.intLit .i32 0))
              (fun e => loopRep L (LoopState.init (clampMath argc)) e h2)
              (fun _ => False) env2 := by
            refine ⟨.int .i32 0, .int .i32 0, ?_, ?_, ?_⟩
            · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
            · change PureEval.evalCast (.int .i32) (.int .i32 0) = some (.int .i32 0)
              exact evalCast_i32_of_bounds (by omega) (by omega)
            · simp [loopRep, LoopState.init, AbsEnv.update, hlim2, hi2]
          have hwpAcc := pureVC_sound L prog mainFn (.setLocal "acc" (.intLit .i32 0)) _ _ (fun _ => True)
            env2 haccVC h2 trivial
          refine L.wp_conseq prog mainFn _ _ _ _ _ env2 ?_ (fun _ _ hr => False.elim hr.1) h2 hwpAcc
          intro env3 h3 ⟨hrep3, _⟩
          -- `while (i < limit) { acc = acc + i; i = i + 1; }; return acc;`
          apply L.wp_seq prog mainFn
          let Rpost : AbsVal → IProp L.Heap := fun rv =>
            @IProp.sep L.Heap L.sepAlg (fun _ => True)
              (L.SpecPred [.int .i32 argc, a1] (some rv) mainContract.post)
          have hloopWP := main_loop_refines L _ _ rfl rfl Rpost (LoopState.init (clampMath argc)) env3
            (LoopState.inv_init hclB.1 hclB.2) h3 hrep3
          refine L.wp_conseq prog mainFn _ _ _ _ _ env3 ?_ (fun _ => IProp.entails_refl _) h3 hloopWP
          intro env4 h4 ⟨acc, hacc4, haccLo, haccHi⟩
          apply L.wp_return_expr prog mainFn (.var "acc" (.int .i32)) (.int .i32 acc) (.int .i32 acc)
          · simp [PureEval.evalExpr, hacc4]
          · exact evalCast_i32_of_bounds (by omega) (by omega)
          · refine ⟨h4, L.sepAlg.emp, L.sepAlg.compat_symm _ _ (L.sepAlg.compat_emp_left h4), ?_, trivial, ?_⟩
            · rw [L.sepAlg.op_comm _ _ (L.sepAlg.compat_symm _ _ (L.sepAlg.compat_emp_left h4)),
                L.sepAlg.op_emp_left]
            · apply L.specPred_and_intro [.int .i32 argc, a1] (some (.int .i32 acc)) _ _ (fun _ => True)
              · apply L.specPred_pure_intro
                · exact Or.inr ⟨.ret, .intLit 0, Or.inr (Or.inl rfl)⟩
                · refine ⟨acc, 0, ?_, rfl, by omega⟩
                  simp [PureEval.evalSpecInt?, PureEval.asInt?]
              · apply L.specPred_pure_intro
                · exact Or.inr ⟨.ret, .intLit 100, Or.inl rfl⟩
                · refine ⟨acc, 100, ?_, rfl, by omega⟩
                  simp [PureEval.evalSpecInt?, PureEval.asInt?]
              · trivial
      have hargcEnv : env0 "argc" = some (.int .i32 argc) := rfl
      exact L.wp_call_internal_direct prog mainFn (some "__t1") clampFn.sym (.int .i32) [.int .i32]
        [.var "argc" (.int .i32)] [.int .i32 argc] (clampSummary L) _ _ env0
        (clamp_summary_valid L) rfl rfl (by simp [PureEval.evalExprList, PureEval.evalExpr, hargcEnv]) rfl
        (fun h => by cases h)
        (fun t v hm => by
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact evalCast_i32_of_bounds hargcLo hargcHi)
        (fun d hd rv _ hpost => by
          cases hd; dsimp only [clampSummary] at hpost; subst hpost
          have hcb := clampMath_bounds argc
          change PureEval.evalCast (.int .i32) (.int .i32 (clampMath argc)) = some (.int .i32 (clampMath argc))
          exact evalCast_i32_of_bounds (by omega) (by omega))
        h hcallPre
    | [] | [_] | _ :: _ :: _ :: _ => simp [mainContract] at hlen

end DemoCli.Proof
