import Libunistring.Proof.Lookup

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Libunistring.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof Libunistring.Spec

private theorem initStatics_noop {prog : Prog} {base strBase : Nat → UInt64}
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

/-- Concrete block property for a read-only 2D `const char[N][M]` string table. -/
def Str2DBlock (N M : Nat) (blk : Block) : Prop :=
  blk.kind = .global ∧ blk.perm = .ro ∧ blk.size = N * M ∧ blk.align = 1 ∧
  (∀ i < N * M, ∃ u : UInt8, blk.bytes i = .byte u) ∧
  (∀ k < N, ∃ j < M, blk.bytes (k * M + j) = .byte 0)

theorem str2DBlock_strlenAt {m : Mem} {b : BlockId} {N M k : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (h2d : Str2DBlock N M blk) (hk : k < N) :
    ∃ len < M, m.strlenAt b (Int64.ofInt ((k * M : Nat) : Int)) = some len := by
  obtain ⟨_, _, hsz, _, hall, hnul⟩ := h2d
  obtain ⟨j, hj, hzero⟩ := hnul k hk
  have hlt_blk : k * M + j < blk.size := by
    have : (k + 1) * M ≤ N * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hk)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlim := blk.sizeLt
  rw [ptrDiffLimit_val] at hlim
  have hoff : (Int64.ofInt ((k * M : Nat) : Int)).toInt = ((k * M : Nat) : Int) :=
    int64_ofInt_toInt (Int.natCast_nonneg _) (by omega)
  have hgo : ∀ d ≤ j, ∃ len ≤ j,
      Mem.strlenAt.go blk (k * M) (k * M + (j - d)) = some len := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨j, Nat.le_refl _, ?_⟩
      rw [Nat.sub_zero, Mem.strlenAt.go]
      have hlt : k * M + j < blk.size := hlt_blk
      simp only [hlt, ↓reduceDIte, hzero, Nat.add_sub_cancel_left]
    | succ d ih =>
      intro hd
      have hlt : k * M + (j - (d + 1)) < blk.size := by omega
      obtain ⟨u, hu⟩ := hall (k * M + (j - (d + 1))) (by omega)
      by_cases hu0 : u = 0
      · subst hu0
        refine ⟨j - (d + 1), Nat.sub_le _ _, ?_⟩
        rw [Mem.strlenAt.go]
        simp only [hlt, ↓reduceDIte, hu, Nat.add_sub_cancel_left]
      · obtain ⟨len, hlen, hrec⟩ := ih (by omega)
        refine ⟨len, hlen, ?_⟩
        rw [Mem.strlenAt.go]
        simp only [hlt, ↓reduceDIte, hu]
        have hstep : k * M + (j - (d + 1)) + 1 = k * M + (j - d) := by omega
        rw [hstep]; exact hrec
  obtain ⟨len, hlen, hres⟩ := hgo j (Nat.le_refl _)
  rw [Nat.sub_self, Nat.add_zero] at hres
  refine ⟨len, by omega, ?_⟩
  unfold Mem.strlenAt
  rw [hb, hoff]
  have hnn : (0 : Int) ≤ ((k * M : Nat) : Int) := Int.natCast_nonneg _
  have hle0 : k * M ≤ blk.size := by omega
  simp only [bind, Option.bind, Int.toNat_natCast, hnn, hle0, decide_true, Bool.and_self, guard_true, hres]

private theorem writeBytes_preserves_str2d {m m' : Mem} {b : BlockId} {N M : Nat}
    {blk : Block} {off : Int64} {bs : List MemByte}
    (hb : m.blocks b = some blk) (hwr : m.writeBytes b off bs = some m')
    (hall_blk : ∀ i < N * M, ∃ u : UInt8, blk.bytes i = .byte u)
    (hall_bs : ∀ mb ∈ bs, ∃ u : UInt8, mb = .byte u)
    (hsz : blk.size = N * M)
    (hkeep : ∀ k < N, ∃ j < M,
      (if off.toInt.toNat ≤ k * M + j ∧ k * M + j < off.toInt.toNat + bs.length
       then bs[k * M + j - off.toInt.toNat]?.getD .undef
       else blk.bytes (k * M + j)) = .byte 0) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧
      blk'.size = N * M ∧ blk'.align = blk.align ∧
      (∀ i < N * M, ∃ u : UInt8, blk'.bytes i = .byte u) ∧
      (∀ k < N, ∃ j < M, blk'.bytes (k * M + j) = .byte 0) := by
  unfold Mem.writeBytes at hwr
  split at hwr
  · cases hwr
  · next blk0 hblk0 =>
    rw [hb, Option.some.injEq] at hblk0; subst hblk0
    split at hwr
    · simp only [Option.some.injEq] at hwr
      subst hwr
      let blk' : Block := { blk with
        bytes := fun i =>
          if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length then bs[i - off.toInt.toNat]?.getD .undef
          else blk.bytes i }
      refine ⟨blk', by simp only [beq_self_eq_true, ↓reduceIte]; rfl, rfl, rfl, hsz, rfl, ?_, ?_⟩
      · intro i hi
        dsimp only [blk']
        by_cases hmem : off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
        · simp only [hmem, and_self, ↓reduceIte]
          have hlt : i - off.toInt.toNat < bs.length := by omega
          rw [List.getElem?_eq_getElem hlt]
          exact hall_bs _ (List.getElem_mem hlt)
        · simp only [hmem, ↓reduceIte]
          exact hall_blk i hi
      · intro k hk
        obtain ⟨j, hj, h0⟩ := hkeep k hk
        exact ⟨j, hj, h0⟩
    · cases hwr

private theorem writeInitList_str2d {prog : Prog} {env : Env} {strBase : Nat → UInt64}
    {b : BlockId} {N M : Nat} {strs : List String} {idx ns ns' : Nat} {m m' : Mem} {blk : Block}
    (hb : m.blocks b = some blk)
    (hsz : blk.size = N * M) (hal : blk.align = 1) (hkd : blk.kind = .global) (hpm : blk.perm = .rw)
    (hall : ∀ i < N * M, ∃ u : UInt8, blk.bytes i = .byte u)
    (hprev : ∀ k < N, blk.bytes (k * M + (M - 1)) = .byte 0)
    (hM : 0 < M)
    (hlen : idx + strs.length ≤ N)
    (hstrs : strs.all (fun s => decide (s.utf8ByteSize < M)) = true)
    (hwi : writeInitList prog env m strBase b 0 (.array (.const_ (.int .i8)) (some M)) idx
      (strs.map fun s => InitVal.expr (.strLit s)) ns = some (m', ns')) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .global ∧ blk'.perm = .rw ∧
      blk'.size = N * M ∧ blk'.align = 1 ∧
      (∀ i < N * M, ∃ u : UInt8, blk'.bytes i = .byte u) ∧
      (∀ k < N, ∃ j < M, blk'.bytes (k * M + j) = .byte 0) := by
  induction strs generalizing idx ns m blk with
  | nil =>
    simp only [List.map_nil, writeInitList, Option.some.injEq, Prod.mk.injEq] at hwi
    obtain ⟨rfl, _⟩ := hwi
    exact ⟨blk, hb, hkd, hpm, hsz, hal, hall, fun k hk => ⟨M - 1, by omega, hprev k hk⟩⟩
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hstrs
    simp only [List.length_cons] at hlen
    simp only [List.map_cons, writeInitList, bind, Option.bind] at hwi
    have hszEl : sizeofTy prog.tags (.array (.const_ (.int .i8)) (some M)) = M := by
      simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    rw [hszEl] at hwi
    have hlim := blk.sizeLt
    rw [ptrDiffLimit_val] at hlim
    have hidxM : idx * M + M ≤ N * M := by
      have : (idx + 1) * M ≤ N * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hoff0 : (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt = (idx * M : Nat) := by
      have h0 : (0 : Int64).toInt = 0 := by decide
      rw [h0, Int.zero_add]
      exact int64_ofInt_toInt (Int.natCast_nonneg _) (by omega)
    let bs : List MemByte :=
      (List.range s.utf8ByteSize).map (fun i => MemByte.byte ((s.toUTF8[i]?).getD 0)) ++ [.byte 0]
    have hbs_len : bs.length = s.utf8ByteSize + 1 := by simp [bs]
    have hwi1 : (do
        let (m1, ns1) ← (m.writeBytes b (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs).map (·, ns)
        writeInitList prog env m1 strBase b 0 (.array (.const_ (.int .i8)) (some M)) (idx + 1)
          (rest.map fun s => InitVal.expr (.strLit s)) ns1) = some (m', ns') := hwi
    cases hwr : m.writeBytes b (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs with
    | none => rw [hwr] at hwi1; cases hwi1
    | some m1 =>
      simp only [hwr, Option.map_some, bind, Option.bind] at hwi1
      have hkeep : ∀ k < N,
          (if (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat ≤ k * M + (M - 1) ∧
              k * M + (M - 1) < (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat + bs.length
           then bs[k * M + (M - 1) - (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat]?.getD .undef
           else blk.bytes (k * M + (M - 1))) = .byte 0 := by
        intro k hk
        rw [hoff0, Int.toNat_natCast]
        by_cases hkeq : k = idx
        · subst hkeq
          by_cases hhit : k * M + (M - 1) < k * M + bs.length
          · have hge : k * M ≤ k * M + (M - 1) := Nat.le_add_right _ _
            simp only [hge, hhit, and_self, ↓reduceIte]
            have hpos : M - 1 = s.utf8ByteSize := by omega
            have hsub : k * M + (M - 1) - k * M = s.utf8ByteSize := by omega
            rw [hsub]
            simp [bs]
          · simp only [hhit, and_false, ↓reduceIte]
            exact hprev k hk
        · have hout : ¬ (idx * M ≤ k * M + (M - 1) ∧ k * M + (M - 1) < idx * M + bs.length) := by
            intro ⟨hlo, hhi⟩
            have hlt_or_gt : k < idx ∨ idx < k := Nat.lt_or_gt_of_ne hkeq
            rcases hlt_or_gt with hlt | hgt
            · have : (k + 1) * M ≤ idx * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have : (idx + 1) * M ≤ k * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hgt)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
          simp only [hout, ↓reduceIte]
          exact hprev k hk
      have hall_bs : ∀ mb ∈ bs, ∃ u : UInt8, mb = .byte u := by
        intro mb hmb
        simp only [bs, List.mem_append, List.mem_map, List.mem_singleton] at hmb
        rcases hmb with ⟨_, _, rfl⟩ | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨0, rfl⟩
      obtain ⟨blk1, hb1, hkd1, hpm1, hsz1, hal1, hall1, _⟩ :=
        writeBytes_preserves_str2d hb hwr hall hall_bs hsz (fun k hk => ⟨M - 1, by omega, hkeep k hk⟩)
      have hprev1 : ∀ k < N, blk1.bytes (k * M + (M - 1)) = .byte 0 := by
        intro k hk
        unfold Mem.writeBytes at hwr
        split at hwr
        · cases hwr
        · next blk0 hblk0 =>
          rw [hb, Option.some.injEq] at hblk0; subst hblk0
          split at hwr
          · simp only [Option.some.injEq] at hwr
            subst hwr
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb1
            subst hb1
            exact hkeep k hk
          · cases hwr
      exact ih hb1 hsz1 (hal1.trans hal) (hkd1.trans hkd) (hpm1.trans hpm) hall1 hprev1 (by omega) hstrs.2 hwi1

private theorem allocVarInit_str2d {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {bid : BlockId} {ty : CTy}
    {name : String} {N M : Nat} {strs : List String}
    (hN : 0 < N) (hM : 0 < M)
    (hlen : strs.length ≤ N)
    (hstrs : strs.all (fun s => decide (s.utf8ByteSize < M)) = true)
    (halloc : allocVarInit prog env m base strBase idx ns
      { name := name
        ty := .array (.array (.const_ (.int .i8)) (some M)) (some N)
        init? := some (.list (strs.map fun s => .expr (.strLit s))) } = some (bid, ty, m', ns')) :
    ty = .array (.array (.const_ (.int .i8)) (some M)) (some N) ∧
    ∃ blk, m'.blocks bid = some blk ∧ Str2DBlock N M blk := by
  unfold allocVarInit at halloc
  simp only [resolveDeclTy, bind, Option.bind] at halloc
  have hsz_ty : max 1 (sizeofTy prog.tags (.array (.array (.const_ (.int .i8)) (some M)) (some N))) = N * M := by
    have hmul : 1 ≤ N * M := Nat.mul_pos hN hM
    simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, Nat.max_eq_right hmul]
  have hal_ty : max 1 (alignofTy prog.tags (.array (.array (.const_ (.int .i8)) (some M)) (some N))) = 1 := by
    simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  rw [hsz_ty, hal_ty] at halloc
  cases ha1 : allocChecked m (N * M) 1 .rw .global (base idx) (fun _ => .byte 0) with
  | none => rw [ha1] at halloc; cases halloc
  | some p1 =>
    rcases p1 with ⟨b1, m1⟩
    rw [ha1] at halloc; dsimp only at halloc
    have hb1 : ∃ blk1, m1.blocks b1 = some blk1 ∧ blk1.size = N * M ∧ blk1.align = 1 ∧
        blk1.kind = .global ∧ blk1.perm = .rw ∧ (∀ i, blk1.bytes i = .byte 0) := by
      unfold allocChecked at ha1
      split at ha1
      · next hszLt =>
        split at ha1
        · next halPos =>
          split at ha1
          · next hba =>
            simp only [Option.some.injEq] at ha1
            obtain ⟨rfl, rfl⟩ := ha1
            exact ⟨Block.mk (N * M) 1 .rw .global (base idx) (fun _ => .byte 0) hszLt halPos hba,
              by simp, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          · cases ha1
        · cases ha1
      · cases ha1
    obtain ⟨blk1, hmb1, hsz1, hal1, hkd1, hpm1, hby1⟩ := hb1
    unfold writeInitVal at halloc
    simp only [CTy.unqual] at halloc
    cases hwi : writeInitList prog env m1 strBase b1 0 (.array (.const_ (.int .i8)) (some M)) 0
        (strs.map fun s => InitVal.expr (.strLit s)) ns with
    | none => rw [hwi] at halloc; cases halloc
    | some p2 =>
      rcases p2 with ⟨m2, ns2⟩
      rw [hwi] at halloc
      simp only [CTy.isReadOnly, ↓reduceIte, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := halloc
      obtain ⟨blk2, hmb2, hkd2, hpm2, hsz2, hal2, hall2, hnul2⟩ :=
        writeInitList_str2d hmb1 hsz1 hal1 hkd1 hpm1 (fun i _ => ⟨0, hby1 i⟩)
          (fun k _ => hby1 _) hM (by simpa using hlen) hstrs hwi
      refine ⟨rfl, { blk2 with perm := .ro }, ?_, ?_⟩
      · simp [hmb2]
      · exact ⟨hkd2, rfl, hsz2, hal2, hall2, hnul2⟩

def Str2DTableFact (env : Env) (m0 : Mem) (name : String) (N M : Nat) : Prop :=
  ∃ (bid : BlockId) (blk : Block),
    env.lookup name = some (bid, .array (.array (.const_ (.int .i8)) (some M)) (some N)) ∧
    m0.blocks bid = some blk ∧ Str2DBlock N M blk

structure InitTables (env : Env) (m0 : Mem) : Prop where
  bidiName : Str2DTableFact env m0 "u_bidi_class_name" 19 4
  bidiLong : Str2DTableFact env m0 "u_bidi_class_long_name" 19 24
  incbName : Str2DTableFact env m0 "u_indic_conjunct_break_name" 4 10
  joinName : Str2DTableFact env m0 "u_joining_type_name" 6 2
  joinLong : Str2DTableFact env m0 "u_joining_type_long_name" 6 14
  envNames : env.map Prod.fst = ["u_joining_type_long_name", "u_joining_type_name",
    "u_indic_conjunct_break_name", "u_bidi_class_long_name", "u_bidi_class_name", "errno"]

private theorem allocVarInit_preserves_old {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {bid b : BlockId} {ty : CTy}
    {d : VarDecl} {blk : Block}
    (hb : m.blocks b = some blk)
    (halloc : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    m'.blocks b = some blk :=
  allocVarInit_preserves_block hb halloc

theorem init_tables {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    InitTables env m0 := by
  unfold initProg at hi
  rw [contracted_linkTUs] at hi
  simp only [bind, Option.bind] at hi
  cases he : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) with
  | none => rw [he] at hi; cases hi
  | some pe =>
    rcases pe with ⟨eBid, mE⟩
    rw [he] at hi; dsimp only at hi
    rw [show (progOfTUs Libunistring.Contracted.files).globals = [
      (.static_, Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name),
      (.static_, Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name),
      (.static_, Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name),
      (.static_, Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name),
      (.static_, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name)] from baseProg_globals_eq] at hi
    cases hg : initProg.initGlobs gb str (progOfTUs Libunistring.Contracted.files) 0 0 [("errno", eBid, .int .i32)] mE
        [(.static_, _), (.static_, _), (.static_, _), (.static_, _), (.static_, _)] with
    | none => rw [hg] at hi; cases hi
    | some pg =>
      rcases pg with ⟨gEnv, m1, ns1⟩
      rw [hg] at hi; dsimp only at hi
      split at hi
      · cases hi
      · next ps hs =>
        rcases ps with ⟨fnStaticList, m2⟩
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
        have hm21 : m2 = m1 := initStatics_noop all_tu_statics_nil hs
        subst hm21
        -- Unroll the 5 globals in initGlobs
        unfold initProg.initGlobs at hg
        dsimp only [Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name] at hg; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_bidi_class_name" == "errno") = false by decide),
          Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hg
        cases ha0 : allocVarInit baseProg [("errno", eBid, .int .i32)] mE gb str 0 0 _ with
        | none => rw [ha0] at hg; cases hg
        | some r0 =>
          rcases r0 with ⟨b0, t0, m_0, ns_0⟩; rw [ha0] at hg; dsimp only at hg
          unfold initProg.initGlobs at hg
          dsimp only [Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name] at hg; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_bidi_class_long_name" == "u_bidi_class_name") = false by decide),
            (show ("u_bidi_class_long_name" == "errno") = false by decide),
            Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hg
          cases ha1 : allocVarInit baseProg _ m_0 gb str 1 ns_0 _ with
          | none => rw [ha1] at hg; cases hg
          | some r1 =>
            rcases r1 with ⟨b1, t1, m_1, ns_1⟩; rw [ha1] at hg; dsimp only at hg
            unfold initProg.initGlobs at hg
            dsimp only [Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name] at hg; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_indic_conjunct_break_name" == "u_bidi_class_long_name") = false by decide),
              (show ("u_indic_conjunct_break_name" == "u_bidi_class_name") = false by decide),
              (show ("u_indic_conjunct_break_name" == "errno") = false by decide),
              Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hg
            cases ha2 : allocVarInit baseProg _ m_1 gb str 2 ns_1 _ with
            | none => rw [ha2] at hg; cases hg
            | some r2 =>
              rcases r2 with ⟨b2, t2, m_2, ns_2⟩; rw [ha2] at hg; dsimp only at hg
              unfold initProg.initGlobs at hg
              dsimp only [Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name] at hg; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_joining_type_name" == "u_indic_conjunct_break_name") = false by decide),
                (show ("u_joining_type_name" == "u_bidi_class_long_name") = false by decide),
                (show ("u_joining_type_name" == "u_bidi_class_name") = false by decide),
                (show ("u_joining_type_name" == "errno") = false by decide),
                Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hg
              cases ha3 : allocVarInit baseProg _ m_2 gb str 3 ns_2 _ with
              | none => rw [ha3] at hg; cases hg
              | some r3 =>
                rcases r3 with ⟨b3, t3, m_3, ns_3⟩; rw [ha3] at hg; dsimp only at hg
                unfold initProg.initGlobs at hg
                dsimp only [Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name] at hg; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_joining_type_long_name" == "u_joining_type_name") = false by decide),
                  (show ("u_joining_type_long_name" == "u_indic_conjunct_break_name") = false by decide),
                  (show ("u_joining_type_long_name" == "u_bidi_class_long_name") = false by decide),
                  (show ("u_joining_type_long_name" == "u_bidi_class_name") = false by decide),
                  (show ("u_joining_type_long_name" == "errno") = false by decide),
                  Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hg
                cases ha4 : allocVarInit baseProg _ m_3 gb str 4 ns_3 _ with
                | none => rw [ha4] at hg; cases hg
                | some r4 =>
                  rcases r4 with ⟨b4, t4, m_4, ns_4⟩; rw [ha4] at hg; dsimp only at hg
                  simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hg
                  obtain ⟨rfl, rfl, rfl⟩ := hg
                  obtain ⟨rfl, blk0, hmb0, h2d0⟩ := allocVarInit_str2d (N := 19) (M := 4)
                    (strs := ["L", "LRE", "LRO", "R", "AL", "RLE", "RLO", "PDF", "EN", "ES", "ET", "AN", "CS", "NSM", "BN", "B", "S", "WS", "ON"])
                    (by decide) (by decide) (by decide) (by decide) ha0
                  obtain ⟨rfl, blk1, hmb1, h2d1⟩ := allocVarInit_str2d (N := 19) (M := 24)
                    (strs := ["Left To Right", "Left To Right Embedding", "Left To Right Override", "Right To Left", "Arabic Letter", "Right To Left Embedding", "Right To Left Override", "Pop Directional Format", "European Number", "European Separator", "European Terminator", "Arabic Number", "Common Separator", "Nonspacing Mark", "Boundary Neutral", "Paragraph Separator", "Segment Separator", "White Space", "Other Neutral"])
                    (by decide) (by decide) (by decide) (by decide) ha1
                  obtain ⟨rfl, blk2, hmb2, h2d2⟩ := allocVarInit_str2d (N := 4) (M := 10)
                    (strs := ["None", "Consonant", "Linker", "Extend"])
                    (by decide) (by decide) (by decide) (by decide) ha2
                  obtain ⟨rfl, blk3, hmb3, h2d3⟩ := allocVarInit_str2d (N := 6) (M := 2)
                    (strs := ["U", "T", "C", "L", "R", "D"])
                    (by decide) (by decide) (by decide) (by decide) ha3
                  obtain ⟨rfl, blk4, hmb4, h2d4⟩ := allocVarInit_str2d (N := 6) (M := 14)
                    (strs := ["Non Joining", "Transparent", "Join Causing", "Left Joining", "Right Joining", "Dual Joining"])
                    (by decide) (by decide) (by decide) (by decide) ha4
                  have hmb0' := allocVarInit_preserves_old (allocVarInit_preserves_old (allocVarInit_preserves_old (allocVarInit_preserves_old hmb0 ha1) ha2) ha3) ha4
                  have hmb1' := allocVarInit_preserves_old (allocVarInit_preserves_old (allocVarInit_preserves_old hmb1 ha2) ha3) ha4
                  have hmb2' := allocVarInit_preserves_old (allocVarInit_preserves_old hmb2 ha3) ha4
                  have hmb3' := allocVarInit_preserves_old hmb3 ha4
                  exact ⟨
                    ⟨b0, blk0, by rfl, hmb0', h2d0⟩,
                    ⟨b1, blk1, by rfl, hmb1', h2d1⟩,
                    ⟨b2, blk2, by rfl, hmb2', h2d2⟩,
                    ⟨b3, blk3, by rfl, hmb3', h2d3⟩,
                    ⟨b4, blk4, by rfl, hmb4, h2d4⟩,
                    rfl⟩

theorem init_prog_eq {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    prog.tags = baseProg.tags ∧
    prog.fns = baseProg.fns ∧
    prog.fnProtos = baseProg.fnProtos ∧
    prog.globalEnv = env ∧
    ∀ fn, prog.fnStatics fn = [] := by
  unfold initProg at hi
  rw [contracted_linkTUs] at hi
  simp only [bind, Option.bind] at hi
  split at hi; · cases hi
  · dsimp only at hi; split at hi; · cases hi
    · dsimp only at hi; split at hi; · cases hi
      · next _ _ _ hs =>
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
        refine ⟨rfl, rfl, rfl, rfl, fun fn => ?_⟩
        change _ ++ baseProg.fnStatics fn = []
        rw [initStatics_lookup_getD_nil all_tu_statics_nil (fun _ h => by cases h) hs,
          baseProg_fnStatics, List.nil_append]

private theorem writeInitList_str2d_some {prog : Prog} {env : Env} {strBase : Nat → UInt64}
    {b : BlockId} {N M : Nat} {strs : List String} {idx ns : Nat} {m : Mem} {blk : Block}
    (hb : m.blocks b = some blk) (hsz : blk.size = N * M) (hpm : blk.perm = .rw)
    (hlen : idx + strs.length ≤ N)
    (hstrs : strs.all (fun s => decide (s.utf8ByteSize < M)) = true) :
    ∃ m' ns', writeInitList prog env m strBase b 0 (.array (.const_ (.int .i8)) (some M)) idx
      (strs.map fun s => InitVal.expr (.strLit s)) ns = some (m', ns') := by
  induction strs generalizing idx ns m blk with
  | nil => exact ⟨m, ns, rfl⟩
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hstrs
    simp only [List.length_cons] at hlen
    simp only [List.map_cons, writeInitList, bind, Option.bind]
    have hszEl : sizeofTy prog.tags (.array (.const_ (.int .i8)) (some M)) = M := by
      simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    rw [hszEl]
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    have hidxM : idx * M + M ≤ N * M := by
      have : (idx + 1) * M ≤ N * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hoff0 : (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt = (idx * M : Nat) := by
      have h0 : (0 : Int64).toInt = 0 := by decide
      rw [h0, Int.zero_add]
      exact int64_ofInt_toInt (Int.natCast_nonneg _) (by omega)
    let bs : List MemByte :=
      (List.range s.utf8ByteSize).map (fun i => MemByte.byte ((s.toUTF8[i]?).getD 0)) ++ [.byte 0]
    have hbs_len : bs.length = s.utf8ByteSize + 1 := by simp [bs]
    have hin : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs.length = true := by
      rw [inBounds_iff, hoff0, Int.toNat_natCast]; exact ⟨Int.natCast_nonneg _, by omega⟩
    have hwr : ∃ m1, m.writeBytes b (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs = some m1 ∧
        ∃ blk1, m1.blocks b = some blk1 ∧ blk1.size = N * M ∧ blk1.perm = .rw := by
      unfold Mem.writeBytes
      split
      · next hnone => rw [hb] at hnone; cases hnone
      · next blk0 hblk0 =>
        rw [hb, Option.some.injEq] at hblk0; subst hblk0
        have hc : ((blk.perm == .rw) && Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs.length) = true := by
          simp only [hpm, beq_self_eq_true, Bool.true_and, hin]
        simp only [hc, ↓reduceIte]
        let blk' : Block := { blk with
          bytes := fun i =>
            if (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat ≤ i ∧
               i < (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat + bs.length
            then bs[i - (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))).toInt.toNat]?.getD .undef
            else blk.bytes i }
        exact ⟨_, rfl, blk', by simp only [beq_self_eq_true, ↓reduceIte]; rfl, hsz, hpm⟩
    obtain ⟨m1, hm1, blk1, hb1, hsz1, hpm1⟩ := hwr
    obtain ⟨m', ns', hr⟩ := ih (idx := idx + 1) hb1 hsz1 hpm1 (by omega) hstrs.2
    refine ⟨m', ns', ?_⟩
    change (do
      let (m1', ns1') ← (m.writeBytes b (Int64.ofInt ((0 : Int64).toInt + (idx * M : Nat))) bs).map (·, ns)
      writeInitList prog env m1' strBase b 0 (.array (.const_ (.int .i8)) (some M)) (idx + 1)
        (rest.map fun s => InitVal.expr (.strLit s)) ns1') = some (m', ns')
    rw [hm1]; exact hr

private theorem allocVarInit_str2d_some {prog : Prog} {env : Env} {m : Mem}
    {idx ns : Nat} {name : String} {N M : Nat} {strs : List String}
    (hN : 0 < N) (hM : 0 < M) (hszLt : N * M < ptrDiffLimit)
    (hlen : strs.length ≤ N)
    (hstrs : strs.all (fun s => decide (s.utf8ByteSize < M)) = true) :
    ∃ bid ty m' ns', allocVarInit prog env m (fun _ => 0) (fun _ => 0) idx ns
      { name := name
        ty := .array (.array (.const_ (.int .i8)) (some M)) (some N)
        init? := some (.list (strs.map fun s => .expr (.strLit s))) } = some (bid, ty, m', ns') := by
  unfold allocVarInit; simp only [resolveDeclTy, bind, Option.bind]
  have hsz_ty : max 1 (sizeofTy prog.tags (.array (.array (.const_ (.int .i8)) (some M)) (some N))) = N * M := by
    have hmul : 1 ≤ N * M := Nat.mul_pos hN hM
    simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, Nat.max_eq_right hmul]
  have hal_ty : max 1 (alignofTy prog.tags (.array (.array (.const_ (.int .i8)) (some M)) (some N))) = 1 := by
    simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  rw [hsz_ty, hal_ty]
  have ha1 : allocChecked m (N * M) 1 .rw .global 0 (fun _ => .byte 0) =
      some (m.alloc (N * M) 1 .rw .global 0 (fun _ => .byte 0) hszLt (by decide) (by decide)) := by
    unfold allocChecked; simp [hszLt]
  rw [ha1]; dsimp only
  let p1 := m.alloc (N * M) 1 .rw .global 0 (fun _ => .byte 0) hszLt (by decide) (by decide)
  have hb1 : p1.2.blocks p1.1 = some (Block.mk (N * M) 1 .rw .global 0 (fun _ => .byte 0) hszLt (by decide) (by decide)) := by
    simp [p1, Mem.alloc]
  unfold writeInitVal; simp only [CTy.unqual]
  obtain ⟨m2, ns2, hwi⟩ := writeInitList_str2d_some (prog := prog) (env := env) (strBase := fun _ => 0)
    (idx := 0) (ns := ns) (strs := strs) hb1 rfl rfl (by simpa using hlen) hstrs
  simp only [p1] at hwi
  rw [hwi]
  exact ⟨_, _, _, _, rfl⟩

private theorem initStatics_nil_some {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m : Mem} {acc : List (String × Env)} {fns : List FnDef}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = []) :
    ∃ acc', initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m) := by
  induction fns generalizing idx ns acc with
  | nil => exact ⟨acc, rfl⟩
  | cons f rest ih =>
    unfold initProg.initStatics
    rw [hstat f (.head _)]
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    exact ih (fun g hg => hstat g (.tail _ hg))

theorem init_exists : ∃ gb sb str eb, (initProg Libunistring.Contracted.files gb sb str eb).isSome := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, ?_⟩
  unfold initProg; rw [contracted_linkTUs]; simp only [bind, Option.bind]
  have h4lt : 4 < ptrDiffLimit := by unfold ptrDiffLimit; decide
  have he : allocChecked Mem.empty 4 4 .rw .global 0 (fun _ => .byte 0) =
      some (Mem.empty.alloc 4 4 .rw .global 0 (fun _ => .byte 0) h4lt (by decide) (by decide)) := by
    unfold allocChecked; simp [h4lt]
  rw [he]; dsimp only
  generalize Mem.empty.alloc 4 4 .rw .global 0 (fun _ => .byte 0) h4lt (by decide) (by decide) = eAlloc
  have hgl : (progOfTUs Libunistring.Contracted.files).globals = [
    (.static_, Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name),
    (.static_, Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name),
    (.static_, Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name),
    (.static_, Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name),
    (.static_, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name)] := baseProg_globals_eq
  rw [hgl]
  unfold initProg.initGlobs
  dsimp only [Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name]; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_bidi_class_name" == "errno") = false by decide),
    Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨b0, t0, m0, ns0, ha0⟩ := allocVarInit_str2d_some (prog := progOfTUs Libunistring.Contracted.files)
    (env := [("errno", eAlloc.1, .int .i32)]) (m := eAlloc.2) (idx := 0) (ns := 0)
    (name := "u_bidi_class_name") (N := 19) (M := 4)
    (strs := ["L", "LRE", "LRO", "R", "AL", "RLE", "RLO", "PDF", "EN", "ES", "ET", "AN", "CS", "NSM", "BN", "B", "S", "WS", "ON"])
    (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide) (by decide)
  dsimp only [List.map] at ha0; rw [ha0]; dsimp only
  unfold initProg.initGlobs
  dsimp only [Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name]; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_bidi_class_long_name" == "u_bidi_class_name") = false by decide),
    (show ("u_bidi_class_long_name" == "errno") = false by decide),
    Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨b1, t1, m1, ns1, ha1⟩ := allocVarInit_str2d_some (prog := progOfTUs Libunistring.Contracted.files)
    (env := ("u_bidi_class_name", b0, t0) :: [("errno", eAlloc.1, .int .i32)]) (m := m0) (idx := 1) (ns := ns0)
    (name := "u_bidi_class_long_name") (N := 19) (M := 24)
    (strs := ["Left To Right", "Left To Right Embedding", "Left To Right Override", "Right To Left", "Arabic Letter", "Right To Left Embedding", "Right To Left Override", "Pop Directional Format", "European Number", "European Separator", "European Terminator", "Arabic Number", "Common Separator", "Nonspacing Mark", "Boundary Neutral", "Paragraph Separator", "Segment Separator", "White Space", "Other Neutral"])
    (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide) (by decide)
  dsimp only [List.map] at ha1; rw [ha1]; dsimp only
  unfold initProg.initGlobs
  dsimp only [Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name]; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_indic_conjunct_break_name" == "u_bidi_class_long_name") = false by decide),
    (show ("u_indic_conjunct_break_name" == "u_bidi_class_name") = false by decide),
    (show ("u_indic_conjunct_break_name" == "errno") = false by decide),
    Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨b2, t2, m2, ns2, ha2⟩ := allocVarInit_str2d_some (prog := progOfTUs Libunistring.Contracted.files)
    (env := ("u_bidi_class_long_name", b1, t1) :: ("u_bidi_class_name", b0, t0) :: [("errno", eAlloc.1, .int .i32)]) (m := m1) (idx := 2) (ns := ns1)
    (name := "u_indic_conjunct_break_name") (N := 4) (M := 10)
    (strs := ["None", "Consonant", "Linker", "Extend"])
    (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide) (by decide)
  dsimp only [List.map] at ha2; rw [ha2]; dsimp only
  unfold initProg.initGlobs
  dsimp only [Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name]; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_joining_type_name" == "u_indic_conjunct_break_name") = false by decide),
    (show ("u_joining_type_name" == "u_bidi_class_long_name") = false by decide),
    (show ("u_joining_type_name" == "u_bidi_class_name") = false by decide),
    (show ("u_joining_type_name" == "errno") = false by decide),
    Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨b3, t3, m3, ns3, ha3⟩ := allocVarInit_str2d_some (prog := progOfTUs Libunistring.Contracted.files)
    (env := ("u_indic_conjunct_break_name", b2, t2) :: ("u_bidi_class_long_name", b1, t1) :: ("u_bidi_class_name", b0, t0) :: [("errno", eAlloc.1, .int .i32)]) (m := m2) (idx := 3) (ns := ns2)
    (name := "u_joining_type_name") (N := 6) (M := 2)
    (strs := ["U", "T", "C", "L", "R", "D"])
    (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide) (by decide)
  dsimp only [List.map] at ha3; rw [ha3]; dsimp only
  unfold initProg.initGlobs
  dsimp only [Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name]; simp only [baseProg_globalFnScope, List.nil_append, List.lookup, (show ("u_joining_type_long_name" == "u_joining_type_name") = false by decide),
    (show ("u_joining_type_long_name" == "u_indic_conjunct_break_name") = false by decide),
    (show ("u_joining_type_long_name" == "u_bidi_class_long_name") = false by decide),
    (show ("u_joining_type_long_name" == "u_bidi_class_name") = false by decide),
    (show ("u_joining_type_long_name" == "errno") = false by decide),
    Option.isSome, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨b4, t4, m4, ns4, ha4⟩ := allocVarInit_str2d_some (prog := progOfTUs Libunistring.Contracted.files)
    (env := ("u_joining_type_name", b3, t3) :: ("u_indic_conjunct_break_name", b2, t2) :: ("u_bidi_class_long_name", b1, t1) :: ("u_bidi_class_name", b0, t0) :: [("errno", eAlloc.1, .int .i32)]) (m := m3) (idx := 4) (ns := ns3)
    (name := "u_joining_type_long_name") (N := 6) (M := 14)
    (strs := ["Non Joining", "Transparent", "Join Causing", "Left Joining", "Right Joining", "Dual Joining"])
    (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide) (by decide)
  dsimp only [List.map] at ha4; rw [ha4]; dsimp only
  simp only [initProg.initGlobs]
  obtain ⟨acc', hs⟩ := initStatics_nil_some (prog := progOfTUs Libunistring.Contracted.files) (base := fun _ => 0) (strBase := fun _ => 0)
    (gEnv := ("u_joining_type_long_name", b4, t4) :: ("u_joining_type_name", b3, t3) :: ("u_indic_conjunct_break_name", b2, t2) :: ("u_bidi_class_long_name", b1, t1) :: ("u_bidi_class_name", b0, t0) :: [("errno", eAlloc.1, .int .i32)])
    (idx := 0) (ns := ns4) (m := m4) (acc := []) all_tu_statics_nil
  split
  · rfl
  · next hnone =>
    split at hnone
    · next hstat =>
      have : some (acc', m4) = none := hs.symm.trans hstat
      cases this
    · simp only [pure, Pure.pure] at hnone; cases hnone

end Libunistring.Proof
