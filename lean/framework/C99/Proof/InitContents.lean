import C99.Proof.GlobalBindings

/-! Generic content projections for initialized global data. -/

namespace C99.Proof

open C99 Machine C99.Sem

/-- A successful checked allocation records its requested geometry and initializer bytes in the
new block. -/
theorem allocChecked_new_block_contents {m m' : Mem} {sz al : Nat} {perm : Perm}
    {kind : AllocKind} {base : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (halloc : allocChecked m sz al perm kind base init = some (bid, m')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.size = sz ∧ blk.align = al ∧
      blk.perm = perm ∧ blk.kind = kind ∧ blk.baseAddr = base ∧
      ∀ i, blk.bytes i = init i := by
  unfold allocChecked at halloc
  split at halloc
  · next hsz =>
    split at halloc
    · next hal =>
      split at halloc
      · next hbase =>
        simp only [Option.some.injEq] at halloc
        rcases halloc with ⟨rfl, rfl⟩
        have hblk := alloc_blocks_eq m sz al perm kind base init hsz hal hbase
        let blk : Block := ⟨sz, al, perm, kind, base, init, hsz, hal, hbase⟩
        refine ⟨blk, ?_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        simp [Mem.alloc, blk] at hblk ⊢
      · cases halloc
    · cases halloc
  · cases halloc

/-- Block metadata, excluding the byte function updated by a write. -/
def SameBlockMeta (a b : Block) : Prop :=
  b.size = a.size ∧ b.align = a.align ∧ b.perm = a.perm ∧
    b.kind = a.kind ∧ b.baseAddr = a.baseAddr

theorem SameBlockMeta.trans {a b c : Block} (hab : SameBlockMeta a b)
    (hbc : SameBlockMeta b c) : SameBlockMeta a c := by
  rcases hab with ⟨hsize1, halign1, hperm1, hkind1, hbase1⟩
  rcases hbc with ⟨hsize2, halign2, hperm2, hkind2, hbase2⟩
  exact ⟨hsize2.trans hsize1, halign2.trans halign1, hperm2.trans hperm1,
    hkind2.trans hkind1, hbase2.trans hbase1⟩

/-- Expose the allocation and initializer-write stages of a successful initialized global
allocation, together with the resolved declaration type. -/
theorem allocVarInit_writeInitVal {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl} {bid : BlockId}
    {ty : CTy} {iv : InitVal}
    (hin : d.init? = some iv)
    (h : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ∃ m1 m2 ns1,
      allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?)))
        (max 1 (alignofTy prog.tags (resolveDeclTy d.ty d.init?))) .rw .global (base idx)
        (fun _ => .byte 0) = some (bid, m1) ∧
      writeInitVal prog env m1 strBase bid 0 (resolveDeclTy d.ty d.init?) iv ns =
        some (m2, ns1) ∧ ty = resolveDeclTy d.ty d.init? ∧
      m'.blocks bid = if (resolveDeclTy d.ty d.init?).isReadOnly then
        (m2.blocks bid).map ({ · with perm := .ro }) else m2.blocks bid := by
  unfold allocVarInit at h
  simp only [bind, Option.bind] at h
  cases ha : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?)))
      (max 1 (alignofTy prog.tags (resolveDeclTy d.ty d.init?))) .rw .global (base idx)
      (fun _ => .byte 0) with
  | none => simp [ha] at h
  | some pair =>
      rcases pair with ⟨bid0, m1⟩
      simp only [ha] at h
      rw [hin] at h
      cases hw : writeInitVal prog env m1 strBase bid0 0
          (resolveDeclTy d.ty (some iv)) iv ns with
      | none => simp [hw] at h
      | some out =>
          rcases out with ⟨m2, ns1⟩
          simp only [hw, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, hmem, rfl⟩
          have hblock : m'.blocks bid0 = if (resolveDeclTy d.ty (some iv)).isReadOnly then
              (m2.blocks bid0).map ({ · with perm := .ro }) else m2.blocks bid0 := by
            rw [← hmem]
            by_cases hro : (resolveDeclTy d.ty (some iv)).isReadOnly = true
            · simp [hro]
            · simp [hro]
          exact ⟨m1, m2, ns1, rfl, by simpa [hin] using hw, by simp [hin],
            by simpa [hin] using hblock⟩

/-- A successful integer literal initializer is readable back with its signed C value. -/
theorem writeInitVal_int_literal_readback {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {b : BlockId} {blk : Block} {ns ns' : Nat}
    {ty : CTy} {k : IntKind} {v : Int}
    (hty : ty.unqual = .int k)
    (hblk : m.blocks b = some blk)
    (hwrite : writeInitVal prog env m strBase b 0 ty (.expr (.lit v k)) ns =
      some (m', ns')) :
    Sem.readVal prog.tags m' b 0 ty = some (.int k (BitVec.ofInt k.bits v)) := by
  have hnotStr : ∀ (s : String) (elem : CTy) (len : Option Nat),
      ty.unqual = .array elem len → CExpr.lit v k ≠ .strLit s := by
    intro s elem len harray
    rw [hty] at harray
    cases harray
  have hnotBytes : ∀ (bs : List UInt8) (elem : CTy) (len : Option Nat),
      ty.unqual = .array elem len → CExpr.lit v k ≠ .bytesLit bs := by
    intro bs elem len harray
    rw [hty] at harray
    cases harray
  rw [writeInitVal.eq_3 prog env m strBase b 0 ty ns (.lit v k) hnotStr hnotBytes] at hwrite
  simp only [evalConstExpr, bind, Option.bind] at hwrite
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
  rcases hwrite with ⟨mw, hwr, rfl, rfl⟩
  have hwr' : writeVal m b 0 (.int k) (.int k (BitVec.ofInt k.bits v)) = some mw := by
    unfold Sem.writeVal at hwr ⊢
    simp only [stripConst_isConst, stripConst_unqual, hty,
      CTy.intKind?, valAsInt?, bind, Option.bind, ofIntCast] at hwr ⊢
    exact hwr
  have hread := readVal_writeVal_same_int prog.tags hblk hwr'
  unfold Sem.readVal
  rw [hty]
  exact hread

/-- A typed integer write through a typedef is readable back at its declared C type, even when
the source integer value has a different width. -/
theorem readVal_writeVal_int_source {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {blk : Block} {ty : CTy} {k ks : IntKind} {src : Val} {iv : Int}
    (hty : ty.unqual = .int k)
    (hval : valAsInt? src = some (ks, iv))
    (htarget : valAsInt? (.int k (BitVec.ofInt k.bits iv)) = some (k, iv))
    (hb : m.blocks b = some blk)
    (hwr : writeVal m b off ty.stripConst src = some m') :
    readVal tags m' b off ty = some (.int k (BitVec.ofInt k.bits iv)) := by
  have hweq : writeVal m b off ty.stripConst src =
      writeVal m b off (.int k) (.int k (BitVec.ofInt k.bits iv)) := by
    unfold Sem.writeVal
    rw [stripConst_isConst, stripConst_unqual, hty]
    simp only [CTy.isConst, CTy.unqual, CTy.intKind?, hval, htarget, bind, Option.bind]
    rfl
  have hwr' : writeVal m b off (.int k) (.int k (BitVec.ofInt k.bits iv)) = some m' := by
    rw [← hweq]
    exact hwr
  have hread := readVal_writeVal_same_int tags hb hwr'
  have hreadeq : readVal tags m' b off ty = readVal tags m' b off (.int k) := by
    unfold Sem.readVal
    simp only [hty, CTy.unqual]
  rw [hreadeq]
  exact hread

/-- A typed read depends only on the addressed block, not on unrelated memory blocks. -/
theorem readVal_eq_of_block_eq {tags : TypeEnv} {m n : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} (h : m.blocks b = n.blocks b) :
    Sem.readVal tags m b off ty = Sem.readVal tags n b off ty := by
  unfold Sem.readVal
  simp [Mem.readBytes, h]

/-- A successful byte write changes only the bytes of its target block. -/
theorem writeBytes_preserves_metadata {m m' : Mem} {b : BlockId} {off : Int64}
    {bs : List MemByte} {blk : Block}
    (hblk : m.blocks b = some blk) (hwrite : m.writeBytes b off bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk' := by
  have h := writeBytes_blocks_eq hblk hwrite
  refine ⟨_, h, ?_⟩
  simp [SameBlockMeta]

/-- A successful typed write changes only the bytes of its target block. -/
theorem writeVal_preserves_metadata {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {blk : Block}
    (hblk : m.blocks b = some blk) (hwrite : writeVal m b off ty v = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk' := by
  obtain ⟨bs, hbytes, hblocks⟩ := writeVal_blocks_eq hblk hwrite
  refine ⟨_, hblocks, ?_⟩
  simp [SameBlockMeta]

/-- Recursive initializer writes preserve the target block's identity and allocation metadata. -/
theorem writeInitVal_preserves_metadata {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {b : BlockId} {off : Int64} {ty : CTy}
    {iv : InitVal} {ns ns' : Nat}
    (hwrite : writeInitVal prog env m strBase b off ty iv ns = some (m', ns')) :
    ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk' := by
  let P1 : Mem → Int64 → CTy → Nat → List InitVal → Nat → Prop := fun m off elem idx xs ns =>
    ∀ m' ns', writeInitList prog env m strBase b off elem idx xs ns = some (m', ns') →
      ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk'
  let P2 : Mem → Int64 → CTy → InitVal → Nat → Prop := fun m off ty iv ns =>
    ∀ m' ns', writeInitVal prog env m strBase b off ty iv ns = some (m', ns') →
      ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk'
  let P3 : Mem → Nat → Nat → List (String × CTy) → List InitVal → Nat → Nat → Prop :=
    fun m base offAcc flds xs ns bit =>
      ∀ m' ns', writeInitFields prog env m strBase b base offAcc flds xs ns bit =
        some (m', ns') → ∀ blk, m.blocks b = some blk →
          ∃ blk', m'.blocks b = some blk' ∧ SameBlockMeta blk blk'
  have hP : P2 m off ty iv ns := by
    apply writeInitVal.induct prog P1 P2 P3
    · intro m0 off0 ty0 ns0 s elem len hty out nsOut hw blk hblk
      rw [writeInitVal.eq_1 prog env m0 strBase b off0 ty0 ns0 s len elem hty] at hw
      replace hw := initWrite_of_withinBound hw
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hw
      rcases hw with ⟨mW, hwr, hout, _⟩
      have hmeta := writeBytes_preserves_metadata hblk hwr
      rcases hmeta with ⟨blk', hb', hsame⟩
      exact ⟨blk', hout ▸ hb', hsame⟩
    · intro m0 off0 ty0 ns0 bs elem len hty out nsOut hw blk hblk
      rw [writeInitVal.eq_2 prog env m0 strBase b off0 ty0 ns0 bs len elem hty] at hw
      replace hw := initWrite_of_withinBound hw
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hw
      rcases hw with ⟨mW, hwr, hout, _⟩
      have hmeta := writeBytes_preserves_metadata hblk hwr
      rcases hmeta with ⟨blk', hb', hsame⟩
      exact ⟨blk', hout ▸ hb', hsame⟩
    · intro m0 off0 ty0 ns0 e hnotStr hnotBytes out nsOut hw blk hblk
      rw [writeInitVal.eq_3 prog env m0 strBase b off0 ty0 ns0 e hnotStr hnotBytes] at hw
      simp only [bind, Option.bind] at hw
      split at hw
      · cases hw
      · next res heval =>
          rcases res with ⟨v, vty, m1, ns1⟩
          dsimp at hw
          have hblk1 := evalConstExpr_preserves_block heval hblk
          cases hval : writeVal m1 b off0 ty0.stripConst v with
          | none => simp [hval] at hw
          | some m2 =>
              simp [hval] at hw
              rcases hw with ⟨rfl, rfl⟩
              exact writeVal_preserves_metadata hblk1 hval
    · intro m0 off0 ty0 ns0 xs el len hty hrec out nsOut hw blk hblk
      rw [writeInitVal.eq_4 prog env m0 strBase b off0 ty0 ns0 xs el len hty] at hw
      replace hw := initWrite_of_withinBound hw
      exact hrec out nsOut hw blk hblk
    · intro m0 off0 ty0 ns0 xs flds hty hrec out nsOut hw blk hblk
      rw [writeInitVal.eq_5 prog env m0 strBase b off0 ty0 ns0 xs flds hty] at hw
      exact hrec out nsOut hw blk hblk
    · intro m0 off0 ty0 ns0 xs tag hty flds al hlook hfields out nsOut hw blk hblk
      rw [writeInitVal.eq_6 prog env m0 strBase b off0 ty0 ns0 xs tag hty] at hw
      rw [hlook] at hw
      exact hfields out nsOut hw blk hblk
    · intro m0 off0 ty0 ns0 xs tag hty hnot out nsOut hw blk hblk
      rw [writeInitVal.eq_6 prog env m0 strBase b off0 ty0 ns0 xs tag hty] at hw
      cases hlookup : prog.tags.lookup tag with
      | none => simp [hlookup] at hw
      | some defn => cases defn with
          | structDef flds al => exact False.elim (hnot flds al hlookup)
          | unionDef flds _ => simp [hlookup] at hw
          | enumDef vals => simp [hlookup] at hw
    · intro m0 off0 ty0 ns0 x tail fst fty rest hty hchild out nsOut hw blk hblk
      rw [writeInitVal.eq_7 prog env m0 strBase b off0 ty0 ns0 x tail fty fst rest hty] at hw
      exact hchild out nsOut hw blk hblk
    · intro m0 off0 ty0 ns0 flds hty out nsOut hw blk hblk
      rw [writeInitVal.eq_8 prog env m0 strBase b off0 ty0 ns0 flds hty] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨blk, hblk, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro m0 off0 ty0 ns0 x tail tag hty fst fty rest al hlook hchild out nsOut hw blk hblk
      rw [writeInitVal.eq_9 prog env m0 strBase b off0 ty0 ns0 x tail tag hty] at hw
      rw [hlook] at hw
      exact hchild out nsOut hw blk hblk
    · intro m0 off0 ty0 ns0 x tail tag hty hnot out nsOut hw blk hblk
      rw [writeInitVal.eq_9 prog env m0 strBase b off0 ty0 ns0 x tail tag hty] at hw
      cases hlookup : prog.tags.lookup tag with
      | none => simp [hlookup] at hw
      | some defn => cases defn with
          | unionDef flds al => cases flds with
              | nil => simp [hlookup] at hw
              | cons hd rest => rcases hd with ⟨fst, fty⟩; exact False.elim (hnot fst fty rest al hlookup)
          | structDef flds _ => simp [hlookup] at hw
          | enumDef vals => simp [hlookup] at hw
    · intro m0 off0 ty0 ns0 tag hty out nsOut hw blk hblk
      rw [writeInitVal.eq_10 prog env m0 strBase b off0 ty0 ns0 tag hty] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨blk, hblk, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro m0 off0 ty0 ns0 radix vals elem len hty k hk out nsOut hw blk hblk
      rw [writeInitVal.eq_11 prog env m0 strBase b off0 ty0 ns0 radix vals elem len hty] at hw
      rw [hk] at hw
      replace hw := initWrite_of_withinBound hw
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hw
      rcases hw with ⟨mW, hwr, hout, _⟩
      have hmeta := writeBytes_preserves_metadata hblk hwr
      rcases hmeta with ⟨blk', hb', hsame⟩
      exact ⟨blk', hout ▸ hb', hsame⟩
    · intro m0 off0 ty0 ns0 radix vals elem len hty hk out nsOut hw blk hblk
      rw [writeInitVal.eq_11 prog env m0 strBase b off0 ty0 ns0 radix vals elem len hty] at hw
      rw [hk] at hw
      cases hw
    · intro iv0 m0 off0 ty0 ns0 hnExpr hnStr hnBytes hnArr hnAnonStruct hnStruct hnAnonUnionHead hnAnonUnionEmpty hnUnionHead hnUnionEmpty hnIntSeq out nsOut hw blk hblk
      rw [writeInitVal.eq_12 prog env m0 strBase b off0 ty0 ns0 iv0 hnExpr hnStr hnBytes hnArr hnAnonStruct hnStruct hnAnonUnionHead hnAnonUnionEmpty hnUnionHead hnUnionEmpty hnIntSeq] at hw
      cases hw
    · intro m0 off0 elem idx ns out nsOut hw blk hblk
      rw [writeInitList.eq_1 prog env m0 strBase b off0 elem idx ns] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨blk, hblk, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro m0 off0 elem idx iv0 rest ns esz hchild htail out nsOut hw blk hblk
      rw [writeInitList.eq_2 prog env m0 strBase b off0 elem idx ns iv0 rest] at hw
      simp only [bind, Option.bind] at hw
      split at hw
      · cases hw
      · next pair hfirst =>
          rcases pair with ⟨m1, ns1⟩
          dsimp at hw
          obtain ⟨blk1, hb1, hmeta1⟩ := hchild m1 ns1 hfirst blk hblk
          obtain ⟨blk2, hb2, hmeta2⟩ := htail m1 ns1 out nsOut hw blk1 hb1
          exact ⟨blk2, hb2, hmeta1.trans hmeta2⟩
    · intro m0 base offAcc flds ns bit out nsOut hw blk hblk
      rw [writeInitFields.eq_1 prog env m0 strBase b base offAcc flds ns bit] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨blk, hblk, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro m0 base offAcc fields iv0 rest ns bit hchild htail out nsOut hw blk hblk
      rw [writeInitFields.eq_2 prog env m0 strBase b base offAcc fields ns bit iv0 rest] at hw
      simp only [bind, Option.bind] at hw
      split at hw
      · cases hw
      · next member hnext =>
          rcases member with ⟨off1, ty1, nextByte, nextBit, fieldsRest⟩
          dsimp at hw
          split at hw
          · cases hw
          · next pair hfirst =>
              rcases pair with ⟨m1, ns1⟩
              dsimp at hw
              obtain ⟨blk1, hb1, hmeta1⟩ := hchild off1 ty1 m1 ns1 hfirst blk hblk
              obtain ⟨blk2, hb2, hmeta2⟩ := htail nextByte nextBit fieldsRest m1 ns1 out nsOut hw blk1 hb1
              exact ⟨blk2, hb2, hmeta1.trans hmeta2⟩
  exact hP m' ns' hwrite


/-- Writing a NUL-terminated string initializer into a zero-filled exact-size array
produces a block whose bytes encode that string. -/
theorem writeInitVal_str_block {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {b : BlockId} {blk : Block} {s : String} {el : CTy}
    {ns ns' : Nat}
    (hblk : m.blocks b = some blk)
    (hsize : blk.size = s.utf8ByteSize + 1)
    (hzero : ∀ i, blk.bytes i = .byte 0)
    (hwrite : writeInitVal prog env m strBase b 0
      (.array el (some (s.utf8ByteSize + 1))) (.expr (.strLit s)) ns = some (m', ns')) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = s.utf8ByteSize + 1 ∧
      SameBlockMeta blk blk' ∧ ∀ i, blk'.bytes i = .byte ((s.toUTF8[i]?).getD 0) := by
  let bs := (List.range s.utf8ByteSize).map
    (fun i => MemByte.byte ((s.toUTF8[i]?).getD 0)) ++ [MemByte.byte 0]
  have hlen : bs.length = s.utf8ByteSize + 1 := by simp [bs]
  have hin : Mem.inBounds blk 0 bs.length = true := by
    simp [Mem.inBounds, hlen, hsize]
  have hwriteBytes : m.writeBytes b 0 bs = some m' := by
    have hty : (CTy.array el (some (s.utf8ByteSize + 1))).unqual =
        CTy.array el (some (s.utf8ByteSize + 1)) := rfl
    rw [writeInitVal.eq_1 prog env m strBase b 0
      (.array el (some (s.utf8ByteSize + 1))) ns s (some (s.utf8ByteSize + 1))
      el hty] at hwrite
    replace hwrite := initWrite_of_withinBound hwrite
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
    rcases hwrite with ⟨mW, hw, heq, hns⟩
    rcases heq with rfl
    rcases hns with rfl
    simpa [bs] using hw
  have hblk' := writeBytes_blocks_eq hblk hwriteBytes
  let outBlk : Block := { blk with bytes := fun i =>
    if i < bs.length then bs[i]?.getD .undef else blk.bytes i }
  have hblock : m'.blocks b = some outBlk := by
    rw [hblk']
    simp [outBlk, bs, Int64.toInt]
  refine ⟨outBlk, hblock, ?_, ?_, ?_⟩
  · simpa [outBlk] using hsize
  · simp [SameBlockMeta, outBlk]
  · intro i
    simp only [outBlk]
    by_cases hi : i < s.utf8ByteSize
    · have hi' : i < bs.length := by rw [hlen]; omega
      rw [ite_eq_left hi']
      change bs[i]?.getD .undef = MemByte.byte ((s.toUTF8[i]?).getD 0)
      simp [bs, hi, List.getElem?_append]
    · by_cases heq : i = s.utf8ByteSize
      · subst i
        have hlt : s.utf8ByteSize < bs.length := by rw [hlen]; omega
        rw [ite_eq_left hlt]
        change bs[s.utf8ByteSize]?.getD .undef = MemByte.byte ((s.toUTF8[s.utf8ByteSize]?).getD 0)
        simp [bs]
      · have hgt : s.utf8ByteSize < i := by omega
        have hnot : ¬ i < bs.length := by rw [hlen]; omega
        rw [ite_eq_right hnot]
        rw [hzero]
        have hnone : s.toUTF8[i]? = none := by
          apply (Array.getElem?_eq_none_iff).2
          change s.utf8ByteSize ≤ i
          omega
        change MemByte.byte 0 = MemByte.byte ((s.toUTF8[i]?).getD 0)
        rw [hnone]
        rfl

end C99.Proof
