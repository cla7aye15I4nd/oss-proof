import Libssh2.Proof.Layouts
import C99.Proof.GlobalBindings
import C99.Proof.InitNames
import VCGen.Call

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Libssh2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof Libssh2.Spec Libssh2.Version

abbrev strPtrTy := CTy.ptr (.const_ (.int .i8))

/-! ## 1. Reusable O(1) `initProg` Existence Helpers -/

private theorem int64_ofNat_toInt {n : Nat} (hlt : n < ptrDiffLimit) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have hlt' : n < 2 ^ 63 := hlt
  change (BitVec.ofInt 64 (n : Int)).toInt = (n : Int)
  rw [BitVec.toInt_ofInt]
  have hmod : (n : Int).bmod (2 ^ 64) = (n : Int) := by
    rw [Int.bmod_def]
    have h1 : (n : Int) % (2 ^ 64 : Nat) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split <;> omega
  exact hmod

private theorem isConst_stripConst_local (ty : CTy) : ty.stripConst.isConst = false := by
  match ty with
  | .const_ t => exact isConst_stripConst_local t
  | .typedef _ t => exact isConst_stripConst_local t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem cty_strip_unq (t : CTy) : t.stripConst.unqual = t.unqual := by
  match t with
  | .const_ u => exact cty_strip_unq u
  | .typedef _ u => exact cty_strip_unq u
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem sizeofAux_byte (tags : TypeEnv) (k : Nat) (u : CTy)
    (hu : u.unqual = .int .i8 ∨ u.unqual = .int .u8) :
    sizeofAux tags k u = 1 := by
  match u with
  | .const_ w => simp only [sizeofAux]; exact sizeofAux_byte tags k w hu
  | .typedef _ w => simp only [sizeofAux]; exact sizeofAux_byte tags k w hu
  | .int .i8 | .int .u8 => simp [IntKind.bytes, IntKind.bits]
  | .int .i16 | .int .u16 | .int .i32 | .int .u32 | .int .i64 | .int .u64
  | .void | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ | .bool | .flt _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at hu

private theorem alignofAux_byte (tags : TypeEnv) (k : Nat) (u : CTy)
    (hu : u.unqual = .int .i8 ∨ u.unqual = .int .u8) :
    alignofAux tags k u = 1 := by
  match u with
  | .const_ w => simp only [alignofAux]; exact alignofAux_byte tags k w hu
  | .typedef _ w => simp only [alignofAux]; exact alignofAux_byte tags k w hu
  | .int .i8 | .int .u8 => simp [IntKind.align, IntKind.bytes, IntKind.bits]
  | .int .i16 | .int .u16 | .int .i32 | .int .u32 | .int .i64 | .int .u64
  | .void | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ | .bool | .flt _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at hu

private theorem sizeofAux_arr (tags : TypeEnv) (k : Nat) (u el : CTy) (len : Nat)
    (hu : u.unqual = .array el (some len)) :
    sizeofAux tags k u = len * sizeofAux tags k el := by
  match u with
  | .const_ w => simp only [sizeofAux]; exact sizeofAux_arr tags k w el len hu
  | .typedef _ w => simp only [sizeofAux]; exact sizeofAux_arr tags k w el len hu
  | .array el' len' => simp [CTy.unqual] at hu; obtain ⟨rfl, rfl⟩ := hu; simp
  | .void | .int _ | .ptr _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ | .bool | .flt _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at hu

private theorem alignofAux_arr (tags : TypeEnv) (k : Nat) (u el : CTy) (len : Nat)
    (hu : u.unqual = .array el (some len)) :
    alignofAux tags k u = alignofAux tags k el := by
  match u with
  | .const_ w => simp only [alignofAux]; exact alignofAux_arr tags k w el len hu
  | .typedef _ w => simp only [alignofAux]; exact alignofAux_arr tags k w el len hu
  | .array el' len' => simp [CTy.unqual] at hu; obtain ⟨rfl, rfl⟩ := hu; simp
  | .void | .int _ | .ptr _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ | .bool | .flt _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at hu

private theorem resolveDeclTy_eq_of_not_incomplete (t : CTy) (iv : Option InitVal)
    (hne : ∀ el, t.unqual ≠ .array el none) : resolveDeclTy t iv = t := by
  match t with
  | .const_ w =>
    simp only [resolveDeclTy]; congr 1
    exact resolveDeclTy_eq_of_not_incomplete w iv (fun el h => hne el (by simpa [CTy.unqual] using h))
  | .array el none => exact absurd rfl (hne el)
  | .array _ (some _) | .void | .int _ | .ptr _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .typedef _ _ | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem writeBytes_alloc_some {m : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {hsz hal hba} {bs : List MemByte}
    (hrw : perm = .rw) (hle : bs.length ≤ sz) :
    ((m.alloc sz al perm kind ba init hsz hal hba).2.writeBytes
      (m.alloc sz al perm kind ba init hsz hal hba).1 0 bs).isSome = true := by
  subst hrw
  have h1 : (m.alloc sz al .rw kind ba init hsz hal hba).2.blocks
      (m.alloc sz al .rw kind ba init hsz hal hba).1 =
      some ⟨sz, al, .rw, kind, ba, init, hsz, hal, hba⟩ := by
    simp [Mem.alloc]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hin : Mem.inBounds ⟨sz, al, .rw, kind, ba, init, hsz, hal, hba⟩ 0 bs.length = true := by
    rw [inBounds_iff, h0]; exact ⟨by omega, by simpa using hle⟩
  unfold Mem.writeBytes
  split
  · next hblk => rw [h1] at hblk; cases hblk
  · next blk hblk =>
    rw [h1, Option.some.injEq] at hblk; subst hblk
    simp [hin]

private theorem writeBytes_at_some {m : Mem} {b : BlockId} {blk : Block} {off : Nat} {bs : List MemByte}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hle : off + bs.length ≤ blk.size) :
    ∃ m' blk', m.writeBytes b (Int64.ofInt (off : Int)) bs = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
  have hlt : off < ptrDiffLimit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off bs.length) hle) blk.sizeLt
  have hoff : (Int64.ofInt (off : Int)).toInt = (off : Int) := int64_ofNat_toInt hlt
  have hin : Mem.inBounds blk (Int64.ofInt (off : Int)) bs.length = true := by
    rw [inBounds_iff, hoff]; exact ⟨by omega, by simpa using hle⟩
  let base := (Int64.ofInt (off : Int)).toInt.toNat
  let blk' : Block := { blk with bytes := fun i =>
    if base ≤ i ∧ i < base + bs.length then bs[i - base]?.getD .undef else blk.bytes i }
  have hwr : m.writeBytes b (Int64.ofInt (off : Int)) bs =
      some { blocks := fun x => if x == b then some blk' else m.blocks x
             nextBlock := m.nextBlock
             fresh := fun x hx => by
               by_cases hxb : x == b
               · exfalso; have hxb' : x = b := beq_iff_eq.mp hxb; subst hxb'
                 have := m.fresh x hx; rw [hb] at this; cases this
               · simp [hxb, m.fresh x hx] } := by
    unfold Mem.writeBytes
    split
    · next hblk => rw [hb] at hblk; cases hblk
    · next blk0 hblk =>
      rw [hb, Option.some.injEq] at hblk; subst hblk
      simp only [hrw, hin, beq_self_eq_true, Bool.and_self, ↓reduceIte, blk', base]
  refine ⟨_, blk', hwr, by simp, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeVal_u8_int_some {m : Mem} {b : BlockId} {blk : Block} {off : Nat} {ty : CTy}
    {k' : IntKind} {bv : BitVec k'.bits}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hle : off + 1 ≤ blk.size)
    (hty : ty.stripConst.unqual = .int .u8) :
    ∃ m' blk', writeVal m b (Int64.ofInt (off : Int)) ty.stripConst (.int k' bv) = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
  have hlt : off < ptrDiffLimit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off 1) hle) blk.sizeLt
  have hoff : (Int64.ofInt (off : Int)).toInt = (off : Int) := int64_ofNat_toInt hlt
  have hal : Mem.isAligned blk (Int64.ofInt (off : Int)) IntKind.u8.align = true := by
    unfold Mem.isAligned; rw [hoff]; simp [IntKind.align, IntKind.bytes, IntKind.bits]
    omega
  let iv : Int := if k'.signed then bv.toInt else (bv.toNat : Int)
  obtain ⟨m', blk', hwr, hb', hsz, hal', hpm, hkd, hba⟩ :=
    writeBytes_at_some hb hrw (bs := Mem.encodeInt .u8 (BitVec.ofInt 8 iv))
      (by simpa [Mem.encodeInt, IntKind.bytes, IntKind.bits] using hle)
  refine ⟨m', blk', ?_, hb', hsz, hal', hpm, hkd, hba⟩
  unfold writeVal
  simp only [isConst_stripConst_local, Bool.not_false, guard_true, hb, hty, CTy.intKind?,
    CTy.unqual, hal, valAsInt?, bind, Option.bind]
  exact hwr

private theorem allocVarInit_some_of {prog : Prog} {env : Env} {m m1 m2 : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl} {bid : BlockId} {iv : InitVal}
    (halloc : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?)))
      (max 1 (alignofTy prog.tags (resolveDeclTy d.ty d.init?))) .rw .global (base idx) (fun _ => .byte 0) = some (bid, m1))
    (hinit : d.init? = some iv)
    (hwrite : writeInitVal prog env m1 strBase bid 0 (resolveDeclTy d.ty d.init?) iv ns = some (m2, ns')) :
    ∃ bid' ty m' ns'', allocVarInit prog env m base strBase idx ns d = some (bid', ty, m', ns'') := by
  unfold allocVarInit
  dsimp only
  generalize resolveDeclTy d.ty d.init? = ty at halloc hwrite ⊢
  rw [halloc, hinit]
  simp only [bind, Option.bind, hwrite]
  exact ⟨_, _, _, _, rfl⟩

private theorem allocVarInit_intSeq_some {prog : Prog} {env : Env} {m : Mem}
    {strBase : Nat → UInt64} {idx ns : Nat} {d : VarDecl} {rad : LitRadix} {vals : Array Int}
    {el : CTy} {len : Option Nat} {k : IntKind}
    (hinit : d.init? = some (.intSeq rad vals))
    (harr : (resolveDeclTy d.ty d.init?).unqual = .array el len)
    (hk : (resolveDeclTy d.ty d.init?).arrayLeafIntKind? = some k)
    (hsz_lt : max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?)) < ptrDiffLimit)
    (hal_dvd : (4096 : Nat) % max 1 (alignofTy prog.tags (resolveDeclTy d.ty d.init?)) = 0)
    (hfit : vals.size * k.bytes ≤ max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?))) :
    ∃ bid ty m' ns', allocVarInit prog env m (fun _ => 4096) strBase idx ns d = some (bid, ty, m', ns') := by
  let ty := resolveDeclTy d.ty d.init?
  let sz := max 1 (sizeofTy prog.tags ty)
  let al := max 1 (alignofTy prog.tags ty)
  have hal_pos : 0 < al := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
  have hba : (4096 : UInt64).toNat % al = 0 := hal_dvd
  have hsz_lt' : sz < ptrDiffLimit := hsz_lt
  have halloc : allocChecked m sz al .rw .global 4096 (fun _ => .byte 0) =
      some (m.alloc sz al .rw .global 4096 (fun _ => .byte 0) hsz_lt' hal_pos hba) := by
    simp only [allocChecked, hsz_lt', hal_pos, hba, ↓reduceDIte]
  have hlen : (vals.toList.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)).length = vals.size * k.bytes := by
    have hflat : ∀ (xs : List Int), (xs.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)).length = xs.length * k.bytes := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
        have hel : (Mem.encodeInt k (BitVec.ofInt k.bits x)).length = k.bytes := by simp [Mem.encodeInt]
        simp [List.flatMap_cons, hel, ih, Nat.succ_mul, Nat.add_comm]
    simpa [Array.length_toList] using hflat vals.toList
  have hle_sz : (vals.toList.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)).length ≤ sz := by
    rw [hlen]; exact hfit
  have hwr : ((m.alloc sz al .rw .global 4096 (fun _ => .byte 0) hsz_lt' hal_pos hba).2.writeBytes
      (m.alloc sz al .rw .global 4096 (fun _ => .byte 0) hsz_lt' hal_pos hba).1 0
      (vals.toList.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v))).isSome = true :=
    writeBytes_alloc_some rfl hle_sz
  rcases Option.isSome_iff_exists.mp hwr with ⟨m2, hm2⟩
  have hwv : writeInitVal prog env (m.alloc sz al .rw .global 4096 (fun _ => .byte 0) hsz_lt' hal_pos hba).2
      strBase (m.alloc sz al .rw .global 4096 (fun _ => .byte 0) hsz_lt' hal_pos hba).1 0 ty
      (.intSeq rad vals) ns = some (m2, ns) := by
    unfold writeInitVal
    have harr' : ty.unqual = .array el len := harr
    have hk' : ty.arrayLeafIntKind? = some k := hk
    simp only [harr', hk', hm2, Option.map_some]
  exact allocVarInit_some_of halloc hinit hwv

private theorem allocVarInit_strLitArr_some {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {d : VarDecl} {s : String}
    {el : CTy} {len : Option Nat}
    (hinit : d.init? = some (.expr (.strLit s)))
    (harr : (resolveDeclTy d.ty d.init?).unqual = .array el len)
    (hsz_lt : max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?)) < ptrDiffLimit)
    (hal_dvd : (base idx).toNat % max 1 (alignofTy prog.tags (resolveDeclTy d.ty d.init?)) = 0)
    (hfit : s.utf8ByteSize + 1 ≤ max 1 (sizeofTy prog.tags (resolveDeclTy d.ty d.init?))) :
    ∃ bid ty m' ns', allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns') := by
  let ty := resolveDeclTy d.ty d.init?
  let sz := max 1 (sizeofTy prog.tags ty)
  let al := max 1 (alignofTy prog.tags ty)
  have hal_pos : 0 < al := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
  have hsz_lt' : sz < ptrDiffLimit := hsz_lt
  have hal_dvd' : (base idx).toNat % al = 0 := hal_dvd
  have halloc : allocChecked m sz al .rw .global (base idx) (fun _ => .byte 0) =
      some (m.alloc sz al .rw .global (base idx) (fun _ => .byte 0) hsz_lt' hal_pos hal_dvd') := by
    simp only [allocChecked, hsz_lt', hal_pos, hal_dvd', ↓reduceDIte]
  have hwr : ((m.alloc sz al .rw .global (base idx) (fun _ => .byte 0) hsz_lt' hal_pos hal_dvd').2.writeBytes
      (m.alloc sz al .rw .global (base idx) (fun _ => .byte 0) hsz_lt' hal_pos hal_dvd').1 0
      ((List.range s.utf8ByteSize).map (fun i => MemByte.byte ((s.toUTF8[i]?).getD 0)) ++ [.byte 0])).isSome = true :=
    writeBytes_alloc_some rfl (by simp; exact hfit)
  rcases Option.isSome_iff_exists.mp hwr with ⟨m2, hm2⟩
  have hwv : writeInitVal prog env (m.alloc sz al .rw .global (base idx) (fun _ => .byte 0) hsz_lt' hal_pos hal_dvd').2
      strBase (m.alloc sz al .rw .global (base idx) (fun _ => .byte 0) hsz_lt' hal_pos hal_dvd').1 0 ty
      (.expr (.strLit s)) ns = some (m2, ns) := by
    unfold writeInitVal
    have harr' : ty.unqual = .array el len := harr
    simp only [harr', hm2, Option.map_some]
  exact allocVarInit_some_of halloc hinit hwv

private def isIntLitInit : InitVal → Bool
  | .expr (.lit _ _ _ _ _) => true
  | _ => false

private theorem writeInitList_u8_lits_some {prog : Prog} {env : Env} {strBase : Nat → UInt64}
    {b : BlockId} {el : CTy}
    (hel_u8 : el.stripConst.unqual = .int .u8)
    (hel_sz : sizeofTy prog.tags el = 1) :
    ∀ (xs : List InitVal) (idx ns : Nat) (m : Mem) (blk : Block),
      m.blocks b = some blk → blk.perm = .rw → idx + xs.length ≤ blk.size →
      xs.all isIntLitInit = true →
      ∃ m' ns', writeInitList prog env m strBase b 0 el idx xs ns = some (m', ns')
  | [], _, ns, m, _, _, _, _, _ => ⟨m, ns, rfl⟩
  | x :: xs, idx, ns, m, blk, hb, hrw, hle, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases x with
    | expr e =>
      cases e with
      | lit v k r suf u =>
        have hoff0 : (0 : Int64).toInt + ↑idx * ↑(sizeofTy prog.tags el) = (idx : Int) := by
          rw [hel_sz]; change (0 : Int) + ↑idx * (1 : Nat) = (idx : Int); omega
        obtain ⟨m1, blk1, hwr, hb1, hsz1, _, hrw1, _, _⟩ :=
          writeVal_u8_int_some hb hrw (off := idx) (k' := k) (bv := BitVec.ofInt k.bits v)
            (by simp at hle; omega) hel_u8
        have hwv : writeInitVal prog env m strBase b (Int64.ofInt ((0 : Int64).toInt + ↑idx * ↑(sizeofTy prog.tags el))) el (.expr (.lit v k r suf u)) ns = some (m1, ns) := by
          unfold writeInitVal
          simp only [evalConstExpr, ofIntCast, bind, Option.bind, hoff0, hwr, Option.map_some]
        obtain ⟨m2, ns2, hrec⟩ :=
          writeInitList_u8_lits_some hel_u8 hel_sz xs (idx + 1) ns m1 blk1 hb1 (by rw [hrw1]; exact hrw)
            (by rw [hsz1]; simp at hle; omega) hall.2
        refine ⟨m2, ns2, ?_⟩
        rw [writeInitList]; simp only [hwv, bind, Option.bind]; exact hrec
      | _ => simp [isIntLitInit] at hall
    | _ => simp [isIntLitInit] at hall

/-- Decidable fast checker for simple static locals (`const unsigned char[n] = {lits}`,
`const char[n] = "..."`, or `const unsigned char c = lit`). -/
private def simpleStaticDeclOk (d : VarDecl) : Bool :=
  match d.ty.unqual, d.init? with
  | .int .u8, some (.expr (.lit _ _ _ _ _)) => true
  | .array el (some n), some (.expr (.strLit s)) =>
      match el.unqual with
      | .int .i8 | .int .u8 => decide (s.utf8ByteSize + 1 ≤ n ∧ n < 100000)
      | _ => false
  | .array el (some n), some (.list xs) =>
      match el.unqual with
      | .int .u8 => decide (xs.length ≤ n ∧ n < 100000) && xs.all isIntLitInit
      | _ => false
  | _, _ => false

private theorem simpleStaticDeclOk_sound {prog : Prog} {env : Env} {m : Mem}
    {strBase : Nat → UInt64} {idx ns : Nat} {d : VarDecl}
    (hok : simpleStaticDeclOk d = true) :
    ∃ bid ty m' ns', allocVarInit prog env m (fun _ => 8192) strBase idx ns d = some (bid, ty, m', ns') := by
  unfold simpleStaticDeclOk at hok
  split at hok
  · -- u8 = lit
    next v k r suf u hu hi =>
    have hres : resolveDeclTy d.ty d.init? = d.ty :=
      resolveDeclTy_eq_of_not_incomplete d.ty d.init? (fun _ h => by rw [hu] at h; cases h)
    have hsz1 : sizeofTy prog.tags d.ty = 1 := sizeofAux_byte prog.tags (prog.tags.length + 1) d.ty (Or.inr hu)
    have hal1 : alignofTy prog.tags d.ty = 1 := alignofAux_byte prog.tags (prog.tags.length + 1) d.ty (Or.inr hu)
    unfold allocVarInit
    dsimp only
    rw [hres, hsz1, hal1, hi]
    have h1lt : 1 < ptrDiffLimit := by decide
    let p1 := m.alloc 1 1 .rw .global 8192 (fun _ => .byte 0) h1lt (by decide) (by decide)
    have halloc : allocChecked m (max 1 1) (max 1 1) .rw .global 8192 (fun _ => .byte 0) = some p1 := by
      unfold allocChecked; simp [p1, h1lt]
    simp only [halloc, bind, Option.bind]
    have hb : p1.2.blocks p1.1 =
        some ⟨1, 1, .rw, .global, 8192, (fun _ => .byte 0), h1lt, by decide, by decide⟩ := by
      simp [p1, Mem.alloc]
    obtain ⟨m1, _, hwr, _⟩ := writeVal_u8_int_some hb rfl (off := 0) (k' := k) (bv := BitVec.ofInt k.bits v)
      (Nat.le_refl 1) (by rw [cty_strip_unq, hu])
    have hwv : writeInitVal prog env p1.2 strBase p1.1 0 d.ty (.expr (.lit v k r suf u)) ns = some (m1, ns) := by
      unfold writeInitVal
      simp only [evalConstExpr, ofIntCast, bind, Option.bind]
      change (writeVal p1.2 p1.1 (Int64.ofInt (0 : Nat)) d.ty.stripConst (.int k (BitVec.ofInt k.bits v))).map (·, ns) = _
      rw [hwr]; rfl
    rw [hwv]; exact ⟨_, _, _, _, rfl⟩
  · -- array (some n) of i8/u8 = strLit
    next el n s hu hi =>
    have hel : el.unqual = .int .i8 ∨ el.unqual = .int .u8 := by
      split at hok
      · exact Or.inl (by assumption)
      · exact Or.inr (by assumption)
      · cases hok
    have hcond : s.utf8ByteSize + 1 ≤ n ∧ n < 100000 := by
      split at hok <;> first | exact of_decide_eq_true hok | cases hok
    have hres : resolveDeclTy d.ty d.init? = d.ty :=
      resolveDeclTy_eq_of_not_incomplete d.ty d.init? (fun _ h => by rw [hu] at h; cases h)
    have hsz_el : sizeofTy prog.tags el = 1 := sizeofAux_byte prog.tags (prog.tags.length + 1) el hel
    have hal_el : alignofTy prog.tags el = 1 := alignofAux_byte prog.tags (prog.tags.length + 1) el hel
    have hsz_t : sizeofTy prog.tags d.ty = n * sizeofTy prog.tags el := sizeofAux_arr prog.tags (prog.tags.length + 1) d.ty el n hu
    have hal_t : alignofTy prog.tags d.ty = alignofTy prog.tags el := alignofAux_arr prog.tags (prog.tags.length + 1) d.ty el n hu
    have hsz : sizeofTy prog.tags d.ty = n := by rw [hsz_t, hsz_el, Nat.mul_one]
    have hal : alignofTy prog.tags d.ty = 1 := by rw [hal_t, hal_el]
    have hsz_lt : max 1 n < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : max 1 n ≤ 100000) (by decide)
    exact allocVarInit_strLitArr_some hi (by rw [hres]; exact hu)
      (by rw [hres, hsz]; exact hsz_lt)
      (by rw [hres, hal]; decide)
      (by rw [hres, hsz]; omega)
  · -- array (some n) of u8 = list lits
    next el n xs hu hi =>
    cases helu : el.unqual with
    | «int» k =>
      cases k with
      | u8 =>
        simp only [helu, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hlen, hnlt⟩, hall⟩ := hok
        have hres : resolveDeclTy d.ty d.init? = d.ty :=
          resolveDeclTy_eq_of_not_incomplete d.ty d.init? (fun _ h => by rw [hu] at h; cases h)
        have hsz_el : sizeofTy prog.tags el = 1 := sizeofAux_byte prog.tags (prog.tags.length + 1) el (Or.inr helu)
        have hal_el : alignofTy prog.tags el = 1 := alignofAux_byte prog.tags (prog.tags.length + 1) el (Or.inr helu)
        have hsz_t : sizeofTy prog.tags d.ty = n * sizeofTy prog.tags el := sizeofAux_arr prog.tags (prog.tags.length + 1) d.ty el n hu
        have hal_t : alignofTy prog.tags d.ty = alignofTy prog.tags el := alignofAux_arr prog.tags (prog.tags.length + 1) d.ty el n hu
        have hsz : sizeofTy prog.tags d.ty = n := by rw [hsz_t, hsz_el, Nat.mul_one]
        have hal : alignofTy prog.tags d.ty = 1 := by rw [hal_t, hal_el]
        have hsz_lt : max 1 n < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega : max 1 n ≤ 100000) (by decide)
        unfold allocVarInit
        dsimp only
        rw [hres, hsz, hal, hi]
        let pn := m.alloc (max 1 n) 1 .rw .global 8192 (fun _ => .byte 0) hsz_lt (by decide) (by decide)
        have halloc : allocChecked m (max 1 n) (max 1 1) .rw .global 8192 (fun _ => .byte 0) = some pn := by
          unfold allocChecked; simp [pn, hsz_lt]
        simp only [halloc, bind, Option.bind]
        have hb : pn.2.blocks pn.1 =
            some ⟨max 1 n, 1, .rw, .global, 8192, (fun _ => .byte 0), hsz_lt, by decide, by decide⟩ := by
          simp [pn, Mem.alloc]
        have hle_blk : 0 + xs.length ≤ max 1 n := by omega
        obtain ⟨m2, ns2, hwl⟩ := writeInitList_u8_lits_some (prog := prog) (env := env) (strBase := strBase)
          (by rw [cty_strip_unq, helu]) hsz_el xs 0 ns pn.2 _ hb rfl hle_blk hall
        have hwv : writeInitVal prog env pn.2 strBase pn.1 0 d.ty (.list xs) ns = some (m2, ns2) := by
          unfold writeInitVal; simp only [hu]; exact hwl
        rw [hwv]; exact ⟨_, _, _, _, rfl⟩
      | _ => simp [helu] at hok
    | _ => simp [helu] at hok
  · cases hok

private theorem foldlM_statics_some {prog : Prog} {gEnv : Env} {strBase : Nat → UInt64} :
    ∀ (ds : List VarDecl) (sE : Env) (m : Mem) (idx ns : Nat),
      ds.all simpleStaticDeclOk = true →
      ∃ sE' m' idx' ns',
        ds.foldlM (fun (sE, mA, iA, nA) d => do
          let (bid, ty, mB, nB) ← allocVarInit prog gEnv mA (fun _ => 8192) strBase iA nA d
          return ((d.name, bid, ty) :: sE, mB, iA + 1, nB)) (sE, m, idx, ns) = some (sE', m', idx', ns')
  | [], sE, m, idx, ns, _ => ⟨sE, m, idx, ns, rfl⟩
  | d :: ds, sE, m, idx, ns, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨bid, ty, m1, ns1, ha⟩ := simpleStaticDeclOk_sound (prog := prog) (env := gEnv) (m := m) (strBase := strBase) (idx := idx) (ns := ns) hall.1
    obtain ⟨sE', m', idx', ns', hr⟩ := foldlM_statics_some ds ((d.name, bid, ty) :: sE) m1 (idx + 1) ns1 hall.2
    refine ⟨sE', m', idx', ns', ?_⟩
    simp only [List.foldlM_cons, ha, bind, Option.bind, pure, Pure.pure]
    exact hr

private theorem initStatics_some_of_ok {prog : Prog} {gEnv : Env} {strBase : Nat → UInt64} :
    ∀ (fns : List FnDef) (idx ns : Nat) (m : Mem) (acc : List (String × Env)),
      fns.all (fun f => (collectFnStatics f.body).all simpleStaticDeclOk) = true →
      ∃ acc' m', initProg.initStatics (fun _ => 8192) strBase prog gEnv idx ns m acc fns = some (acc', m')
  | [], _, _, m, acc, _ => ⟨acc, m, rfl⟩
  | f :: fs, idx, ns, m, acc, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨sE, m1, idx1, ns1, hf⟩ := foldlM_statics_some (prog := prog) (gEnv := gEnv) (strBase := strBase)
      (collectFnStatics f.body) [] m idx ns hall.1
    obtain ⟨acc', m', hr⟩ := initStatics_some_of_ok (prog := prog) (gEnv := gEnv) (strBase := strBase)
      fs idx1 ns1 m1 ((f.name, sE) :: acc) hall.2
    refine ⟨acc', m', ?_⟩
    unfold initProg.initStatics
    dsimp only
    rw [hf]
    exact hr

/-! ## 2. `init_exists` for All 10 Contracted TUs -/

private def tuStaticsOk (tu : TU) : Bool :=
  (tu.items.filterMap fun | .fnDef f => some f | _ => none).all
    (fun f => (collectFnStatics f.body).all simpleStaticDeclOk)

private theorem fnStatics_all_ok_of_tus :
    ∀ tus : List TU, tus.all tuStaticsOk = true →
      ((tus.flatMap (fun (t : TU) => t.items)).filterMap fun | .fnDef f => some f | _ => none).all
        (fun f => (collectFnStatics f.body).all simpleStaticDeclOk) = true
  | [], _ => rfl
  | tu :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, List.filterMap_append, List.all_append, Bool.and_eq_true]
    exact ⟨h.1, fnStatics_all_ok_of_tus rest h.2⟩

private theorem statics_ok_versionABI : tuStaticsOk Version.versionABI = true := by cbv
private theorem statics_ok_versionTU : tuStaticsOk Version.versionTU = true := by cbv
private theorem statics_ok_session : tuStaticsOk Session.sourceTU = true := by cbv
private theorem statics_ok_keepalive : tuStaticsOk Keepalive.sourceTU = true := by cbv
private theorem statics_ok_misc : tuStaticsOk Misc.sourceTU = true := by cbv
private theorem statics_ok_channel : tuStaticsOk Channel.sourceTU = true := by cbv
private theorem statics_ok_sftp : tuStaticsOk Sftp.sourceTU = true := by cbv
private theorem statics_ok_userauth : tuStaticsOk Userauth.sourceTU = true := by cbv
private theorem statics_ok_agent : tuStaticsOk Agent.sourceTU = true := by cbv
private theorem statics_ok_openssl : tuStaticsOk Openssl.sourceTU = true := by cbv

private theorem fnStatics_all_ok :
    ((Libssh2.contractedFiles.flatMap (fun (t : TU) => t.items)).filterMap fun | .fnDef f => some f | _ => none).all
      (fun f => (collectFnStatics f.body).all simpleStaticDeclOk) = true := by
  apply fnStatics_all_ok_of_tus
  simp only [Libssh2.contractedFiles, List.all_cons, List.all_nil, Bool.and_true,
    statics_ok_versionABI, statics_ok_versionTU, statics_ok_session, statics_ok_keepalive,
    statics_ok_misc, statics_ok_channel, statics_ok_sftp, statics_ok_userauth,
    statics_ok_agent, statics_ok_openssl]

private theorem baseProg_globals_eq :
    baseProg.globals =
      [(.static_, Version.versionTU_global_ssh2_build_options),
       (.static_, Misc.sourceTU_global_ssh2_base64_reverse_table),
       (.static_, Misc.sourceTU_global_table64),
       (.static_, Agent.sourceTU_global_agent_ops_unix),
       (.static_, Agent.sourceTU_global_agent_supported_backends)] := by
  cbv

private theorem version_glob_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy versionTU_global_ssh2_build_options.ty
        versionTU_global_ssh2_build_options.init?)) = 8 := by cbv
private theorem version_glob_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy versionTU_global_ssh2_build_options.ty
        versionTU_global_ssh2_build_options.init?)) = 8 := by cbv
private theorem b64_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy Misc.sourceTU_global_ssh2_base64_reverse_table.ty
        Misc.sourceTU_global_ssh2_base64_reverse_table.init?)) = 512 := by cbv
private theorem b64_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy Misc.sourceTU_global_ssh2_base64_reverse_table.ty
        Misc.sourceTU_global_ssh2_base64_reverse_table.init?)) = 2 := by cbv
private theorem tbl64_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy Misc.sourceTU_global_table64.ty
        Misc.sourceTU_global_table64.init?)) = 65 := by cbv
private theorem tbl64_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy Misc.sourceTU_global_table64.ty
        Misc.sourceTU_global_table64.init?)) = 1 := by cbv
private theorem agent_ops_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy Agent.sourceTU_global_agent_ops_unix.ty
        Agent.sourceTU_global_agent_ops_unix.init?)) = 24 := by cbv
private theorem agent_ops_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy Agent.sourceTU_global_agent_ops_unix.ty
        Agent.sourceTU_global_agent_ops_unix.init?)) = 8 := by cbv
private theorem agent_backends_size :
    max 1 (sizeofTy baseProg.tags
      (resolveDeclTy Agent.sourceTU_global_agent_supported_backends.ty
        Agent.sourceTU_global_agent_supported_backends.init?)) = 32 := by cbv
private theorem agent_backends_align :
    max 1 (alignofTy baseProg.tags
      (resolveDeclTy Agent.sourceTU_global_agent_supported_backends.ty
        Agent.sourceTU_global_agent_supported_backends.init?)) = 8 := by cbv

private theorem agent_ops_tag :
    baseProg.tags.lookup "agent_ops" = some (.structDef
      [("connect_it", .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT"))] false),
       ("transact", .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT")), .ptr (.structTy "agent_transaction_ctx")] false),
       ("disconnect", .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT"))] false)] 1) := by cbv

private theorem agent_anon_tag :
    baseProg.tags.lookup "c2lean_anon_1" = some (.structDef
      [("name", .ptr (.const_ (.int .i8))),
       ("ops", .ptr (.structTy "agent_ops"))] 1) := by cbv

private theorem agent_ops_proto1 : (baseProg.fnProtos "agent_connect_unix").isSome = true := by cbv
private theorem agent_ops_proto2 : (baseProg.fnProtos "agent_transact_unix").isSome = true := by cbv
private theorem agent_ops_proto3 : (baseProg.fnProtos "agent_disconnect_unix").isSome = true := by cbv
private theorem agent_ops_enum1 : enumConst? baseProg.tags "agent_connect_unix" = none := by cbv
private theorem agent_ops_enum2 : enumConst? baseProg.tags "agent_transact_unix" = none := by cbv
private theorem agent_ops_enum3 : enumConst? baseProg.tags "agent_disconnect_unix" = none := by cbv

private theorem writeVal_fnPtr_some {m : Mem} {b : BlockId} {blk : Block} {off : Nat} {ty : CTy}
    {r : CTy} {ps : List CTy} {va : Bool} {sym : SymId}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hle : off + 8 ≤ blk.size)
    (hal : (blk.baseAddr.toNat + off) % 8 = 0)
    (hty : ty.stripConst.unqual = .fnPtr r ps va) :
    ∃ m' blk', writeVal m b (Int64.ofInt (off : Int)) ty.stripConst (.fnPtr sym) = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
  have hlt : off < ptrDiffLimit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off 8) hle) blk.sizeLt
  have hoff : (Int64.ofInt (off : Int)).toInt = (off : Int) := int64_ofNat_toInt hlt
  have hal' : Mem.isAligned blk (Int64.ofInt (off : Int)) 8 = true := by
    unfold Mem.isAligned; rw [hoff]; simp [hal]
  obtain ⟨m', blk', hwr, hb', hsz, hal2, hpm, hkd, hba⟩ :=
    writeBytes_at_some hb hrw (bs := Mem.encodeFnPtr sym) (by simpa [Mem.encodeFnPtr] using hle)
  refine ⟨m', blk', ?_, hb', hsz, hal2, hpm, hkd, hba⟩
  unfold writeVal
  simp only [isConst_stripConst_local, Bool.not_false, guard_true, hb, hty, hal', bind, Option.bind]
  exact hwr

private theorem writeVal_ptr_some {m : Mem} {b : BlockId} {blk : Block} {off : Nat} {ty el : CTy}
    {v : Val} (hv : v = .null ∨ ∃ pb po, v = .ptr pb po)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hle : off + 8 ≤ blk.size)
    (hal : (blk.baseAddr.toNat + off) % 8 = 0)
    (hty : ty.stripConst.unqual = .ptr el) :
    ∃ m' blk', writeVal m b (Int64.ofInt (off : Int)) ty.stripConst v = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
  have hlt : off < ptrDiffLimit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off 8) hle) blk.sizeLt
  have hoff : (Int64.ofInt (off : Int)).toInt = (off : Int) := int64_ofNat_toInt hlt
  have hal' : Mem.isAligned blk (Int64.ofInt (off : Int)) 8 = true := by
    unfold Mem.isAligned; rw [hoff]; simp [hal]
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · obtain ⟨m', blk', hwr, hb', hsz, hal2, hpm, hkd, hba⟩ :=
      writeBytes_at_some hb hrw (bs := Mem.encodeNull) (by simpa [Mem.encodeNull] using hle)
    refine ⟨m', blk', ?_, hb', hsz, hal2, hpm, hkd, hba⟩
    unfold writeVal
    simp only [isConst_stripConst_local, Bool.not_false, guard_true, hb, hty, hal', bind, Option.bind]
    exact hwr
  · obtain ⟨m', blk', hwr, hb', hsz, hal2, hpm, hkd, hba⟩ :=
      writeBytes_at_some hb hrw (bs := Mem.encodePtr pb po) (by simpa [Mem.encodePtr] using hle)
    refine ⟨m', blk', ?_, hb', hsz, hal2, hpm, hkd, hba⟩
    unfold writeVal
    simp only [isConst_stripConst_local, Bool.not_false, guard_true, hb, hty, hal', bind, Option.bind]
    exact hwr

private theorem alloc_agent_ops_some {env : Env} {m : Mem} {ns : Nat}
    (h1 : env.lookup "agent_connect_unix" = none)
    (h2 : env.lookup "agent_transact_unix" = none)
    (h3 : env.lookup "agent_disconnect_unix" = none) :
    ∃ bid ty m' ns', allocVarInit baseProg env m (fun _ => 4096) (fun _ => 12288) 3 ns
      Agent.sourceTU_global_agent_ops_unix = some (bid, ty, m', ns') := by
  have h24 : 24 < ptrDiffLimit := by decide
  let p := m.alloc 24 8 .rw .global 4096 (fun _ => .byte 0) h24 (by decide) (by decide)
  have halloc : allocChecked m (max 1 (sizeofTy baseProg.tags (resolveDeclTy Agent.sourceTU_global_agent_ops_unix.ty Agent.sourceTU_global_agent_ops_unix.init?)))
      (max 1 (alignofTy baseProg.tags (resolveDeclTy Agent.sourceTU_global_agent_ops_unix.ty Agent.sourceTU_global_agent_ops_unix.init?)))
      .rw .global 4096 (fun _ => .byte 0) = some p := by
    rw [agent_ops_size, agent_ops_align]; unfold allocChecked; simp [p, h24]
  have hb0 : p.2.blocks p.1 = some ⟨24, 8, .rw, .global, 4096, (fun _ => .byte 0), h24, by decide, by decide⟩ := by
    simp [p, Mem.alloc]
  rcases Option.isSome_iff_exists.mp agent_ops_proto1 with ⟨⟨r1, ps1, v1⟩, hp1⟩
  rcases Option.isSome_iff_exists.mp agent_ops_proto2 with ⟨⟨r2, ps2, v2⟩, hp2⟩
  rcases Option.isSome_iff_exists.mp agent_ops_proto3 with ⟨⟨r3, ps3, v3⟩, hp3⟩
  obtain ⟨m1, blk1, hw1, hb1, hsz1, _, hrw1, _, hba1⟩ :=
    writeVal_fnPtr_some hb0 rfl (off := 0) (ty := .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT"))] false)
      (sym := "agent_connect_unix") (by change 0 + 8 ≤ 24; omega) (by change (4096 + 0) % 8 = 0; decide) rfl
  obtain ⟨m2, blk2, hw2, hb2, hsz2, _, hrw2, _, hba2⟩ :=
    writeVal_fnPtr_some hb1 (by rw [hrw1]) (off := 8)
      (ty := .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT")), .ptr (.structTy "agent_transaction_ctx")] false)
      (sym := "agent_transact_unix") (by rw [hsz1]; change 8 + 8 ≤ 24; omega) (by rw [hba1]; change (4096 + 8) % 8 = 0; decide) rfl
  obtain ⟨m3, blk3, hw3, _, _, _, _, _, _⟩ :=
    writeVal_fnPtr_some hb2 (by rw [hrw2, hrw1]) (off := 16)
      (ty := .fnPtr (.int .i32) [.ptr (.typedef "LIBSSH2_AGENT" (.structTy "_LIBSSH2_AGENT"))] false)
      (sym := "agent_disconnect_unix") (by rw [hsz2, hsz1]; change 16 + 8 ≤ 24; omega) (by rw [hba2, hba1]; change (4096 + 16) % 8 = 0; decide) rfl
  have hwf : writeInitVal baseProg env p.2 (fun _ => 12288) p.1 0
      (resolveDeclTy Agent.sourceTU_global_agent_ops_unix.ty Agent.sourceTU_global_agent_ops_unix.init?)
      (.list [.expr (.var "agent_connect_unix"), .expr (.var "agent_transact_unix"), .expr (.var "agent_disconnect_unix")]) ns =
      some (m3, ns) := by
    unfold writeInitVal
    change (match baseProg.tags.lookup "agent_ops" with | some (.structDef flds _) => _ | _ => none) = _
    rw [agent_ops_tag]
    dsimp only
    rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
    unfold writeInitVal; simp only [evalConstExpr, h1, agent_ops_enum1, hp1, Option.map_some, bind, Option.bind]
    change (writeVal p.2 p.1 (Int64.ofInt (0 : Nat)) _ (.fnPtr "agent_connect_unix")).map (·, ns) >>= _ = _
    rw [hw1]; simp only [Option.map_some, bind, Option.bind]
    rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
    unfold writeInitVal; simp only [evalConstExpr, h2, agent_ops_enum2, hp2, Option.map_some, bind, Option.bind]
    change (writeVal m1 p.1 (Int64.ofInt (8 : Nat)) _ (.fnPtr "agent_transact_unix")).map (·, ns) >>= _ = _
    rw [hw2]; simp only [Option.map_some, bind, Option.bind]
    rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
    unfold writeInitVal; simp only [evalConstExpr, h3, agent_ops_enum3, hp3, Option.map_some, bind, Option.bind]
    change (writeVal m2 p.1 (Int64.ofInt (16 : Nat)) _ (.fnPtr "agent_disconnect_unix")).map (·, ns) >>= _ = _
    rw [hw3]; rfl
  exact allocVarInit_some_of halloc rfl hwf

private theorem alloc_agent_backends_some {env : Env} {m : Mem} {ns : Nat} {bOps : BlockId} {tOps : CTy}
    (hOps : env.lookup "agent_ops_unix" = some (bOps, tOps)) :
    ∃ bid ty m' ns', allocVarInit baseProg env m (fun _ => 4096) (fun _ => 12288) 4 ns
      Agent.sourceTU_global_agent_supported_backends = some (bid, ty, m', ns') := by
  have h32 : 32 < ptrDiffLimit := by decide
  have h5 : 5 < ptrDiffLimit := by decide
  let p := m.alloc 32 8 .rw .global 4096 (fun _ => .byte 0) h32 (by decide) (by decide)
  have halloc : allocChecked m (max 1 (sizeofTy baseProg.tags (resolveDeclTy Agent.sourceTU_global_agent_supported_backends.ty Agent.sourceTU_global_agent_supported_backends.init?)))
      (max 1 (alignofTy baseProg.tags (resolveDeclTy Agent.sourceTU_global_agent_supported_backends.ty Agent.sourceTU_global_agent_supported_backends.init?)))
      .rw .global 4096 (fun _ => .byte 0) = some p := by
    rw [agent_backends_size, agent_backends_align]; unfold allocChecked; simp [p, h32]
  have hb0 : p.2.blocks p.1 = some ⟨32, 8, .rw, .global, 4096, (fun _ => .byte 0), h32, by decide, by decide⟩ := by
    simp [p, Mem.alloc]
  let ps := p.2.alloc 5 1 .ro .global 12288 (fun i => .byte (("Unix".toUTF8[i]?).getD 0))
      h5 (by decide) (by decide)
  have hstrAlloc : allocChecked p.2 ("Unix".utf8ByteSize + 1) 1 .ro .global 12288
      (fun i => .byte (("Unix".toUTF8[i]?).getD 0)) = some ps := by
    have hulen : "Unix".utf8ByteSize + 1 = 5 := rfl
    rw [hulen]
    simp only [allocChecked, h5, show (0 : Nat) < 1 by decide, show (12288 : UInt64).toNat % 1 = 0 by decide, ↓reduceDIte]
    rfl
  have hb0' : ps.2.blocks p.1 = some ⟨32, 8, .rw, .global, 4096, (fun _ => .byte 0), h32, by decide, by decide⟩ :=
    allocChecked_preserves_block hb0 hstrAlloc
  obtain ⟨m1, blk1, hw1, hb1, hsz1, _, hrw1, _, hba1⟩ :=
    writeVal_ptr_some (Or.inr ⟨ps.1, 0, rfl⟩) hb0' rfl (off := 0) (ty := .ptr (.const_ (.int .i8)))
      (by change 0 + 8 ≤ 32; omega) (by change (4096 + 0) % 8 = 0; decide) rfl
  obtain ⟨m2, blk2, hw2, hb2, hsz2, _, hrw2, _, hba2⟩ :=
    writeVal_ptr_some (Or.inr ⟨bOps, 0, rfl⟩) hb1 (by rw [hrw1]) (off := 8) (ty := .ptr (.structTy "agent_ops"))
      (by rw [hsz1]; change 8 + 8 ≤ 32; omega) (by rw [hba1]; change (4096 + 8) % 8 = 0; decide) rfl
  obtain ⟨m3, blk3, hw3, hb3, hsz3, _, hrw3, _, hba3⟩ :=
    writeVal_ptr_some (Or.inl rfl) hb2 (by rw [hrw2, hrw1]) (off := 16) (ty := .ptr (.const_ (.int .i8)))
      (by rw [hsz2, hsz1]; change 16 + 8 ≤ 32; omega) (by rw [hba2, hba1]; change (4096 + 16) % 8 = 0; decide) rfl
  obtain ⟨m4, blk4, hw4, _, _, _, _, _, _⟩ :=
    writeVal_ptr_some (Or.inl rfl) hb3 (by rw [hrw3, hrw2, hrw1]) (off := 24) (ty := .ptr (.structTy "agent_ops"))
      (by rw [hsz3, hsz2, hsz1]; change 24 + 8 ≤ 32; omega) (by rw [hba3, hba2, hba1]; change (4096 + 24) % 8 = 0; decide) rfl
  have hsz_anon : sizeofTy baseProg.tags (.structTy "c2lean_anon_1") = 16 := by cbv
  have hwv : writeInitVal baseProg env p.2 (fun _ => 12288) p.1 0
      (resolveDeclTy Agent.sourceTU_global_agent_supported_backends.ty Agent.sourceTU_global_agent_supported_backends.init?)
      (.list [.list [.expr (.strLit "Unix"), .expr (.addrOf (.var "agent_ops_unix"))],
              .list [.expr (.paren (.cast (.ptr .void) (.lit 0 .i32))), .expr (.paren (.cast (.ptr .void) (.lit 0 .i32)))]]) ns =
      some (m4, ns + 1) := by
    have hstep1 : writeInitFields baseProg env p.2 (fun _ => 12288) p.1 0 0
        [("name", .ptr (.const_ (.int .i8))), ("ops", .ptr (.structTy "agent_ops"))]
        [.expr (.strLit "Unix"), .expr (.addrOf (.var "agent_ops_unix"))] ns = some (m2, ns + 1) := by
      rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
      unfold writeInitVal; simp only [CTy.unqual, evalConstExpr, hstrAlloc, bind, Option.bind, pure, Pure.pure]
      change (writeVal ps.2 p.1 (Int64.ofInt (0 : Nat)) _ (.ptr ps.1 0)).map (·, ns + 1) >>= _ = _
      rw [hw1]; simp only [Option.map_some, bind, Option.bind]
      rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
      unfold writeInitVal; simp only [evalConstExpr, hOps, Option.map_some, bind, Option.bind]
      change (writeVal m1 p.1 (Int64.ofInt (8 : Nat)) _ (.ptr bOps 0)).map (·, ns + 1) >>= _ = _
      rw [hw2]; rfl
    have hstep2 : writeInitFields baseProg env m2 (fun _ => 12288) p.1 16 0
        [("name", .ptr (.const_ (.int .i8))), ("ops", .ptr (.structTy "agent_ops"))]
        [.expr (.paren (.cast (.ptr .void) (.lit 0 .i32))), .expr (.paren (.cast (.ptr .void) (.lit 0 .i32)))] (ns + 1) = some (m4, ns + 1) := by
      rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
      unfold writeInitVal; simp only [CTy.unqual, evalConstExpr, ofIntCast, castVal, CTy.isVoid, CTy.intKind?, bind, Option.bind, pure, Pure.pure]
      change (writeVal m2 p.1 (Int64.ofInt (16 : Nat)) _ .null).map (·, ns + 1) >>= _ = _
      rw [hw3]; simp only [Option.map_some, bind, Option.bind]
      rw [writeInitFields.eq_def]; simp only [nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, ↓reduceIte, bind, Option.bind]
      unfold writeInitVal; simp only [CTy.unqual, evalConstExpr, ofIntCast, castVal, CTy.isVoid, CTy.intKind?, bind, Option.bind, pure, Pure.pure]
      change (writeVal m3 p.1 (Int64.ofInt (24 : Nat)) _ .null).map (·, ns + 1) >>= _ = _
      rw [hw4]; rfl
    unfold writeInitVal
    change writeInitList baseProg env p.2 (fun _ => 12288) p.1 0 (.structTy "c2lean_anon_1") 0 _ ns = _
    rw [writeInitList]; simp only [hsz_anon, bind, Option.bind]
    unfold writeInitVal; change (match baseProg.tags.lookup "c2lean_anon_1" with | some (.structDef flds _) => _ | _ => none) >>= _ = _
    rw [agent_anon_tag]; dsimp only
    change (writeInitFields baseProg env p.2 (fun _ => 12288) p.1 0 0 _ _ ns >>= _) = _
    rw [hstep1]; simp only [bind, Option.bind]
    rw [writeInitList]; simp only [hsz_anon, bind, Option.bind]
    unfold writeInitVal; change (match baseProg.tags.lookup "c2lean_anon_1" with | some (.structDef flds _) => _ | _ => none) >>= _ = _
    rw [agent_anon_tag]; dsimp only
    change (writeInitFields baseProg env m2 (fun _ => 12288) p.1 16 0 _ _ (ns + 1) >>= _) = _
    rw [hstep2]; rfl
  exact allocVarInit_some_of halloc rfl hwv

/-! ## 3. Preserving `version.c`'s `ssh2_build_options` Across Later Globals & Statics -/

private theorem options_len : BuildOptionsString.utf8ByteSize = 262 := rfl

private theorem str_nul_at_end (s : String) : (s.toUTF8[s.utf8ByteSize]?).getD 0 = 0 := by
  have hnone : s.toUTF8[s.utf8ByteSize]? = none := by
    apply (Array.getElem?_eq_none_iff).2
    change s.utf8ByteSize ≤ s.utf8ByteSize; omega
  rw [hnone]; rfl

private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev ptrMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 8 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev optionsStrMem (m : Mem) (s : UInt64) :=
  (m.alloc (BuildOptionsString.utf8ByteSize + 1) 1 .ro .global s
    (fun i => .byte ((BuildOptionsString.toUTF8[i]?).getD 0))
    (by rw [options_len]; decide) (by decide) (Nat.mod_one _)).2

private def versionInitMem (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := ptrMem (errnoMem e he) g hg
  let m := optionsStrMem m s
  return (m.writeBytes 1 0 (Mem.encodePtr 2 0)).get (by rfl)

private theorem alloc_version_glob (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0)
    (gb str : Nat → UInt64) (hgb0 : gb 0 = g) (hstr0 : str 0 = s) :
    allocVarInit baseProg [("errno", 0, .int .i32)] (errnoMem e he) gb str 0 0
      versionTU_global_ssh2_build_options =
      some (1, strPtrTy, versionInitMem e g s he hg, 1) := by
  unfold allocVarInit
  dsimp only
  rw [version_glob_size, version_glob_align, hgb0]
  have h8 : 8 < ptrDiffLimit := by decide
  have halloc : allocChecked (errnoMem e he) 8 8 .rw .global g (fun _ => .byte 0) =
      some (1, ptrMem (errnoMem e he) g hg) := by
    unfold allocChecked; simp [hg, h8]; rfl
  simp only [halloc, bind, Option.bind]
  let m := ptrMem (errnoMem e he) g hg
  let m1 := optionsStrMem m s
  have lit : evalConstExpr baseProg [("errno", 0, .int .i32)] m str 0 (.strLit BuildOptionsString) =
      some (.ptr 2 0, strPtrTy, m1, 1) := by
    unfold evalConstExpr
    rw [hstr0]
    conv =>
      lhs; arg 1
      change (if _h : s.toNat % 1 = 0 then some (2, optionsStrMem m s) else none)
      rw [dite_eq_left (Nat.mod_one _)]
    rfl
  have ptr : writeVal m1 1 0 strPtrTy (.ptr 2 0) = some (versionInitMem e g s he hg) := by
    change ((guard (decide (g.toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show g.toNat % 8 = 0 by omega] <;> rfl
  have hwrite : writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 strPtrTy
      (.expr (.strLit BuildOptionsString)) 0 = some (versionInitMem e g s he hg, 1) := by
    unfold writeInitVal
    simp only [CTy.unqual, CTy.stripConst, bind, Option.bind, Option.map]
    rw [lit]; dsimp only
    rw (config := {transparency := .all}) [ptr]
  change (writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 strPtrTy
    (.expr (.strLit BuildOptionsString)) 0 >>= _) = _
  rw [hwrite]; rfl

private theorem foldlM_statics_preserves_block {prog : Prog} {gEnv : Env}
    {base strBase : Nat → UInt64} {b : BlockId} {blk : Block} :
    ∀ (ds : List VarDecl) {sE sE' : Env} {m m' : Mem} {idx idx' ns ns' : Nat},
      m.blocks b = some blk →
      ds.foldlM (fun (sE, mA, iA, nA) d => do
        let (bid, ty, mB, nB) ← allocVarInit prog gEnv mA base strBase iA nA d
        return ((d.name, bid, ty) :: sE, mB, iA + 1, nB)) (sE, m, idx, ns) = some (sE', m', idx', ns') →
      m'.blocks b = some blk
  | [], _, _, _, _, _, _, _, _, hb, h => by simp only [List.foldlM_nil] at h; cases h; exact hb
  | d :: ds, _, _, _, _, _, _, _, _, hb, h => by
    simp only [List.foldlM_cons, bind, Option.bind, pure, Pure.pure] at h
    cases ha : allocVarInit prog gEnv _ base strBase _ _ d with
    | none => rw [ha] at h; cases h
    | some res =>
      rcases res with ⟨bid, ty, m1, n1⟩
      rw [ha] at h
      exact foldlM_statics_preserves_block ds (allocVarInit_preserves_block hb ha) h

private theorem initStatics_preserves_block {prog : Prog} {gEnv : Env}
    {base strBase : Nat → UInt64} {b : BlockId} {blk : Block} :
    ∀ (fns : List FnDef) {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)},
      m.blocks b = some blk →
      initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m') →
      m'.blocks b = some blk
  | [], _, _, _, _, _, _, hb, h => by simp only [initProg.initStatics] at h; cases h; exact hb
  | f :: fs, _, _, _, _, _, _, hb, h => by
    rw [initProg.initStatics] at h; simp only [bind, Option.bind] at h
    split at h
    · cases h
    · next res hf =>
      rcases res with ⟨sE, m1, i1, n1⟩
      exact initStatics_preserves_block fs (foldlM_statics_preserves_block _ hb hf) h

theorem init_exists : ∃ gb sb str eb, (initProg Libssh2.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  unfold initProg
  change (do
    let (eBid, m0) ← allocChecked Mem.empty 4 4 .rw .global 16384 (fun _ => .byte 0)
    let (gEnv, m1, ns1) ← initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 0 0 [("errno", eBid, .int .i32)] m0 baseProg.globals
    let fnDefs := (Libssh2.contractedFiles.flatMap (fun (t : TU) => t.items)).filterMap fun | TopItem.fnDef f => some f | _ => none
    let (fnStaticList, m2) ← initProg.initStatics (fun _ => 8192) (fun _ => 12288) baseProg gEnv 0 ns1 m1 [] fnDefs
    let prog : Prog := { baseProg with globalEnv := gEnv, fnStatics := fun s => (fnStaticList.lookup s).getD [] }
    return (prog, gEnv, m2, ({ errnoBlk := eBid } : OSState))).isSome = true
  have h4 : 4 < ptrDiffLimit := by decide
  have herrno : allocChecked Mem.empty 4 4 .rw .global 16384 (fun _ => .byte 0) =
      some (0, errnoMem 16384 (by decide)) := by unfold allocChecked; simp [h4]; rfl
  simp only [herrno, baseProg_globals_eq, bind, Option.bind]
  -- Step global 0: ssh2_build_options
  have hg0 := alloc_version_glob 16384 4096 12288 (by decide) (by decide) (fun _ => 4096) (fun _ => 12288) rfl rfl
  -- Step global 1: ssh2_base64_reverse_table
  let e1 : Env := [("ssh2_build_options", 1, strPtrTy), ("errno", 0, .int .i32)]
  let m1 := versionInitMem 16384 4096 12288 (by decide) (by decide)
  obtain ⟨b1, t1, m2, ns2, hg1⟩ := allocVarInit_intSeq_some (prog := baseProg) (env := e1) (m := m1)
    (strBase := fun _ => 12288) (idx := 1) (ns := 1) (d := Misc.sourceTU_global_ssh2_base64_reverse_table)
    (el := .const_ (.int .i16)) (len := some 256) (k := .i16)
    rfl rfl rfl (by rw [b64_size]; decide) (by rw [b64_align]) (by rw [b64_size]; decide)
  -- Step global 2: table64
  let e2 : Env := ("ssh2_base64_reverse_table", b1, t1) :: e1
  obtain ⟨b2, t2, m3, ns3, hg2⟩ := allocVarInit_strLitArr_some (prog := baseProg) (env := e2) (m := m2)
    (base := fun _ => 4096) (strBase := fun _ => 12288) (idx := 2) (ns := ns2) (d := Misc.sourceTU_global_table64)
    (el := .const_ (.int .i8)) (len := some 65)
    rfl rfl (by rw [tbl64_size]; decide) (by rw [tbl64_align]; decide) (by rw [tbl64_size]; decide)
  -- Step global 3: agent_ops_unix
  let e3 : Env := ("table64", b2, t2) :: e2
  obtain ⟨b3, t3, m4, ns4, hg3⟩ := alloc_agent_ops_some (env := e3) (m := m3) (ns := ns3) rfl rfl rfl
  -- Step global 4: agent_supported_backends
  let e4 : Env := ("agent_ops_unix", b3, t3) :: e3
  obtain ⟨b4, t4, m5, ns5, hg4⟩ := alloc_agent_backends_some (env := e4) (m := m4) (ns := ns4) (bOps := b3) (tOps := t3) rfl
  have hglobs : initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 0 0 [("errno", 0, .int .i32)]
      (errnoMem 16384 (by decide))
      [(.static_, versionTU_global_ssh2_build_options),
       (.static_, Misc.sourceTU_global_ssh2_base64_reverse_table),
       (.static_, Misc.sourceTU_global_table64),
       (.static_, Agent.sourceTU_global_agent_ops_unix),
       (.static_, Agent.sourceTU_global_agent_supported_backends)] =
      some ((("agent_supported_backends", b4, t4) :: e4), m5, ns5) := by
    have hn0 : versionTU_global_ssh2_build_options.name = "ssh2_build_options" := rfl
    have hn1 : Misc.sourceTU_global_ssh2_base64_reverse_table.name = "ssh2_base64_reverse_table" := rfl
    have hn2 : Misc.sourceTU_global_table64.name = "table64" := rfl
    have hn3 : Agent.sourceTU_global_agent_ops_unix.name = "agent_ops_unix" := rfl
    have hn4 : Agent.sourceTU_global_agent_supported_backends.name = "agent_supported_backends" := rfl
    have hl0 : (([("errno", 0, CTy.int .i32)] : Env).lookup "ssh2_build_options").isSome = false := rfl
    have hl1 : (e1.lookup "ssh2_base64_reverse_table").isSome = false := rfl
    have hl2 : (e2.lookup "table64").isSome = false := rfl
    have hl3 : (e3.lookup "agent_ops_unix").isSome = false := rfl
    have hl4 : (e4.lookup "agent_supported_backends").isSome = false := rfl
    rw [initProg.initGlobs]; simp only [hn0, hl0, Bool.false_eq_true, ↓reduceIte, hg0, bind, Option.bind]
    change initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 1 1 e1 m1 _ = _
    rw [initProg.initGlobs]; simp only [hn1, hl1, Bool.false_eq_true, ↓reduceIte, hg1, bind, Option.bind]
    change initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 2 ns2 e2 m2 _ = _
    rw [initProg.initGlobs]; simp only [hn2, hl2, Bool.false_eq_true, ↓reduceIte, hg2, bind, Option.bind]
    change initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 3 ns3 e3 m3 _ = _
    rw [initProg.initGlobs]; simp only [hn3, hl3, Bool.false_eq_true, ↓reduceIte, hg3, bind, Option.bind]
    change initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 4 ns4 e4 m4 _ = _
    rw [initProg.initGlobs]; simp only [hn4, hl4, Bool.false_eq_true, ↓reduceIte, hg4, bind, Option.bind]
    rfl
  rw [hglobs]; dsimp only
  obtain ⟨acc', mFinal, hst⟩ := initStatics_some_of_ok (prog := baseProg) (gEnv := ("agent_supported_backends", b4, t4) :: e4)
    (strBase := fun _ => 12288) _ 0 ns5 m5 [] fnStatics_all_ok
  rw [hst]; rfl

/-! ## 4. Linkage and `version.c` Facts -/

private theorem no_statics_version_crypto :
    (Libssh2.contractedFiles.flatMap (·.items)).all (fun
      | .fnDef f => f.name != "libssh2_crypto_engine" || (collectFnStatics f.body).isEmpty
      | _ => true) = true := by cbv

private theorem no_statics_version_opts :
    (Libssh2.contractedFiles.flatMap (·.items)).all (fun
      | .fnDef f => f.name != "libssh2_build_options" || (collectFnStatics f.body).isEmpty
      | _ => true) = true := by cbv

private theorem no_statics_set_blocking :
    (Libssh2.contractedFiles.flatMap (·.items)).all (fun
      | .fnDef f => f.name != "libssh2_session_set_blocking" || (collectFnStatics f.body).isEmpty
      | _ => true) = true := by cbv

private theorem initStatics_lookup_empty {prog : Prog} {gEnv : Env}
    {base strBase : Nat → UInt64} {fn : String} :
    ∀ (fs : List FnDef) {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)},
      (acc.lookup fn).getD [] = [] →
      (∀ f ∈ fs, f.name = fn → collectFnStatics f.body = []) →
      initProg.initStatics base strBase prog gEnv idx ns m acc fs = some (acc', m') →
      (acc'.lookup fn).getD [] = []
  | [], _, _, _, _, _, _, he, _, hi => by cases hi; exact he
  | f :: fs, _, _, _, _, acc, _, he, hstat, hi => by
    rw [initProg.initStatics] at hi
    have htail := fun g hg => hstat g (.tail _ hg)
    by_cases hsame : f.name = fn
    · rw [hstat f (.head _) hsame] at hi
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hi
      exact initStatics_lookup_empty fs (by simp [List.lookup, hsame]) htail hi
    · simp only [bind, Option.bind] at hi
      split at hi
      · cases hi
      · next res _ =>
        rcases res with ⟨sE, m1, i1, n1⟩
        exact initStatics_lookup_empty fs (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hsame)] using he) htail hi

theorem init_version_facts {gb sb str eb prog env m0 os0}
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
  have hluE : (prog.fnStatics "libssh2_crypto_engine" ++ prog.globalEnv).lookup "libssh2_openssl" = none :=
    initProg_lookup_none "libssh2_crypto_engine" "libssh2_openssl" hi (by decide) (by cbv) no_statics_version_crypto
  unfold initProg at hi
  simp only [bind, Option.bind] at hi
  split at hi; · cases hi
  next pair herrno =>
  rcases pair with ⟨eBid, mE⟩
  dsimp only at hi
  split at hi; · cases hi
  next globs hglobs =>
  rcases globs with ⟨gEnv, m1, ns1⟩
  dsimp only at hi
  split at hi; · cases hi
  next stats hstats =>
  rcases stats with ⟨fnEnv, m2⟩
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
  -- Extract eb alignment and mE = errnoMem eb he
  have herr_eq : eBid = 0 ∧ ∃ he : eb.toNat % 4 = 0, mE = errnoMem eb he := by
    unfold allocChecked at herrno
    split at herrno
    · split at herrno
      · split at herrno
        · next _ _ he => cases herrno; exact ⟨rfl, he, rfl⟩
        · cases herrno
      · cases herrno
    · cases herrno
  obtain ⟨rfl, he, rfl⟩ := herr_eq
  -- Step global 0 in hglobs
  change initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals =
    some (gEnv, m1, ns1) at hglobs
  rw [baseProg_globals_eq] at hglobs
  rw [initProg.initGlobs] at hglobs
  have hn0 : versionTU_global_ssh2_build_options.name = "ssh2_build_options" := rfl
  simp only [hn0, show ([("errno", 0, CTy.int .i32)] : Env).lookup "ssh2_build_options" = none from rfl,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hglobs
  cases hres0 : allocVarInit baseProg [("errno", 0, .int .i32)] (errnoMem eb he) gb str 0 0 versionTU_global_ssh2_build_options with
  | none => rw [hres0] at hglobs; cases hglobs
  | some res0 =>
  rcases res0 with ⟨b0, t0, mv, ns0⟩
  rw [hres0] at hglobs
  dsimp only at hglobs
  have hgb0 : (gb 0).toNat % 8 = 0 := by
    unfold allocVarInit at hres0
    dsimp only at hres0
    rw [version_glob_size, version_glob_align] at hres0
    unfold allocChecked at hres0
    split at hres0
    · split at hres0
      · split at hres0
        · next _ _ hg => exact hg
        · cases hres0
      · cases hres0
    · cases hres0
  have hres0_eq := alloc_version_glob eb (gb 0) (str 0) he hgb0 gb str rfl rfl
  rw [hres0_eq] at hres0
  simp only [Option.some.injEq, Prod.mk.injEq] at hres0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hres0
  -- Preserve lookup and blocks 1 & 2 across remaining globals and statics
  have hlu_gEnv : gEnv.lookup "ssh2_build_options" = some (1, strPtrTy) :=
    initGlobs_preserves_lookup (by rfl) hglobs
  have hnoStatO : (fnEnv.lookup "libssh2_build_options").getD [] = [] :=
    initStatics_lookup_empty _ rfl (fun f hf hsame => by
      obtain ⟨item, hmem, heq⟩ := List.mem_filterMap.mp hf
      cases item <;> try contradiction
      case fnDef g =>
        cases heq
        have h := List.all_eq_true.mp no_statics_version_opts (.fnDef f) hmem
        simpa [hsame] using h) hstats
  let mv0 := versionInitMem eb (gb 0) (str 0) he hgb0
  have hblk1_def : mv0.blocks 1 = some ⟨8, 8, .rw, .global, gb 0, fun i =>
      if 0 ≤ i ∧ i < 0 + (Mem.encodePtr 2 0).length then (Mem.encodePtr 2 0)[i - 0]?.getD .undef else .byte 0,
      by decide, by decide, hgb0⟩ := rfl
  have hblk2_def : mv0.blocks 2 = some ⟨BuildOptionsString.utf8ByteSize + 1, 1, .ro, .global, str 0,
      fun i => .byte ((BuildOptionsString.toUTF8[i]?).getD 0),
      by rw [options_len]; decide, by decide, Nat.mod_one _⟩ := rfl
  have hblk1_m2 := initStatics_preserves_block _ (initGlobs_preserves_block hblk1_def hglobs) hstats
  have hblk2_m2 := initStatics_preserves_block _ (initGlobs_preserves_block hblk2_def hglobs) hstats
  refine ⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, hluE, by cbv, ?_, ?_, ?_⟩
  · change ((fnEnv.lookup "libssh2_build_options").getD [] ++ gEnv).lookup "ssh2_build_options" = some (1, strPtrTy)
    rw [hnoStatO, List.nil_append]; exact hlu_gEnv
  · intro m kept
    have hb1_m := kept 1 _ hblk1_m2 (by decide) rfl
    refine ⟨⟨_, hb1_m⟩, ?_⟩
    have hblk1_eq : m.blocks 1 = mv0.blocks 1 := hb1_m.trans hblk1_def.symm
    unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hblk1_eq]
    change ((guard (decide ((gb 0).toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 0).toNat % 8 = 0 by omega] <;> rfl
  · intro m kept
    have hb2_m := kept 2 _ hblk2_m2 (by decide) rfl
    have hblk2_eq : m.blocks 2 = mv0.blocks 2 := hb2_m.trans hblk2_def.symm
    refine ⟨2, _, rfl, hblk2_eq, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    exact congrArg MemByte.byte (str_nul_at_end BuildOptionsString)

theorem init_lookup_none_set_blocking {gb sb str eb prog env m0 os0}
    (hi : initProg Libssh2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fnStatics "libssh2_session_set_blocking" ++ prog.globalEnv).lookup "ssh2_session_set_blocking" = none ∧
    enumConst? prog.tags "ssh2_session_set_blocking" = none := by
  obtain ⟨htags, _, _, _⟩ := VCGen.Call.initProg_progOfTUs hi
  refine ⟨initProg_lookup_none "libssh2_session_set_blocking" "ssh2_session_set_blocking" hi (by decide) (by cbv) no_statics_set_blocking,
    by rw [htags]; cbv⟩

end Libssh2.Proof
