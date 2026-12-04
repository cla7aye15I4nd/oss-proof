import Libunistring.Safety
import C99.Proof.GlobalBindings

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Libunistring.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof Libunistring.Spec

abbrev baseProg := progOfTUs Libunistring.Contracted.files

/-- The contracted units have no internal function names shared across units. -/
theorem contracted_fnScopes : fnScopes Libunistring.Contracted.files = none := rfl

theorem contracted_linkTUs : linkTUs Libunistring.Contracted.files = Libunistring.Contracted.files := by
  simp [linkTUs, contracted_fnScopes]

theorem baseProg_fnStatics (name : String) : baseProg.fnStatics name = [] := by
  simp [baseProg, progOfTUs, progOfScopedTUs, contracted_fnScopes]

theorem baseProg_globalFnScope (name : String) : baseProg.globalFnScope name = [] := by
  simp [baseProg, progOfTUs, progOfScopedTUs, contracted_fnScopes]

def tuFnDefs (tu : TU) : List (String × FnDef) :=
  tu.items.filterMap fun | .fnDef f => some (f.name, f) | _ => none

def tuProtos (tu : TU) : List (String × FnSig) :=
  tu.items.filterMap fun
    | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
    | .fnProto _ r n ps v => some (n, (r, ps.map (·.ty), v))
    | _ => none

theorem collectTagEnv_append (a b : List TopItem) :
    collectTagEnv (a ++ b) = collectTagEnv a ++ collectTagEnv b :=
  List.filterMap_append

theorem collectTagEnv_flatMap (tus : List TU) :
    collectTagEnv (tus.flatMap (·.items)) = tus.flatMap (fun tu => collectTagEnv tu.items) := by
  induction tus with
  | nil => rfl
  | cons tu rest ih => simp [collectTagEnv_append, ih]

private theorem filterMap_flatMap_tu {α : Type} (f : TopItem → Option α) (tus : List TU) :
    (tus.flatMap (·.items)).filterMap f = tus.flatMap (fun tu => tu.items.filterMap f) := by
  induction tus with
  | nil => rfl
  | cons tu rest ih => simp [List.filterMap_append, ih]

private theorem flatMap_map_fst {α β γ : Type} (f : α → List (β × γ)) (xs : List α) :
    (xs.flatMap f).map Prod.fst = xs.flatMap (fun x => (f x).map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [List.map_append, ih]

theorem baseProg_fns_eq (name : String) :
    baseProg.fns name = (Libunistring.Contracted.files.flatMap tuFnDefs).lookup name := by
  change (((linkTUs Libunistring.Contracted.files).flatMap TU.items).filterMap _).lookup name = _
  rw [contracted_linkTUs, filterMap_flatMap_tu]; rfl

theorem baseProg_fnProtos_eq (name : String) :
    baseProg.fnProtos name = ((Libunistring.Contracted.files.flatMap tuProtos) ++ stdLibcProtos).lookup name := by
  change ((((linkTUs Libunistring.Contracted.files).flatMap TU.items).filterMap _) ++ stdLibcProtos).lookup name = _
  rw [contracted_linkTUs, filterMap_flatMap_tu]; rfl

theorem lookup_append_some {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α} {v : β}
    (h : l1.lookup k = some v) : (l1 ++ l2).lookup k = some v := by
  induction l1 with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp [hEq] at h ⊢; exact h
    | false => simp [hEq] at h ⊢; exact ih h

theorem lookup_append_none {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α}
    (h : l1.lookup k = none) : (l1 ++ l2).lookup k = l2.lookup k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp only [hEq] at h; cases h
    | false => simp only [hEq] at h ⊢; exact ih h

theorem lookup_none_of_keys {α : Type} {l : List (String × α)} {ks : List String} {k : String}
    (hkeys : l.map Prod.fst = ks) (hnot : ks.all (· != k) = true) : l.lookup k = none := by
  induction l generalizing ks with
  | nil => rfl
  | cons hd tl ih =>
    cases ks with
    | nil => cases hkeys
    | cons kh kt =>
      simp only [List.map_cons, List.cons.injEq] at hkeys
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hnot
      have hne : (k == hd.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hkeys.1 ▸ hnot.1))
      simp only [List.lookup, hne]
      exact ih hkeys.2 hnot.2

theorem lookup_fns_by_keys {xs rest : List TU} {x : TU} {ks : List String} {k : String} {fn : FnDef}
    (hsplit : Libunistring.Contracted.files = xs ++ x :: rest)
    (hkeys : (xs.flatMap tuFnDefs).map Prod.fst = ks)
    (hnot : ks.all (· != k) = true)
    (hsome : (tuFnDefs x).lookup k = some fn) :
    baseProg.fns k = some fn := by
  rw [baseProg_fns_eq, hsplit, List.flatMap_append, List.flatMap_cons]
  rw [lookup_append_none (lookup_none_of_keys hkeys hnot)]
  exact lookup_append_some hsome

theorem lookup_protos_by_keys {xs rest : List TU} {x : TU} {ks : List String} {k : String} {sig : FnSig}
    (hsplit : Libunistring.Contracted.files = xs ++ x :: rest)
    (hkeys : (xs.flatMap tuProtos).map Prod.fst = ks)
    (hnot : ks.all (· != k) = true)
    (hsome : (tuProtos x).lookup k = some sig) :
    baseProg.fnProtos k = some sig := by
  rw [baseProg_fnProtos_eq, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [lookup_append_none (lookup_none_of_keys hkeys hnot)]
  exact lookup_append_some (lookup_append_some hsome)

/-! ## Per-TU Key Tables -/

private def fk_0 : List String := ["u32_check"]
private theorem fk_0_eq : (tuFnDefs Libunistring.U32Check.sourceTU).map Prod.fst = fk_0 := rfl
private def pk_0 : List String := ["u32_check", "u32_check"]
private theorem pk_0_eq : (tuProtos Libunistring.U32Check.sourceTU).map Prod.fst = pk_0 := rfl

private def fk_1 : List String := ["uc_is_c_whitespace"]
private theorem fk_1_eq : (tuFnDefs Libunistring.LibUnictype.SyCWhitespace.sourceTU).map Prod.fst = fk_1 := rfl
private def pk_1 : List String := ["uc_is_c_whitespace", "uc_is_c_whitespace"]
private theorem pk_1_eq : (tuProtos Libunistring.LibUnictype.SyCWhitespace.sourceTU).map Prod.fst = pk_1 := rfl

private def fk_2 : List String := ["uc_is_java_whitespace"]
private theorem fk_2_eq : (tuFnDefs Libunistring.LibUnictype.SyJavaWhitespace.sourceTU).map Prod.fst = fk_2 := rfl
private def pk_2 : List String := ["uc_is_java_whitespace", "uc_is_java_whitespace"]
private theorem pk_2_eq : (tuProtos Libunistring.LibUnictype.SyJavaWhitespace.sourceTU).map Prod.fst = pk_2 := rfl

private def fk_3 : List String := ["uc_bidi_class_name", "uc_bidi_category_name"]
private theorem fk_3_eq : (tuFnDefs Libunistring.LibUnictype.BidiName.sourceTU).map Prod.fst = fk_3 := rfl
private def pk_3 : List String := ["uc_bidi_class_name", "uc_bidi_category_name", "uc_bidi_class_name", "uc_bidi_category_name"]
private theorem pk_3_eq : (tuProtos Libunistring.LibUnictype.BidiName.sourceTU).map Prod.fst = pk_3 := rfl

private def fk_4 : List String := ["uc_bidi_class_long_name"]
private theorem fk_4_eq : (tuFnDefs Libunistring.LibUnictype.BidiLongname.sourceTU).map Prod.fst = fk_4 := rfl
private def pk_4 : List String := ["uc_bidi_class_long_name", "uc_bidi_class_long_name"]
private theorem pk_4_eq : (tuProtos Libunistring.LibUnictype.BidiLongname.sourceTU).map Prod.fst = pk_4 := rfl

private def fk_5 : List String := ["uc_indic_conjunct_break_name"]
private theorem fk_5_eq : (tuFnDefs Libunistring.LibUnictype.IncbName.sourceTU).map Prod.fst = fk_5 := rfl
private def pk_5 : List String := ["uc_indic_conjunct_break_name", "uc_indic_conjunct_break_name"]
private theorem pk_5_eq : (tuProtos Libunistring.LibUnictype.IncbName.sourceTU).map Prod.fst = pk_5 := rfl

private def fk_6 : List String := ["uc_joining_type_name"]
private theorem fk_6_eq : (tuFnDefs Libunistring.LibUnictype.JoiningtypeName.sourceTU).map Prod.fst = fk_6 := rfl
private def pk_6 : List String := ["uc_joining_type_name", "uc_joining_type_name"]
private theorem pk_6_eq : (tuProtos Libunistring.LibUnictype.JoiningtypeName.sourceTU).map Prod.fst = pk_6 := rfl

private def fk_7 : List String := ["uc_joining_type_long_name"]
private theorem fk_7_eq : (tuFnDefs Libunistring.LibUnictype.JoiningtypeLongname.sourceTU).map Prod.fst = fk_7 := rfl
private def pk_7 : List String := ["uc_joining_type_long_name", "uc_joining_type_long_name"]
private theorem pk_7_eq : (tuProtos Libunistring.LibUnictype.JoiningtypeLongname.sourceTU).map Prod.fst = pk_7 := rfl

private def fk_8 : List String := ["uninorm_decomposing_form"]
private theorem fk_8_eq : (tuFnDefs Libunistring.LibUninorm.DecomposingForm.sourceTU).map Prod.fst = fk_8 := rfl
private def pk_8 : List String := ["uninorm_decomposing_form", "uninorm_decomposing_form"]
private theorem pk_8_eq : (tuProtos Libunistring.LibUninorm.DecomposingForm.sourceTU).map Prod.fst = pk_8 := rfl

private def fk_9 : List String := ["libunistring_memeq", "libunistring_streq", "libunistring__gl_strnul",
  "libunistring_gl_locale_name_thread_unsafe", "libunistring_gl_locale_name_posix_unsafe",
  "libunistring_gl_locale_name_default", "libunistring_gl_locale_name_unsafe"]
private theorem fk_9_eq : (tuFnDefs Libunistring.Lib.LocalenameUnsafe.sourceTU).map Prod.fst = fk_9 := rfl
private def pk_9 : List String := ["libunistring_gl_locale_name_default", "libunistring_gl_locale_name_unsafe",
  "libunistring_gl_locale_name_thread_unsafe", "libunistring_gl_locale_name_posix_unsafe", "abort", "uselocale",
  "libunistring_setlocale_null_unlocked", "memcmp", "strcmp", "strlen", "libunistring_memeq", "libunistring_streq",
  "libunistring__gl_strnul", "libunistring__gl_strnul", "libunistring_getlocalename_l_unsafe",
  "libunistring_gl_locale_name_thread_unsafe", "libunistring_gl_locale_name_posix_unsafe",
  "libunistring_gl_locale_name_default", "libunistring_gl_locale_name_unsafe"]
private theorem pk_9_eq : (tuProtos Libunistring.Lib.LocalenameUnsafe.sourceTU).map Prod.fst = pk_9 := rfl

/-! ## `prog.fns` and `prog.fnProtos` for All 12 Contracted Functions -/

theorem baseProg_fn_u32_check :
    baseProg.fns "u32_check" = some Libunistring.U32Check.sourceTU_fn_u32_check := by
  refine lookup_fns_by_keys (xs := []) (x := Libunistring.U32Check.sourceTU)
    (rest := [Libunistring.LibUnictype.SyCWhitespace.sourceTU, Libunistring.LibUnictype.SyJavaWhitespace.sourceTU,
      Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := []) rfl rfl (by decide) rfl

theorem baseProg_proto_u32_check :
    baseProg.fnProtos "u32_check" = some (Libunistring.U32Check.sourceTU_fn_u32_check.retTy,
      Libunistring.U32Check.sourceTU_fn_u32_check.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := []) (x := Libunistring.U32Check.sourceTU)
    (rest := [Libunistring.LibUnictype.SyCWhitespace.sourceTU, Libunistring.LibUnictype.SyJavaWhitespace.sourceTU,
      Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := []) rfl rfl (by decide) rfl

theorem baseProg_fn_uc_is_c_whitespace :
    baseProg.fns "uc_is_c_whitespace" = some Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU])
    (x := Libunistring.LibUnictype.SyCWhitespace.sourceTU)
    (rest := [Libunistring.LibUnictype.SyJavaWhitespace.sourceTU,
      Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fk_0_eq]

theorem baseProg_proto_uc_is_c_whitespace :
    baseProg.fnProtos "uc_is_c_whitespace" = some (Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace.retTy,
      Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU])
    (x := Libunistring.LibUnictype.SyCWhitespace.sourceTU)
    (rest := [Libunistring.LibUnictype.SyJavaWhitespace.sourceTU,
      Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pk_0_eq]

theorem baseProg_fn_uc_is_java_whitespace :
    baseProg.fns "uc_is_java_whitespace" = some Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.SyJavaWhitespace.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fk_0_eq, fk_1_eq]

theorem baseProg_proto_uc_is_java_whitespace :
    baseProg.fnProtos "uc_is_java_whitespace" = some (Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace.retTy,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.SyJavaWhitespace.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiName.sourceTU, Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pk_0_eq, pk_1_eq]

theorem baseProg_fn_uc_bidi_class_name :
    baseProg.fns "uc_bidi_class_name" = some Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_class_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.BidiName.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq]

theorem baseProg_proto_uc_bidi_class_name :
    baseProg.fnProtos "uc_bidi_class_name" = some (Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_class_name.retTy,
      Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_class_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.BidiName.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq]

theorem baseProg_fn_uc_bidi_category_name :
    baseProg.fns "uc_bidi_category_name" = some Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.BidiName.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq]

theorem baseProg_proto_uc_bidi_category_name :
    baseProg.fnProtos "uc_bidi_category_name" = some (Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name.retTy,
      Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU])
    (x := Libunistring.LibUnictype.BidiName.sourceTU)
    (rest := [Libunistring.LibUnictype.BidiLongname.sourceTU,
      Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq]

theorem baseProg_fn_uc_bidi_class_long_name :
    baseProg.fns "uc_bidi_class_long_name" = some Libunistring.LibUnictype.BidiLongname.sourceTU_fn_uc_bidi_class_long_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU])
    (x := Libunistring.LibUnictype.BidiLongname.sourceTU)
    (rest := [Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq]

theorem baseProg_proto_uc_bidi_class_long_name :
    baseProg.fnProtos "uc_bidi_class_long_name" = some (Libunistring.LibUnictype.BidiLongname.sourceTU_fn_uc_bidi_class_long_name.retTy,
      Libunistring.LibUnictype.BidiLongname.sourceTU_fn_uc_bidi_class_long_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU])
    (x := Libunistring.LibUnictype.BidiLongname.sourceTU)
    (rest := [Libunistring.LibUnictype.IncbName.sourceTU, Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq]

theorem baseProg_fn_uc_indic_conjunct_break_name :
    baseProg.fns "uc_indic_conjunct_break_name" = some Libunistring.LibUnictype.IncbName.sourceTU_fn_uc_indic_conjunct_break_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU])
    (x := Libunistring.LibUnictype.IncbName.sourceTU)
    (rest := [Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq]

theorem baseProg_proto_uc_indic_conjunct_break_name :
    baseProg.fnProtos "uc_indic_conjunct_break_name" = some (Libunistring.LibUnictype.IncbName.sourceTU_fn_uc_indic_conjunct_break_name.retTy,
      Libunistring.LibUnictype.IncbName.sourceTU_fn_uc_indic_conjunct_break_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU])
    (x := Libunistring.LibUnictype.IncbName.sourceTU)
    (rest := [Libunistring.LibUnictype.JoiningtypeName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq]

theorem baseProg_fn_uc_joining_type_name :
    baseProg.fns "uc_joining_type_name" = some Libunistring.LibUnictype.JoiningtypeName.sourceTU_fn_uc_joining_type_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU])
    (x := Libunistring.LibUnictype.JoiningtypeName.sourceTU)
    (rest := [Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4 ++ fk_5) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq, fk_5_eq]

theorem baseProg_proto_uc_joining_type_name :
    baseProg.fnProtos "uc_joining_type_name" = some (Libunistring.LibUnictype.JoiningtypeName.sourceTU_fn_uc_joining_type_name.retTy,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU_fn_uc_joining_type_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU])
    (x := Libunistring.LibUnictype.JoiningtypeName.sourceTU)
    (rest := [Libunistring.LibUnictype.JoiningtypeLongname.sourceTU, Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4 ++ pk_5) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq, pk_5_eq]

theorem baseProg_fn_uc_joining_type_long_name :
    baseProg.fns "uc_joining_type_long_name" = some Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_fn_uc_joining_type_long_name := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU])
    (x := Libunistring.LibUnictype.JoiningtypeLongname.sourceTU)
    (rest := [Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4 ++ fk_5 ++ fk_6) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq, fk_5_eq, fk_6_eq]

theorem baseProg_proto_uc_joining_type_long_name :
    baseProg.fnProtos "uc_joining_type_long_name" = some (Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_fn_uc_joining_type_long_name.retTy,
      Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_fn_uc_joining_type_long_name.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU])
    (x := Libunistring.LibUnictype.JoiningtypeLongname.sourceTU)
    (rest := [Libunistring.LibUninorm.DecomposingForm.sourceTU,
      Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4 ++ pk_5 ++ pk_6) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq, pk_5_eq, pk_6_eq]

theorem baseProg_fn_uninorm_decomposing_form :
    baseProg.fns "uninorm_decomposing_form" = some Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU])
    (x := Libunistring.LibUninorm.DecomposingForm.sourceTU)
    (rest := [Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4 ++ fk_5 ++ fk_6 ++ fk_7) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq, fk_5_eq, fk_6_eq, fk_7_eq]

theorem baseProg_proto_uninorm_decomposing_form :
    baseProg.fnProtos "uninorm_decomposing_form" = some (Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form.retTy,
      Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU])
    (x := Libunistring.LibUninorm.DecomposingForm.sourceTU)
    (rest := [Libunistring.Lib.LocalenameUnsafe.sourceTU, Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4 ++ pk_5 ++ pk_6 ++ pk_7) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq, pk_5_eq, pk_6_eq, pk_7_eq]

theorem baseProg_fn_libunistring_gl_locale_name_default :
    baseProg.fns "libunistring_gl_locale_name_default" = some Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU,
      Libunistring.LibUninorm.DecomposingForm.sourceTU])
    (x := Libunistring.Lib.LocalenameUnsafe.sourceTU)
    (rest := [Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4 ++ fk_5 ++ fk_6 ++ fk_7 ++ fk_8) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq, fk_5_eq, fk_6_eq, fk_7_eq, fk_8_eq]

theorem baseProg_proto_libunistring_gl_locale_name_default :
    baseProg.fnProtos "libunistring_gl_locale_name_default" = some (Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default.retTy,
      Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU,
      Libunistring.LibUninorm.DecomposingForm.sourceTU])
    (x := Libunistring.Lib.LocalenameUnsafe.sourceTU)
    (rest := [Libunistring.LibUnistr.U32Mbsnlen.sourceTU])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4 ++ pk_5 ++ pk_6 ++ pk_7 ++ pk_8) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq, pk_5_eq, pk_6_eq, pk_7_eq, pk_8_eq]

theorem baseProg_fn_u32_mbsnlen :
    baseProg.fns "u32_mbsnlen" = some Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen := by
  refine lookup_fns_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU,
      Libunistring.LibUninorm.DecomposingForm.sourceTU, Libunistring.Lib.LocalenameUnsafe.sourceTU])
    (x := Libunistring.LibUnistr.U32Mbsnlen.sourceTU)
    (rest := [])
    (ks := fk_0 ++ fk_1 ++ fk_2 ++ fk_3 ++ fk_4 ++ fk_5 ++ fk_6 ++ fk_7 ++ fk_8 ++ fk_9) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, fk_0_eq, fk_1_eq, fk_2_eq, fk_3_eq, fk_4_eq, fk_5_eq, fk_6_eq, fk_7_eq, fk_8_eq, fk_9_eq]

theorem baseProg_proto_u32_mbsnlen :
    baseProg.fnProtos "u32_mbsnlen" = some (Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen.retTy,
      Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen.params.map (·.ty), false) := by
  refine lookup_protos_by_keys (xs := [Libunistring.U32Check.sourceTU, Libunistring.LibUnictype.SyCWhitespace.sourceTU,
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU, Libunistring.LibUnictype.BidiName.sourceTU,
      Libunistring.LibUnictype.BidiLongname.sourceTU, Libunistring.LibUnictype.IncbName.sourceTU,
      Libunistring.LibUnictype.JoiningtypeName.sourceTU, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU,
      Libunistring.LibUninorm.DecomposingForm.sourceTU, Libunistring.Lib.LocalenameUnsafe.sourceTU])
    (x := Libunistring.LibUnistr.U32Mbsnlen.sourceTU)
    (rest := [])
    (ks := pk_0 ++ pk_1 ++ pk_2 ++ pk_3 ++ pk_4 ++ pk_5 ++ pk_6 ++ pk_7 ++ pk_8 ++ pk_9) rfl ?_ (by decide) rfl
  rw [flatMap_map_fst]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, pk_0_eq, pk_1_eq, pk_2_eq, pk_3_eq, pk_4_eq, pk_5_eq, pk_6_eq, pk_7_eq, pk_8_eq, pk_9_eq]

/-! ## Globals, Zero Function-Local Statics, and Enum Constants -/

theorem baseProg_globals_eq :
    baseProg.globals = [
      (.static_, Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name),
      (.static_, Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name),
      (.static_, Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name),
      (.static_, Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name),
      (.static_, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name)] := by
  change Libunistring.Contracted.files.flatMap (fun tu => tuOwnGlobals tu.items) = _
  simp only [Libunistring.Contracted.files, List.flatMap_cons, List.flatMap_nil]
  simp only [
    (show tuOwnGlobals Libunistring.U32Check.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.SyCWhitespace.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.SyJavaWhitespace.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.LibUninorm.DecomposingForm.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.Lib.LocalenameUnsafe.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.LibUnistr.U32Mbsnlen.sourceTU.items = [] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.BidiName.sourceTU.items = [(.static_, Libunistring.LibUnictype.BidiName.sourceTU_global_u_bidi_class_name)] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.BidiLongname.sourceTU.items = [(.static_, Libunistring.LibUnictype.BidiLongname.sourceTU_global_u_bidi_class_long_name)] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.IncbName.sourceTU.items = [(.static_, Libunistring.LibUnictype.IncbName.sourceTU_global_u_indic_conjunct_break_name)] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.JoiningtypeName.sourceTU.items = [(.static_, Libunistring.LibUnictype.JoiningtypeName.sourceTU_global_u_joining_type_name)] from rfl),
    (show tuOwnGlobals Libunistring.LibUnictype.JoiningtypeLongname.sourceTU.items = [(.static_, Libunistring.LibUnictype.JoiningtypeLongname.sourceTU_global_u_joining_type_long_name)] from rfl),
    List.nil_append, List.append_nil, List.cons_append]

private theorem filter_empty_of_all_not {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all (fun x => !p x) = true) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1, ih h.2]

mutual
private def stmtNoStatic : CStmt → Bool
  | .decl d => !d.isStatic
  | .decls ds => ds.all fun d => !d.isStatic
  | .block ss => stmtsNoStatic ss
  | .ifStmt _ t none => stmtNoStatic t
  | .ifStmt _ t (some f) => stmtNoStatic t && stmtNoStatic f
  | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b | .switchStmt _ b
  | .caseStmt _ b | .defaultStmt b | .labelStmt _ b => stmtNoStatic b
  | .nop | .expr _ | .breakStmt | .continueStmt | .gotoStmt _ | .returnStmt _
  | .fallthrough | .asmStmt _ _ _ _ => true

private def stmtsNoStatic : List CStmt → Bool
  | [] => true
  | s :: ss => stmtNoStatic s && stmtsNoStatic ss
end

mutual
private theorem stmtNoStatic_sound : ∀ s : CStmt, stmtNoStatic s = true → collectFnStatics s = []
  | .decl d, h => by
    simp only [stmtNoStatic, Bool.not_eq_true'] at h; simp [collectFnStatics, h]
  | .decls ds, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact filter_empty_of_all_not _ ds h
  | .block ss, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact stmtsNoStatic_sound ss h
  | .ifStmt _ t f?, h => by
    cases f? with
    | none => simp only [stmtNoStatic] at h; rw [collectFnStatics, stmtNoStatic_sound t h]; rfl
    | some f => simp only [stmtNoStatic, Bool.and_eq_true] at h; rw [collectFnStatics, stmtNoStatic_sound t h.1]; exact stmtNoStatic_sound f h.2
  | .whileStmt _ b, h | .doWhileStmt b _, h | .forStmt _ _ _ b, h | .switchStmt _ b, h
  | .caseStmt _ b, h | .defaultStmt b, h | .labelStmt _ b, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact stmtNoStatic_sound b h
  | .nop, _ | .expr _, _ | .breakStmt, _ | .continueStmt, _ | .gotoStmt _, _ | .returnStmt _, _
  | .fallthrough, _ | .asmStmt _ _ _ _, _ => by simp [collectFnStatics]

private theorem stmtsNoStatic_sound : ∀ ss : List CStmt, stmtsNoStatic ss = true → ss.flatMap collectFnStatics = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsNoStatic, Bool.and_eq_true] at h
    simp [List.flatMap_cons, stmtNoStatic_sound s h.1, stmtsNoStatic_sound ss h.2]
end

private def tuNoStatic (tu : TU) : Bool :=
  tu.items.all fun
    | .fnDef f => stmtNoStatic f.body
    | _ => true

theorem all_tu_statics_nil :
    ∀ f ∈ (Libunistring.Contracted.files.flatMap (·.items)).filterMap
      (fun | .fnDef f => some f | _ => none), collectFnStatics f.body = [] := by
  have hall : ∀ tu ∈ Libunistring.Contracted.files, tuNoStatic tu = true := by
    intro tu htu
    simp only [Libunistring.Contracted.files, List.mem_cons, List.not_mem_nil, or_false] at htu
    rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  intro f hf
  rw [List.mem_filterMap] at hf
  rcases hf with ⟨item, hmem, hsome⟩
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨tu, htu, hitem⟩
  cases item with
  | fnDef g =>
    simp only [Option.some.injEq] at hsome; subst hsome
    exact stmtNoStatic_sound g.body (List.all_eq_true.mp (hall tu htu) (.fnDef g) hitem)
  | _ => cases hsome

private theorem enumConst_scan_append_none (items : List (String × Option Int))
    (t1 t2 : TypeEnv) (name : String) (nextVal : Int)
    (h1 : enumConst?.scan t1 name nextVal items = none)
    (hrec : enumConst? t1 name = none → enumConst? (t1 ++ t2) name = none) :
    enumConst?.scan (t1 ++ t2) name nextVal items = none := by
  induction items generalizing nextVal with
  | nil => simp only [enumConst?.scan] at h1 ⊢; exact hrec h1
  | cons hd tl ih =>
    rcases hd with ⟨k, v?⟩
    simp only [enumConst?.scan] at h1 ⊢
    split at h1
    · cases h1
    · next hne => simp only [hne]; exact ih _ h1

theorem enumConst?_append_none {t1 t2 : TypeEnv} {name : String}
    (h1 : enumConst? t1 name = none) (h2 : enumConst? t2 name = none) :
    enumConst? (t1 ++ t2) name = none := by
  induction t1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    cases d with
    | structDef _ _ => simpa [enumConst?] using ih (by simpa [enumConst?] using h1)
    | unionDef _ _ => simpa [enumConst?] using ih (by simpa [enumConst?] using h1)
    | enumDef items _ =>
      simp only [List.cons_append, enumConst?] at h1 ⊢
      exact enumConst_scan_append_none items tl t2 name 0 h1 (fun h => ih h)

theorem enumConst?_flatMap_none {tus : List TU} {name : String}
    (h : ∀ tu ∈ tus, enumConst? (collectTagEnv tu.items) name = none) :
    enumConst? (collectTagEnv (tus.flatMap (·.items))) name = none := by
  rw [collectTagEnv_flatMap]
  induction tus with
  | nil => simp [enumConst?]
  | cons tu rest ih =>
    simp only [List.flatMap_cons]
    exact enumConst?_append_none (h tu (.head _)) (ih fun t ht => h t (.tail _ ht))

private theorem enumConst?_none_of_noEnum {items : List TopItem} {sym : String}
    (h : items.all (fun | .enumDecl _ _ _ => false | _ => true) = true) :
    enumConst? (collectTagEnv items) sym = none := by
  induction items with
  | nil => simp [collectTagEnv, enumConst?]
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hd with
    | enumDecl _ _ _ => cases h.1
    | tagDecl isU tag? td? flds al =>
      unfold collectTagEnv
      simp only [List.filterMap_cons]
      cases hopt : (tag?.orElse fun _ => td?) with
      | none => simpa [collectTagEnv] using ih h.2
      | some nm =>
        simp only [Option.map_some]
        cases isU <;> simpa [collectTagEnv, enumConst?] using ih h.2
    | _ => exact ih h.2

private theorem enumConst?_localename_none {sym : String}
    (hnot : (["STORAGE_INDEFINITE", "STORAGE_GLOBAL", "STORAGE_THREAD", "STORAGE_OBJECT"].all (· != sym)) = true) :
    enumConst? (collectTagEnv Libunistring.Lib.LocalenameUnsafe.sourceTU.items) sym = none := by
  have htags : collectTagEnv Libunistring.Lib.LocalenameUnsafe.sourceTU.items = [
      ("__locale_struct", .structDef [
        ("__locales", .array (.ptr (.structTy "__locale_data")) (some 13)),
        ("__ctype_b", .ptr (.const_ (.int .u16))),
        ("__ctype_tolower", .ptr (.const_ (.int .i32))),
        ("__ctype_toupper", .ptr (.const_ (.int .i32))),
        ("__names", .array (.ptr (.const_ (.int .i8))) (some 13))] 1),
      ("storage", .enumDef [("STORAGE_INDEFINITE", none), ("STORAGE_GLOBAL", none),
        ("STORAGE_THREAD", none), ("STORAGE_OBJECT", none)] true),
      ("string_with_storage", .structDef [("value", .ptr (.const_ (.int .i8))),
        ("storage", .enumTy "storage" true)] 1)] := rfl
  rw [htags]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hnot
  simp [enumConst?, enumConst?.scan, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

theorem baseProg_enumConst?_none {sym : String}
    (hnot : (["STORAGE_INDEFINITE", "STORAGE_GLOBAL", "STORAGE_THREAD", "STORAGE_OBJECT"].all (· != sym)) = true) :
    enumConst? baseProg.tags sym = none := by
  change enumConst? (collectTagEnv (Libunistring.Contracted.files.flatMap (·.items))) sym = none
  apply enumConst?_flatMap_none
  intro tu htu
  simp only [Libunistring.Contracted.files, List.mem_cons, List.not_mem_nil, or_false] at htu
  rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact enumConst?_localename_none hnot
    | exact enumConst?_none_of_noEnum (by decide)

end Libunistring.Proof
