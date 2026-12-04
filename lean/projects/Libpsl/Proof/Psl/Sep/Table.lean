import Libpsl
import Libpsl.Proof.InitBuiltin
import Libpsl.Proof.Psl.Sep.Domain
import Libpsl.Proof.Psl.Sep.Ascii
import Libpsl.Proof.Psl.Sep.Ipv6
import Libpsl.Proof.Psl.Sep.Utf8
import Libpsl.Proof.Psl.Sep.Suffix
import Libpsl.Proof.Psl.Sep.Lookup
import Libpsl.Proof.Psl.Sep.Idna
import Libpsl.Proof.Psl.Sep.Punycode
import Libpsl.Proof.Psl.Sep.Accessors
import Libpsl.Proof.Psl.Sep.DomainToPunycode
import Libpsl.Proof.Psl.Sep.Cookie

/-!
# `psl.c`: `isip`, and the file theorem (`Libpsl.Proofs.Psl.Table`)

`isip` copies its argument without a trailing dot into a local array with `memcpy`,
terminates it, and lends the array to `is_ip4` as a string (`C99.Logic.Lend`); then it
passes the argument itself to `is_ip4` and `is_ip6`.

`psl_safety` collects every function of `psl.c` verified so far; what is still assumed is
listed there and in `unproven`.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- `len - 1` in `size_t`, as the executor computes it, for `len ≥ 1`. -/
theorem len_sub_one (lv : BitVec 64) (h : 1 ≤ lv.toNat) :
    (BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑lv.toNat).toNat -
      ↑(BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat)).toNat = lv.toNat - 1 := by
  have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  have hl := lv.isLt
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, h1, BitVec.toNat_ofInt]
  omega

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 2000000 in
theorem isip_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "isip" pslTU_fn_isip (isipSpec prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_memcpy
  have hp3 := hL.proto_is_ip4
  have hp4 := hL.proto_is_ip6
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "memcpy" (by simp [callees])
  have he3 := hL.no_enum "is_ip4" (by simp [callees])
  have he4 := hL.no_enum "is_ip6" (by simp [callees])
  have hu1 := hL.unbound "isip" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "isip" "memcpy" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "isip" "is_ip4" (by simp [callers]) (by simp [callees])
  have hu4 := hL.unbound "isip" "is_ip6" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  have hr64 := r.isLt
  c_to_if
  c_name 0 lv hlv
  have hlen : lv.toNat = sn := by
    rw [hlv, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hr
  clear hlv
  c_join (fun (vals : Nat → Option Val) => [_, arr _ _ _ _ _ vals, _]) (fun _ => none)
  · -- `is_ip4(hostname) || is_ip6(hostname)`
    rename_i vals
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.mono hs)
    c_open ⟨⟨r1, rfl⟩, hl⟩
    c_steps
    · -- an IPv4 address
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      c_fn_name []
      c_steps
      c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.mono hs)
      c_open ⟨⟨r2, rfl⟩, hl⟩
      c_run
      all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- a trailing dot: the copy without it
    c_steps
    · have hsz16 : sizeofTy prog.tags ((CTy.int IntKind.i8).array (some 16)) = 16 := by
        rw [sizeofTy_array, ByteTy.sizeof prog.tags ⟨rfl, rfl⟩]
      simp only [bindingFn?, Option.map_none, Option.getD_none, hsz16] at *
      have hl1 : 1 < lv.toNat := by omega
      have hl16 : lv.toNat ≤ 16 := by omega
      c_forget x
      have hT := len_sub_one lv (by omega)
      -- `memcpy(ip4, hostname, len - 1)`: the array is handed over and comes back with
      -- its first `len - 1` elements initialised
      c_fn_name []
      c_steps
      generalize hTd : BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑lv.toNat).toNat -
        ↑(BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat) = t
      have ht : t.toNat = lv.toNat - 1 := hTd ▸ hT
      have hcoe : BitVec.ofInt 64 (↑t.toNat : Int) = t := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      c_call [1] (⟨m1.nextBlock, .stack, 16, fun _ => none, 0, b, o, L,
          BitVec.ofInt 64 (↑t.toNat : Int)⟩ : MemcpyG)
        (fun _ hl => ⟨⟨rfl, Int.le_refl 0,
          by rw [hcoe, ht]; show (0 : Int) + ((lv.toNat - 1 : Nat) : Int) ≤ ((16 : Nat) : Int); omega,
          ho, by rw [hcoe, ht]; show o + ((lv.toNat - 1 : Nat) : Int) ≤ L; omega⟩, hl⟩)
        (fun _ hs => harr.mono hs)
      c_open ⟨vals', ⟨rfl, hinit0, hrest0⟩, hl⟩
      rw [hcoe, ht] at hinit0
      have hinit : ∀ i, i < lv.toNat - 1 → ∃ x : BitVec 8, vals' i = some (.int .i8 x) :=
        fun i hi => hinit0 i (by omega) (by omega)
      clear hinit0 hrest0
      clear hTd hcoe ht t
      -- `ip4[len - 1] = 0`, then `is_ip4(ip4)`: the array is lent as a string
      c_steps
      c_fn_name []
      c_steps
      generalize hJd : (↑(BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑lv.toNat).toNat -
        ↑(BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat)).toNat : Int).toNat = J at hS
      have hJ : J = lv.toNat - 1 := by rw [← hJd, Int.toNat_natCast, hT]
      subst hJ
      clear hJd
      obtain ⟨n', hn', hz, hnz⟩ := first_zero (k := .i8)
        (vals := setAt vals' (lv.toNat - 1)
          (some (.int .i8 (BitVec.ofInt 8 (BitVec.ofInt 32 0).toInt)))) (lv.toNat - 1)
        (by
          intro i hi
          by_cases h : i = lv.toNat - 1
          · subst h
            exact ⟨_, setAt_same _ _ _⟩
          · obtain ⟨x, hx⟩ := hinit i (by omega)
            exact ⟨x, (setAt_ne _ _ h).trans hx⟩)
        ⟨_, setAt_same _ _ _, by decide⟩
      c_call_lend_arr (⟨m1.nextBlock, 0, n'⟩ : StrG) ⟨rfl, rfl⟩
        (fun h2 F' hl2 hsub _ => ⟨(arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ (show n' < 16 by omega) hz hnz hsub).fstr⟩)
      c_open ⟨⟨r3, rfl⟩, hl⟩
      c_steps
      · -- the copy is an IPv4 address
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · c_steps
        c_joined _
    all_goals
      c_steps
      c_joined _

/-! ## The file theorem, as far as it goes -/

/-- **The verified functions of `psl.c` are memory safe** in every program that links
them, for any caller and any frame: each function of the table that has a body here meets
its spec, given

* `Globals`: what initialisation establishes about the globals of the file;
* `CtxReads`: what the accessors read of a context follows from the context invariant;

and the functions of the table that are not verified here:

* `strlen` meets `strlenSpec`, `free` meets `freeSpec` and `malloc` meets
  `mallocSpecAt size_t` — proven for the trusted libc model (`strlen_valid`, `free_valid`,
  `malloc_valid_at`);
* `strchr` meets `strchrSpec`, `strcpy` meets `strcpySpec` and `strcmp` meets `strcmpSpec`
  — assumptions: the libc model has none of the three yet;
* `memcpy` meets `memcpySpec` and `memchr` meets `memchrSpec` — assumptions: the libc model
  has a transition for each, but the specs have not been proven against it yet;
* `lookup_suffix` meets its spec — an assumption: it is the one function on the `unproven`
  list, to be replaced by a verified body. -/
theorem psl_safety (hL : Linked prog) (hGl : Globals prog G I) (hR : CtxReads I prog.tags)
    (hstrlen : ∀ n, FnValid prog strictC17 ext G n "strlen" strlenSpec)
    (hstrchr : ∀ n, FnValid prog strictC17 ext G n "strchr" strchrSpec)
    (hmemcpy : ∀ n, FnValid prog strictC17 ext G n "memcpy" (memcpySpec prog.tags))
    (hmemchr : ∀ n, FnValid prog strictC17 ext G n "memchr" (memchrSpec prog.tags))
    (hfree : ∀ n, FnValid prog strictC17 ext G n "free" freeSpec)
    (hmalloc : ∀ n, FnValid prog strictC17 ext G n "malloc"
      (mallocSpecOpt eBlk?))
    (hstrcpy : ∀ n, FnValid prog strictC17 ext G n "strcpy" (strcpySpec prog.tags))
    (hstrcmp : ∀ n, FnValid prog strictC17 ext G n "strcmp" strcmpSpec)
    (hls : ∀ n, FnValid prog strictC17 ext G n "lookup_suffix"
      (lookupSuffixSpec I prog.tags)) :
    ∀ n, TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n :=
  table_valid_ofList (specs I eBlk? prog.tags)
    ⟨.valid hstrlen,
     .valid hstrchr,
     .valid hmemcpy,
     .valid hmemchr,
     .valid hfree,
     .valid hmalloc,
     .valid hstrcpy,
     .valid hstrcmp,
     .body _ hL.punycode_encode ⟨rfl, rfl, rfl⟩
       (fun n hΓ => punycode_encode_body hL hGl n hΓ),
     .body _ hL.domain_to_punycode ⟨rfl, rfl, rfl⟩
       (fun n hΓ => domain_to_punycode_body hL n hΓ),
     .body _ hL.psl_strdup ⟨rfl, rfl, rfl⟩ (fun n hΓ => psl_strdup_body hL n hΓ),
     .valid hls,
     .body _ hL.is_public_suffix ⟨rfl, rfl, rfl⟩ (fun n hΓ => is_public_suffix_body hL n hΓ),
     .body _ hL.psl_idna_toASCII ⟨rfl, rfl, rfl⟩ (fun n hΓ => psl_idna_toASCII_body hL n hΓ),
     .body _ hL.psl_idna_open ⟨rfl, rfl, rfl⟩ (fun n _ => psl_idna_open_body n),
     .body _ hL.psl_idna_close ⟨rfl, rfl, rfl⟩ (fun n _ => psl_idna_close_body n),
     .body _ hL.psl_is_public_suffix ⟨rfl, rfl, rfl⟩
       (fun n hΓ => psl_is_public_suffix_body hL n hΓ),
     .body _ hL.psl_is_public_suffix2 ⟨rfl, rfl, rfl⟩
       (fun n hΓ => psl_is_public_suffix2_body hL n hΓ),
     .body _ hL.psl_builtin ⟨rfl, rfl, rfl⟩ (fun n _ => psl_builtin_body hGl n),
     .body _ hL.psl_suffix_count ⟨rfl, rfl, rfl⟩ (fun n _ => psl_suffix_count_body hL hGl hR n),
     .body _ hL.psl_suffix_exception_count ⟨rfl, rfl, rfl⟩
       (fun n _ => psl_suffix_exception_count_body hL hGl hR n),
     .body _ hL.psl_suffix_wildcard_count ⟨rfl, rfl, rfl⟩
       (fun n _ => psl_suffix_wildcard_count_body hL hGl hR n),
     .body _ hL.psl_builtin_file_time ⟨rfl, rfl, rfl⟩ (fun n _ => psl_builtin_file_time_body hGl n),
     .body _ hL.psl_builtin_sha1sum ⟨rfl, rfl, rfl⟩ (fun n _ => psl_builtin_sha1sum_body hGl n),
     .body _ hL.psl_builtin_filename ⟨rfl, rfl, rfl⟩ (fun n _ => psl_builtin_filename_body hGl n),
     .body _ hL.psl_dist_filename ⟨rfl, rfl, rfl⟩ (fun n _ => psl_dist_filename_body hGl n),
     .body _ hL.psl_get_version ⟨rfl, rfl, rfl⟩ (fun n _ => psl_get_version_body n),
     .body _ hL.psl_free_string ⟨rfl, rfl, rfl⟩ (fun n hΓ => psl_free_string_body hL n hΓ),
     .body _ hL.psl_is_cookie_domain_acceptable ⟨rfl, rfl, rfl⟩
       (fun n hΓ => psl_is_cookie_domain_acceptable_body hL n hΓ),
     .body _ hL.psl_unregistrable_domain ⟨rfl, rfl, rfl⟩
       (fun n hΓ => psl_unregistrable_domain_body hL n hΓ),
     .body _ hL.psl_registrable_domain ⟨rfl, rfl, rfl⟩
       (fun n hΓ => psl_registrable_domain_body hL n hΓ),
     .body _ hL.isspace_ascii ⟨rfl, rfl, rfl⟩ (fun n _ => isspace_ascii_body n),
     .body _ hL.str_is_ascii ⟨rfl, rfl, rfl⟩ (fun n _ => str_is_ascii_body n),
     .body _ hL.mem_is_ascii ⟨rfl, rfl, rfl⟩ (fun n _ => mem_is_ascii_body n),
     .body _ hL.hexval ⟨rfl, rfl, rfl⟩ (fun n _ => hexval_body n),
     .body _ hL.is_ip4 ⟨rfl, rfl, rfl⟩ (fun n _ => is_ip4_body n),
     .body _ hL.is_ip6 ⟨rfl, rfl, rfl⟩ (fun n hΓ => is_ip6_body hL n hΓ),
     .body _ hL.isip ⟨rfl, rfl, rfl⟩ (fun n hΓ => isip_body hL n hΓ),
     .body _ hL.encode_digit ⟨rfl, rfl, rfl⟩ (fun n _ => encode_digit_body n),
     .body _ hL.adapt ⟨rfl, rfl, rfl⟩ (fun n _ => adapt_body hL n),
     .body _ hL.utf8_to_utf32 ⟨rfl, rfl, rfl⟩ (fun n _ => utf8_to_utf32_body n),
     trivial⟩

end

/-! ## The full linked library (`Libpsl.allFiles`) -/

private theorem linked_unscoped (gEnv : Env) (st : String → Env)
    (hst : ∀ f, f ∈ callers ++ ["adapt"] → st f = [])
    (hg : ∀ x, x ∈ callees ++ (punycodeConsts.map (·.1) ++ encodeConsts.map (·.1)) →
      gEnv.lookup x = none) :
    Linked { progOfScopedTUs Libpsl.allFiles none with globalEnv := gEnv, fnStatics := st } where
  psl_unregistrable_domain := rfl
  psl_registrable_domain := rfl
  isspace_ascii := rfl
  str_is_ascii := rfl
  mem_is_ascii := rfl
  hexval := rfl
  is_ip4 := rfl
  is_ip6 := rfl
  isip := rfl
  encode_digit := rfl
  adapt := rfl
  utf8_to_utf32 := rfl
  is_public_suffix := rfl
  psl_idna_open := rfl
  psl_idna_close := rfl
  psl_is_public_suffix := rfl
  psl_is_public_suffix2 := rfl
  psl_strdup := rfl
  psl_idna_toASCII := rfl
  punycode_encode := rfl
  domain_to_punycode := rfl
  encode_consts := by
    refine ⟨?_, ?_⟩
    · intro x v hx
      show enumConst? (progOfTUs Libpsl.allFiles).tags x = some v
      rw [enumConst?_eq_C]
      simp only [encodeConsts, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x hx
      show List.lookup x (st "punycode_encode" ++ gEnv) = none
      rw [hst "punycode_encode" (by simp [callers])]
      exact hg x (List.mem_append_right _ (List.mem_append_right _ hx))
  proto_encode_digit := rfl
  proto_adapt := rfl
  proto_utf8_to_utf32 := rfl
  proto_mem_is_ascii := rfl
  proto_punycode_encode := rfl
  psl_builtin := rfl
  psl_suffix_count := rfl
  psl_suffix_exception_count := rfl
  psl_suffix_wildcard_count := rfl
  psl_builtin_file_time := rfl
  psl_builtin_sha1sum := rfl
  psl_builtin_filename := rfl
  psl_dist_filename := rfl
  psl_get_version := rfl
  psl_free_string := rfl
  ctx_layout := hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  psl_is_cookie_domain_acceptable := rfl
  proto_strcmp := rfl
  proto_isip := rfl
  proto_psl_unregistrable_domain := rfl
  proto_malloc := rfl
  proto_strcpy := rfl
  proto_psl_strdup := rfl
  proto_domain_to_punycode := rfl
  proto_memchr := rfl
  proto_free := rfl
  proto_lookup_suffix := rfl
  proto_str_is_ascii := rfl
  proto_psl_idna_open := rfl
  proto_psl_idna_close := rfl
  proto_psl_idna_toASCII := rfl
  punycode := by
    refine ⟨?_, ?_⟩
    · intro x v hx
      show enumConst? (progOfTUs Libpsl.allFiles).tags x = some v
      rw [enumConst?_eq_C]
      simp only [punycodeConsts, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x hx
      show List.lookup x (st "adapt" ++ gEnv) = none
      rw [hst "adapt" (by simp)]
      exact hg x (List.mem_append_right _ (List.mem_append_left _ hx))
  proto_strlen := rfl
  proto_strchr := rfl
  proto_is_public_suffix := rfl
  proto_hexval := rfl
  proto_is_ip4 := rfl
  proto_is_ip6 := rfl
  proto_memcpy := rfl
  no_enum := by
    intro x hx
    show enumConst? (progOfTUs Libpsl.allFiles).tags x = none
    rw [enumConst?_eq_C]
    simp only [callees, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  unbound := by
    intro f x hf hx
    show List.lookup x (st f ++ gEnv) = none
    rw [hst f (List.mem_append_left _ hf)]
    exact hg x (List.mem_append_left _ hx)

/-- The full linked library `Libpsl.allFiles` links `psl.c`: all function bodies, prototypes,
enumeration constants, and `struct psl_ctx_st` layout are computed directly from the AST. -/
theorem linked_allFiles (gEnv : Env) (st : String → Env)
    (hst : ∀ f, f ∈ callers ++ ["adapt"] → st f = [])
    (hg : ∀ x, x ∈ callees ++ (punycodeConsts.map (·.1) ++ encodeConsts.map (·.1)) →
      gEnv.lookup x = none) :
    Linked (mkProg Libpsl.allFiles gEnv st) := by
  unfold mkProg
  rw [progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
  exact linked_unscoped gEnv st hst hg

/-- The full linked library `Libpsl.allFiles`, under any external-call handler. -/
theorem psl_safety_allFiles (ext : ExtHandler) (gEnv : Env) (st : String → Env) (G : PMem)
    (I : CtxInv) (eBlk? : Option BlockId) (hst : ∀ f, f ∈ callers ++ ["adapt"] → st f = [])
    (hg : ∀ x, x ∈ callees ++ (punycodeConsts.map (·.1) ++ encodeConsts.map (·.1)) →
      gEnv.lookup x = none)
    (hGl : Globals (mkProg Libpsl.allFiles gEnv st) G I)
    (hR : CtxReads I (mkProg Libpsl.allFiles gEnv st).tags)
    (hstrlen : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "strlen" strlenSpec)
    (hstrchr : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "strchr" strchrSpec)
    (hmemcpy : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "memcpy"
      (memcpySpec (mkProg Libpsl.allFiles gEnv st).tags))
    (hmemchr : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "memchr"
      (memchrSpec (mkProg Libpsl.allFiles gEnv st).tags))
    (hfree : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "free" freeSpec)
    (hmalloc : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "malloc"
      (mallocSpecOpt eBlk?))
    (hstrcpy : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "strcpy"
      (strcpySpec (mkProg Libpsl.allFiles gEnv st).tags))
    (hstrcmp : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "strcmp" strcmpSpec)
    (hls : ∀ n, FnValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G n "lookup_suffix"
      (lookupSuffixSpec I (mkProg Libpsl.allFiles gEnv st).tags)) :
    ∀ n, TableValid (mkProg Libpsl.allFiles gEnv st) strictC17 ext G
      (Γ I eBlk? (mkProg Libpsl.allFiles gEnv st).tags) n :=
  psl_safety (linked_allFiles gEnv st hst hg) hGl hR hstrlen hstrchr hmemcpy hmemchr hfree hmalloc
    hstrcpy hstrcmp hls

end Libpsl.PslSafety
