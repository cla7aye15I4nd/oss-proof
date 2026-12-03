import OpenSSL.Code.crypto.bio.«bss_dgram_pair.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_dgram_pair.c`: bodies proved under an inferred footprint

`BIO_s_dgram_mem`, `BIO_s_dgram_pair`, `dgram_pair_ctrl_get_caps`,
`dgram_pair_ctrl_get_local_addr_enable`, `dgram_pair_ctrl_get_mtu`,
`dgram_pair_ctrl_set_pcap_file`, `safe_abs_size_t`, `safe_div_size_t`, `safe_mod_size_t`,
`safe_neg_size_t`, `safe_sub_size_t`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBssDgramPair

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_dgram_mem`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_dgram_mem_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_mem.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_mem.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_mem.retTy rv⌝

theorem BIO_s_dgram_mem_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_dgram_mem" ++ prog.globalEnv).lookup "dgram_mem_method" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_dgram_mem" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_mem (BIO_s_dgram_mem_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_dgram_pair`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_dgram_pair_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_pair.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_pair.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_pair.retTy rv⌝

theorem BIO_s_dgram_pair_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_dgram_pair" ++ prog.globalEnv).lookup "dgram_pair_method" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_dgram_pair" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_BIO_s_dgram_pair (BIO_s_dgram_pair_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dgram_pair_ctrl_get_caps`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dgram_pair_ctrl_get_caps_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_caps.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_caps.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_caps.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem dgram_pair_ctrl_get_caps_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_dgram_pair_st") "cap" = some (64, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "dgram_pair_ctrl_get_caps" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_caps (dgram_pair_ctrl_get_caps_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dgram_pair_ctrl_get_local_addr_enable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dgram_pair_ctrl_get_local_addr_enable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_local_addr_enable.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_local_addr_enable.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_local_addr_enable.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem dgram_pair_ctrl_get_local_addr_enable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_dgram_pair_st") "local_addr_enable" = some (88, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "dgram_pair_ctrl_get_local_addr_enable" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_local_addr_enable (dgram_pair_ctrl_get_local_addr_enable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dgram_pair_ctrl_get_mtu`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dgram_pair_ctrl_get_mtu_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_mtu.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_mtu.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_mtu.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem dgram_pair_ctrl_get_mtu_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_dgram_pair_st") "mtu" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dgram_pair_ctrl_get_mtu" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_get_mtu (dgram_pair_ctrl_get_mtu_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dgram_pair_ctrl_set_pcap_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dgram_pair_ctrl_set_pcap_file_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_set_pcap_file.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_set_pcap_file.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_set_pcap_file.retTy rv⌝

theorem dgram_pair_ctrl_set_pcap_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "dgram_pair_ctrl_set_pcap_file" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_dgram_pair_ctrl_set_pcap_file (dgram_pair_ctrl_set_pcap_file_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_abs_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def safe_abs_size_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_abs_size_t.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_abs_size_t.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_abs_size_t.retTy rv⌝

theorem safe_abs_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_abs_size_t" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_abs_size_t (safe_abs_size_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_div_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_div_size_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_div_size_t.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_div_size_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_div_size_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_div_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_div_size_t" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_div_size_t (safe_div_size_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_mod_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_mod_size_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_mod_size_t.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_mod_size_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_mod_size_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_mod_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_mod_size_t" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_mod_size_t (safe_mod_size_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_neg_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_neg_size_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_neg_size_t.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_neg_size_t.retTy
  ghost := BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.1 (g.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_neg_size_t.retTy rv⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 0) (.int .i32)

theorem safe_neg_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_neg_size_t" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_neg_size_t (safe_neg_size_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_sub_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_sub_size_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_sub_size_t.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_sub_size_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_sub_size_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_sub_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_sub_size_t" OpenSSL.CryptoBio.BssDgramPair.sourceTU_fn_safe_sub_size_t (safe_sub_size_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBssDgramPair
