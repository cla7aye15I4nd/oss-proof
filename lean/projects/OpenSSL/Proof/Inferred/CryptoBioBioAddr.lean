import OpenSSL.Code.crypto.bio.«bio_addr.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bio_addr.c`: bodies proved under an inferred footprint

`BIO_ADDRINFO_address`, `BIO_ADDRINFO_family`, `BIO_ADDRINFO_next`, `BIO_ADDRINFO_protocol`,
`BIO_ADDRINFO_sockaddr`, `BIO_ADDRINFO_sockaddr_size`, `BIO_ADDRINFO_socktype`,
`BIO_ADDR_family`, `BIO_ADDR_rawport`, `BIO_ADDR_sockaddr`, `BIO_ADDR_sockaddr_noconst`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBioAddr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_address`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_address_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_address.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_address.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "sockaddr")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_address.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "sockaddr")) g.2.2.2

theorem BIO_ADDRINFO_address_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_addr" = some (24, (.ptr (.structTy "sockaddr")))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_address" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_address (BIO_ADDRINFO_address_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_family`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_family_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_family.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_family.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_family.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BIO_ADDRINFO_family_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_family" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_family" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_family (BIO_ADDRINFO_family_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_next.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "addrinfo")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "addrinfo")) g.2.2.2

theorem BIO_ADDRINFO_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_next" = some (40, (.ptr (.structTy "addrinfo")))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_next" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_next (BIO_ADDRINFO_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_protocol`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_protocol_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_protocol.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_protocol.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_protocol.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem BIO_ADDRINFO_protocol_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_protocol" = some (12, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_family" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_socktype" = some (8, (.int .i32)))
    (hen0 : enumConst? prog.tags "IPPROTO_TCP" = some 6)
    (hgl0 : (prog.fnStatics "BIO_ADDRINFO_protocol" ++ prog.globalEnv).lookup "IPPROTO_TCP" = none)
    (hen1 : enumConst? prog.tags "IPPROTO_UDP" = some 17)
    (hgl1 : (prog.fnStatics "BIO_ADDRINFO_protocol" ++ prog.globalEnv).lookup "IPPROTO_UDP" = none) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_protocol" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_protocol (BIO_ADDRINFO_protocol_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_sockaddr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_sockaddr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "sockaddr")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "sockaddr")) g.2.2.2

theorem BIO_ADDRINFO_sockaddr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_addr" = some (24, (.ptr (.structTy "sockaddr")))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_sockaddr" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr (BIO_ADDRINFO_sockaddr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_sockaddr_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_sockaddr_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr_size.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem BIO_ADDRINFO_sockaddr_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_addrlen" = some (16, (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_sockaddr_size" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_sockaddr_size (BIO_ADDRINFO_sockaddr_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDRINFO_socktype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDRINFO_socktype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_socktype.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_socktype.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_socktype.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BIO_ADDRINFO_socktype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_socktype" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_ADDRINFO_socktype" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDRINFO_socktype (BIO_ADDRINFO_socktype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDR_family`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDR_family_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_family.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_family.retTy
  ghost := BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_family.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2)

theorem BIO_ADDR_family_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "sa" = some (0, (.structTy "sockaddr")))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockaddr") "sa_family" = some (0, (.typedef "sa_family_t" (.int .u16)))) :
    PCMBodyValid prog cfg ext n "BIO_ADDR_family" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_family (BIO_ADDR_family_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDR_rawport`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_ADDR_rawport_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_rawport.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_rawport.retTy
  ghost := BlockId × Nat × Frac × BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) (.int .u16 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_rawport.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sa_family_t" (.int .u16)) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) (.int .u16 g.2.2.2.2)

theorem BIO_ADDR_rawport_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "sa" = some (0, (.structTy "sockaddr")))
    (hfl1 : fieldLayout? prog.tags (.structTy "sockaddr") "sa_family" = some (0, (.typedef "sa_family_t" (.int .u16))))
    (hfl2 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "s_in" = some (0, (.structTy "sockaddr_in")))
    (hfl3 : fieldLayout? prog.tags (.structTy "sockaddr_in") "sin_port" = some (2, (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))))
    (hfl4 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "s_in6" = some (0, (.structTy "sockaddr_in6")))
    (hfl5 : fieldLayout? prog.tags (.structTy "sockaddr_in6") "sin6_port" = some (2, (.typedef "in_port_t" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))) :
    PCMBodyValid prog cfg ext n "BIO_ADDR_rawport" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_rawport (BIO_ADDR_rawport_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDR_sockaddr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_ADDR_sockaddr_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr.retTy rv⌝

theorem BIO_ADDR_sockaddr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "sa" = some (0, (.structTy "sockaddr"))) :
    PCMBodyValid prog cfg ext n "BIO_ADDR_sockaddr" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr (BIO_ADDR_sockaddr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_ADDR_sockaddr_noconst`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_ADDR_sockaddr_noconst_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr_noconst.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr_noconst.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr_noconst.retTy rv⌝

theorem BIO_ADDR_sockaddr_noconst_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.unionTy "bio_addr_st") "sa" = some (0, (.structTy "sockaddr"))) :
    PCMBodyValid prog cfg ext n "BIO_ADDR_sockaddr_noconst" OpenSSL.CryptoBio.BioAddr.sourceTU_fn_BIO_ADDR_sockaddr_noconst (BIO_ADDR_sockaddr_noconst_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBioAddr
