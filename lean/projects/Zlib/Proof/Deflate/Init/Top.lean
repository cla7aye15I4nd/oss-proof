import Zlib.Proof.Deflate.Init.Safe
import Zlib.Proof.Deflate.Init.Init2Seg1
import Zlib.Proof.Deflate.Init.Init2Seg2
import Zlib.Proof.Deflate.Init.Init2Seg3
import Zlib.Proof.Deflate.Init.Init2Seg3b
import Zlib.Proof.Deflate.Init.Init2Seg4
import Zlib.Proof.Deflate.Init.Init2Seg5b
import Zlib.Proof.Deflate.Init.Init2Seg6a
import Zlib.Proof.Deflate.Init.Init2Seg6c
import Zlib.Proof.Deflate.Init.Init2Seg7c

/-!
# `deflateInit2_` / `deflateInit_` public API safety from the narrowed tail hypothesis
(`Zlib.Proof.DeflateInitTop`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail`. -/
theorem deflateInit2__safe_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (htail : DI2Tail h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe h (deflateInit2VC2_of_tail h userExt htail)

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail`. -/
theorem deflateInit__safe_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (htail : DI2Tail h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe h (deflateInit2VC2_of_tail h userExt htail)

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail3` (segments 3–6). -/
theorem deflateInit2__safe_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht3 : DI2Tail3 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail h (di2Tail_of_tail2 h userExt (di2Tail2_of_tail3 h userExt ht3))

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail3` (segments 3–6). -/
theorem deflateInit__safe_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht3 : DI2Tail3 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail h (di2Tail_of_tail2 h userExt (di2Tail2_of_tail3 h userExt ht3))

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail4` (segments 3b–6). -/
theorem deflateInit2__safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht4 : DI2Tail4 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail3 h (di2Tail3_of_tail4 h userExt ht4)

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail4` (segments 3b–6). -/
theorem deflateInit__safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht4 : DI2Tail4 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail3 h (di2Tail3_of_tail4 h userExt ht4)

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail5` (segments 4–6). -/
theorem deflateInit2__safe_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht5 : DI2Tail5 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail4 h (di2Tail4_of_tail5 h userExt ht5)

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail5` (segments 4–6). -/
theorem deflateInit__safe_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht5 : DI2Tail5 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail4 h (di2Tail4_of_tail5 h userExt ht5)

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail6` (segments 5–6). -/
theorem deflateInit2__safe_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht6 : DI2Tail6 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail5 h (di2Tail5_of_tail6 h userExt ht6)

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail6` (segments 5–6). -/
theorem deflateInit__safe_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht6 : DI2Tail6 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail5 h (di2Tail5_of_tail6 h userExt ht6)

/-- `deflateInit2__safe`, modulo the narrowed body hypothesis `DI2Tail7` (segment 6: all buffers
non-`NULL`; the allocation-failure path is discharged by `di2Fail_holds`). -/
theorem deflateInit2__safe_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht7 : DI2Tail7 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail6 h (di2Tail6_of h userExt (di2Fail_holds h userExt) ht7)

/-- `deflateInit__safe`, modulo the narrowed body hypothesis `DI2Tail7` (segment 6). -/
theorem deflateInit__safe_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht7 : DI2Tail7 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail6 h (di2Tail6_of h userExt (di2Fail_holds h userExt) ht7)

/-- `deflateInit2__safe`, modulo `DI2Tail8` (segments 6b–6c: `return deflateReset(strm);`). -/
theorem deflateInit2__safe_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht8 : DI2Tail8 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail7 h (di2Tail7_of h userExt ht8)

/-- `deflateInit__safe`, modulo `DI2Tail8` (segments 6b–6c). -/
theorem deflateInit__safe_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht8 : DI2Tail8 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail7 h (di2Tail7_of h userExt ht8)

/-- `deflateInit2__safe`, modulo the memory-level obligation `DI2Tail9` (segment 6b and the
success-branch assembly from the `deflateReset` post). -/
theorem deflateInit2__safe_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht9 : DI2Tail9 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail8 h (di2Tail8_of h userExt ht9)

/-- `deflateInit__safe`, modulo `DI2Tail9`. -/
theorem deflateInit__safe_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (ht9 : DI2Tail9 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail8 h (di2Tail8_of h userExt ht9)

/-- The closed internal `deflateInit2_` spec against the frozen pre / post. -/
noncomputable def deflateInit2ClosedSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0) :=
  deflateInit2Spec2 h userExt (deflateInit2VC2_of_tail h userExt (di2Tail_of_tail2 h userExt
    (di2Tail2_of_tail3 h userExt (di2Tail3_of_tail4 h userExt (di2Tail4_of_tail5 h userExt
      (di2Tail5_of_tail6 h userExt (di2Tail6_of h userExt (di2Fail_holds h userExt)
        (di2Tail7_of h userExt (di2Tail8_of h userExt (di2Tail9_holds h userExt))))))))))

/-- `deflateInit2_` public API safety, with no remaining body hypothesis. -/
theorem deflateInit2__safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract :=
  deflateInit2__safe_of_tail9 h (di2Tail9_holds h userExt)

/-- `deflateInit_` public API safety, with no remaining body hypothesis. -/
theorem deflateInit__safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract :=
  deflateInit__safe_of_tail9 h (di2Tail9_holds h userExt)

end Zlib.Proof
