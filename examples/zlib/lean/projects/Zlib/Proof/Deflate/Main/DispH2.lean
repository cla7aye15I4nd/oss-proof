import Zlib.Proof.Deflate.Main.DispH
import Zlib.Proof.Deflate.Main.SemTop

/-! `DMDispatchE` from the re-annotated dispatch (`Zlib.Proof.DeflateMainDispH2`). -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

theorem dmDispatchE_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hd : DMDispatchH h userExt B) : DMDispatchE h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmDispStmtsH, dmDispStmtsH_erase,
      hd m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

end Zlib.Proof
