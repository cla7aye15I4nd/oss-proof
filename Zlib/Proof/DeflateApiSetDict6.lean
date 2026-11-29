import Zlib.Proof.DeflateApiSetDict5

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

example : (sdRestAnn.drop 4).take 1 = [] := by
  dsimp only [sdRestAnn, sdRestC, sdBodyList, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.take, sdCfg]

end Zlib.Proof.DeflateApi
