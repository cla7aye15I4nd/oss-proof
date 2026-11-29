import Zlib.Proof.DeflateBlocksSlowLm
import Zlib.Proof.DeflateBlocksFastLmCall
namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
#reduce (proofs := false) (types := false) fun (prog : Prog) gEnv m0 os0 (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) => slowBodyAt 5 prog gEnv m0 os0 insInv insMeas
end Zlib.Proof
