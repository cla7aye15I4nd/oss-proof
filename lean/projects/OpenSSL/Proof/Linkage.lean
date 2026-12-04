import OpenSSL.Code.providers.«nullprov.c»
import OpenSSL.Code.providers.implementations.ciphers.«cipher_null.c»

namespace OpenSSL.Proof.Linkage

open C99 Machine C99.Sem

/-- Dispatch ID 1026 in the provider and ID 9 in the cipher each point to the file-local callback. -/
private def dispatchTarget (prog : Prog) (table : String) (slot : Nat) : Option String := do
  let (_, d) ← prog.globals.find? fun (_, d) => d.name == table
  let .list entries ← d.init? | none
  let .list [_, .expr expr] ← entries[slot]? | none
  let (.fnPtr fn, _, _, _) ← evalConstExpr prog (prog.globalFnScope table) Mem.empty (fun _ => 0) 0 expr | none
  return fn

private def providerDispatchLinked (files : List TU) : Bool := Id.run do
  let prog := progOfTUs files
  let some provider := dispatchTarget prog "null_dispatch_table" 1 | return false
  let some cipher := dispatchTarget prog "ossl_null_functions" 8 | return false
  return provider != cipher &&
    ((prog.fns provider).map (·.params.length)) == some 2 &&
    ((prog.fns cipher).map (·.params.length)) == some 1

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem providerThenCipher :
    providerDispatchLinked [OpenSSL.Providers.Nullprov.sourceTU,
      OpenSSL.ProvidersImplementationsCiphers.CipherNull.sourceTU] = true := by cbv
theorem cipherThenProvider :
    providerDispatchLinked [OpenSSL.ProvidersImplementationsCiphers.CipherNull.sourceTU,
      OpenSSL.Providers.Nullprov.sourceTU] = true := by cbv

end OpenSSL.Proof.Linkage
