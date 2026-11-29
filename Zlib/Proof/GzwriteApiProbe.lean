import Zlib.Proof.GzwriteApiStep
open Zlib.Gzwrite C99
#eval gzwriteTU_fn_gzvprintf.params.map (·.ty)
#eval (match gzwriteTU_fn_gzvprintf.body with | .block ss => ss.take 5 | _ => []).map (fun s => match s with | .decl d => [d.name] | .decls ds => ds.map (·.name) | _ => [])
#eval (match gzwriteTU_fn_gzputc.body with | .block ss => ss.take 4 | _ => []).map (fun s => match s with | .decl d => [d.name] | .decls ds => ds.map (·.name) | _ => [])
#eval (match gzwriteTU_fn_gzputc.body with | .block ss => (ss.drop 1).take 1 | _ => [])
