import C99.Spec

/-! Global-state invariant and functional specifications for `librtmp/log.c`
state-management functions (`RTMP_LogSetOutput`, `RTMP_LogSetLevel`,
`RTMP_LogSetCallback`, `RTMP_LogGetLevel`). -/
namespace Rtmpdump.Spec

open C99 Machine C99.Sem C99.Spec

abbrev logLevelTy : CTy := .typedef "RTMP_LogLevel" (.int .u32)
abbrev filePtrTy : CTy := .ptr (.typedef "FILE" (.structTy "_IO_FILE"))
abbrev cbFnPtrTy : CTy := .fnPtr .void [.int .i32, .ptr (.const_ (.int .i8)), .vaList] false

/-- Read-only globals keep their exact contents; writable globals remain live writable globals of
the same size; and `RTMP_debuglevel` holds an initialized `RTMP_LogLevel`. -/
def LogGlobals (tags : TypeEnv) (env : Env) (errno : BlockId) (m0 m : Mem) : Prop :=
  (∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global →
    (blk.perm = .ro → m.blocks b = some blk) ∧
    (blk.perm = .rw → ∃ blk', m.blocks b = some blk' ∧
      blk'.kind = .global ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = blk.align)) ∧
  ∃ b ty v, env.lookup "RTMP_debuglevel" = some (b, ty) ∧
    Sem.readVal tags m b 0 logLevelTy = some (.int .u32 v)

/-- The single internal global block a state-management setter may modify. -/
def LogModified (env : Env) (fnName : String) : BlockSet :=
  fun b =>
    match fnName with
    | "RTMP_LogSetOutput" => ∃ ty, env.lookup "fmsg" = some (b, ty)
    | "RTMP_LogSetLevel" => ∃ ty, env.lookup "RTMP_debuglevel" = some (b, ty)
    | "RTMP_LogSetCallback" => ∃ ty, env.lookup "cb" = some (b, ty)
    | _ => False

/-- Exact functional postcondition for each state-management API in `librtmp/log.c`. -/
def LogEffect (tags : TypeEnv) (env : Env) (m m' : Mem) (fnName : String)
    (args : List Val) (rv : Val) : Prop :=
  match fnName, args with
  | "RTMP_LogSetOutput", [file] =>
    rv = .void ∧ ∃ b ty, env.lookup "fmsg" = some (b, ty) ∧
      Sem.readVal tags m' b 0 filePtrTy = some file
  | "RTMP_LogSetLevel", [lvl] =>
    rv = .void ∧ ∃ b ty, env.lookup "RTMP_debuglevel" = some (b, ty) ∧
      Sem.readVal tags m' b 0 logLevelTy = some lvl
  | "RTMP_LogSetCallback", [cbp] =>
    rv = .void ∧ ∃ b ty, env.lookup "cb" = some (b, ty) ∧
      Sem.readVal tags m' b 0 cbFnPtrTy = some cbp
  | "RTMP_LogGetLevel", [] =>
    ∃ b ty, env.lookup "RTMP_debuglevel" = some (b, ty) ∧
      Sem.readVal tags m b 0 logLevelTy = some rv
  | _, _ => True

end Rtmpdump.Spec
