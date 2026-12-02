import C99.Spec

/-! Global-state invariant and functional specifications for `librtmp/log.c`,
`librtmp/hashswf.c` (`RTMP_HashSWF`), and `librtmp/parseurl.c`
(`RTMP_ParsePlaypath`, `RTMP_ParseURL`). -/
namespace Rtmpdump.Spec

open C99 Machine C99.Sem C99.Spec

abbrev logLevelTy : CTy := .typedef "RTMP_LogLevel" (.int .u32)
abbrev filePtrTy : CTy := .ptr (.typedef "FILE" (.structTy "_IO_FILE"))
abbrev cbFnPtrTy : CTy := .fnPtr .void [.int .i32, .ptr (.const_ (.int .i8)), .vaList] false

/-- Library-owned globals initialized at startup (excluding `errno`). -/
def LibGlobals (errno : BlockId) (m0 : Mem) : BlockSet :=
  fun b => ∃ blk, m0.blocks b = some blk ∧ b ≠ errno ∧ blk.kind = .global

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

/-- Byte-granular range disjointness (allows slices within the same allocation). -/
def DisjointRange (p1 : Val) (n1 : Nat) (p2 : Val) (n2 : Nat) : Prop :=
  ∀ b1 o1 b2 o2, p1 = .ptr b1 o1 → p2 = .ptr b2 o2 →
    b1 ≠ b2 ∨ o1.toInt + n1 ≤ o2.toInt ∨ o2.toInt + n2 ≤ o1.toInt

def ParsePlaypathPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (in_ out : Val) : Prop :=
  TypedCell tags m out (.structTy "AVal") ∧ DisjointFrom out owned ∧
  ∃ val len, readField? tags m in_ "AVal" "av_val" = some val ∧
    readField? tags m in_ "AVal" "av_len" = some (.int .i32 len) ∧
    (val = .null ∨ len.toInt ≤ 0 ∨
      ∃ b off slen, val = .ptr b off ∧ m.strlenAt b off = some slen ∧
        DisjointRange out (sizeofTy tags (.structTy "AVal")) (.ptr b off) (slen + 1))

def ParsePlaypathPost (tags : TypeEnv) (m m' : Mem) (out : Val) : Prop :=
  (∃ val len, readField? tags m' out "AVal" "av_val" = some val ∧
    readField? tags m' out "AVal" "av_len" = some (.int .i32 len) ∧
    ((val = .null ∧ len = 0) ∨
     ∃ b blk, val = .ptr b 0 ∧ m.blocks b = none ∧ m'.blocks b = some blk ∧
       blk.kind = .heap ∧ blk.perm = .rw ∧ 0 ≤ len.toInt ∧ len.toInt.toNat < blk.size ∧
       m'.strlenAt b 0 ≠ none ∧ Readable m' val (len.toInt.toNat + 1))) ∧
  ∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .heap →
    readField? tags m' out "AVal" "av_val" = some (.ptr b 0)

def ParsePlaypathMod (m : Mem) (out : Val) : BlockSet :=
  fun b => PtrBlock out = some b ∨ (m.blocks b).isNone

def ParseURLPre (tags : TypeEnv) (owned : BlockSet) (m : Mem)
    (url proto host port pp app : Val) : Prop :=
  let cells : List (Val × CTy) :=
    [(proto, .int .i32), (host, .structTy "AVal"), (port, .int .u32),
     (pp, .structTy "AVal"), (app, .structTy "AVal")]
  ∃ ub uo ulen, url = .ptr ub uo ∧ m.strlenAt ub uo = some ulen ∧ DisjointFrom url owned ∧
    (∀ c ∈ cells, TypedCell tags m c.1 c.2 ∧ DisjointFrom c.1 owned ∧
      DisjointRange c.1 (sizeofTy tags c.2) url (ulen + 1)) ∧
    cells.Pairwise fun a b => DisjointRange a.1 (sizeofTy tags a.2) b.1 (sizeofTy tags b.2)

def ParseURLPost (tags : TypeEnv) (m m' : Mem) (pp : Val) (ret : Int32) : Prop :=
  (ret = 0 ∨ ret = 1) ∧ ParsePlaypathPost tags m m' pp

def ParseURLMod (owned : BlockSet) (m : Mem) (proto host port pp app : Val) : BlockSet :=
  fun b => b ∈ [proto, host, port, pp, app].filterMap PtrBlock ∨ owned b ∨ (m.blocks b).isNone

end Rtmpdump.Spec
