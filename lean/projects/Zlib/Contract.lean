import C99
import C99.Spec

/-!
# Safety-Only Memory and Ownership Predicates (`Zlib.Contract`)

Lightweight separation, buffer-bounds, alignment, C-string, stream-lifecycle,
and heap-frame predicates over `Machine.Mem` shared by all Verus-style `libz` contracts.
-/

namespace Zlib.Spec

open C99 Machine

export C99.Spec (
  BlockSet DisjointSets PtrBlock ZeroPtr PtrDisjoint DisjointFrom writes Readable Writable
  OptReadable OptWritable TypedCell OptTypedCell CString OptCString SafeFmtString FramePreserved
  NoHeapLeak OwnedFresh OwnershipStep OSStepPreserved readField? readNatField? readU64? callState ValHasCTy)

/-- These nonempty byte ranges are in different allocations or have disjoint half-open intervals. -/
def DisjointByteRanges (b₁ : BlockId) (off₁ : Int64) (len₁ : Nat) (b₂ : BlockId) (off₂ : Int64) (len₂ : Nat) : Prop :=
  b₁ ≠ b₂ ∨ off₁.toInt + len₁ ≤ off₂.toInt ∨ off₂.toInt + len₂ ≤ off₁.toInt

/-- Disjoint caller buffers, including absent or empty slices. -/
def SeparatedSlices : Val → Nat → Val → Nat → Prop
  | .ptr b p, n, .ptr c q, k => n = 0 ∨ k = 0 ∨ DisjointByteRanges b p n c q k
  | _, _, _, _ => True

/-- Live stateful zlib stream kinds tracked in `ClientView`. -/
inductive StreamKind where | deflate | inflate | inflateBack deriving DecidableEq, Repr

/-- Abstract caller-visible handles managed by `libz`. -/
structure ClientView where
  streams : List ((BlockId × Int64) × StreamKind) := []
  gzFiles : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView
def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.streams = [] ∧ v.gzFiles = []
def hasStream (v : ClientView) (p : Val) (k : StreamKind) : Prop := ∃ b off, p = .ptr b off ∧ ((b, off), k) ∈ v.streams
def hasStreamBlock (v : ClientView) (p : Val) : Prop := ∃ key k, (key, k) ∈ v.streams ∧ PtrBlock p = some key.1
def hasGz (v : ClientView) (p : Val) : Prop := ∃ b, PtrBlock p = some b ∧ b ∈ v.gzFiles
def addStream (v : ClientView) (p : Val) (k : StreamKind) : ClientView :=
  match p with | .ptr b off => { v with streams := ((b, off), k) :: v.streams } | _ => v
def removeStream (v : ClientView) (p : Val) : ClientView :=
  match p with | .ptr b off => { v with streams := v.streams.filter (·.1 != (b, off)) } | _ => v
def addGz (v : ClientView) (p : Val) : ClientView :=
  match PtrBlock p with | some b => { v with gzFiles := b :: v.gzFiles } | none => v
def closeGz (v : ClientView) (p : Val) (m' : Mem) : ClientView :=
  match PtrBlock p with
  | some b => if (m'.blocks b).isNone then { v with gzFiles := v.gzFiles.filter (· != b) } else v
  | none => v
/-- A new stream object must not overlap any currently registered stream. -/
def separatedStream (tags : TypeEnv) (v : ClientView) (p : Val) : Prop :=
  ∀ key ∈ v.streams, SeparatedSlices p (sizeofTy tags (.structTy "z_stream_s")) (.ptr key.1.1 key.1.2) (sizeofTy tags (.structTy "z_stream_s"))
end ClientView

/-- With no open handles, the heap blocks owned on entry to this call have been freed. -/
def ReleasedOnLastClose (owned : BlockSet) (m' : Mem) (v' : ClientView) : Prop :=
  v'.isEmpty → ∀ b, owned b → m'.blocks b = none

def InitStreamReady (tags : TypeEnv) (owned : BlockSet) (v : ClientView) (m : Mem) (strm : Val) : Prop :=
  strm = .null ∨
  (TypedCell tags m strm (.structTy "z_stream_s") ∧ DisjointFrom strm owned ∧
    v.separatedStream tags strm ∧
    readField? tags m strm "z_stream_s" "zalloc" = some .null ∧
    readField? tags m strm "z_stream_s" "zfree" = some .null)

def StreamAlive (tags : TypeEnv) (owned : BlockSet) (v : ClientView) (m : Mem)
    (strm : Val) (k : StreamKind) : Prop :=
  strm = .null ∨
  (v.hasStream strm k ∧ TypedCell tags m strm (.structTy "z_stream_s") ∧ DisjointFrom strm owned)

/-- Raw deflate after initialization or reset, before it enters the compression phase (INIT_STATE). -/
def RawDeflateInitial (tags : TypeEnv) (m : Mem) (st : Val) : Prop :=
  readField? tags m st "internal_state" "wrap" = some (.int .i32 0) ∧
  readField? tags m st "internal_state" "status" = some (.int .i32 42)

def GzReady (v : ClientView) (file : Val) : Prop :=
  file = .null ∨ (ZeroPtr file ∧ v.hasGz file)

def StreamReady (tags : TypeEnv) (owned : BlockSet) (v : ClientView) (m : Mem)
    (strm : Val) (k : StreamKind) : Prop :=
  strm = .null ∨
  (v.hasStream strm k ∧ TypedCell tags m strm (.structTy "z_stream_s") ∧ DisjointFrom strm owned ∧
    (∃ ti, readNatField? tags m strm "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? tags m strm "z_stream_s" "total_out" = some to_) ∧
    (∃ nIn avIn nOut avOut,
      readField? tags m strm "z_stream_s" "next_in" = some nIn ∧
      readNatField? tags m strm "z_stream_s" "avail_in" = some avIn ∧
      readField? tags m strm "z_stream_s" "next_out" = some nOut ∧
      readNatField? tags m strm "z_stream_s" "avail_out" = some avOut ∧
      (avIn = 0 ∨ (Readable m nIn avIn ∧ DisjointFrom nIn (fun b => owned b ∨ PtrBlock strm = some b))) ∧
      (avOut = 0 ∨ (Writable m nOut avOut ∧ DisjointFrom nOut (fun b => owned b ∨ PtrBlock strm = some b))) ∧
      SeparatedSlices nIn avIn nOut avOut))

/-- Initial input for the callback-driven decoder. Output is delivered through its window. -/
def InflateBackReady (tags : TypeEnv) (owned : BlockSet) (v : ClientView) (m : Mem) (strm : Val) : Prop :=
  StreamAlive tags owned v m strm .inflateBack ∧
  (strm ≠ .null → ∃ p, readField? tags m strm "z_stream_s" "next_in" = some p ∧
    (p = .null ∨ ∃ n, readNatField? tags m strm "z_stream_s" "avail_in" = some n ∧
      (n = 0 ∨ (Readable m p n ∧ DisjointFrom p (fun b => owned b ∨ PtrBlock strm = some b)))))

/-- Caller blocks potentially mutated via `strm` according to stream kind `k`. -/
def writesStream (tags : TypeEnv) (m : Mem) (strm : Val) (k : StreamKind) : BlockSet :=
  let nextOut := (readField? tags m strm "z_stream_s" "next_out").getD .null
  let st := (readField? tags m strm "z_stream_s" "state").getD .null
  match k with
  | .deflate => writes [strm, nextOut]
  | .inflate =>
    let head := (readField? tags m st "inflate_state" "head").getD .null
    let extra := (readField? tags m head "gz_header_s" "extra").getD .null
    let name := (readField? tags m head "gz_header_s" "name").getD .null
    let comm := (readField? tags m head "gz_header_s" "comment").getD .null
    writes [strm, nextOut, head, extra, name, comm]
  | .inflateBack =>
    let win := (readField? tags m st "inflate_state" "window").getD .null
    writes [strm, win]

def DeflateHeaderReady (tags : TypeEnv) (owned : BlockSet) (m : Mem) (head : Val) : Prop :=
  head = .null ∨
  (TypedCell tags m head (.structTy "gz_header_s") ∧ DisjointFrom head owned ∧
    (∃ v, readField? tags m head "gz_header_s" "text" = some v) ∧
    (∃ v, readField? tags m head "gz_header_s" "time" = some v) ∧
    (∃ v, readField? tags m head "gz_header_s" "os" = some v) ∧
    (∃ v, readField? tags m head "gz_header_s" "hcrc" = some v) ∧
    (∃ ep elen, readField? tags m head "gz_header_s" "extra" = some ep ∧
      (ep ≠ .null → readNatField? tags m head "gz_header_s" "extra_len" = some elen) ∧
      (ep = .null ∨ (Readable m ep (elen % 65536) ∧ DisjointFrom ep owned))) ∧
    (∃ np, readField? tags m head "gz_header_s" "name" = some np ∧ OptCString m np ∧ DisjointFrom np owned) ∧
    (∃ cp, readField? tags m head "gz_header_s" "comment" = some cp ∧ OptCString m cp ∧ DisjointFrom cp owned))

def HeaderDisjoint (tags : TypeEnv) (m : Mem) (head p : Val) : Prop :=
  PtrDisjoint head p ∧
  (∀ ep, readField? tags m head "gz_header_s" "extra" = some ep → PtrDisjoint ep p) ∧
  (∀ np, readField? tags m head "gz_header_s" "name" = some np → PtrDisjoint np p) ∧
  (∀ cp, readField? tags m head "gz_header_s" "comment" = some cp → PtrDisjoint cp p)

def InflateHeaderReady (tags : TypeEnv) (owned : BlockSet) (m : Mem) (head : Val) : Prop :=
  TypedCell tags m head (.structTy "gz_header_s") ∧ DisjointFrom head owned ∧
  (∃ ep emax np nmax cp cmax,
    readField? tags m head "gz_header_s" "extra" = some ep ∧
    (ep ≠ .null → readNatField? tags m head "gz_header_s" "extra_max" = some emax) ∧
    readField? tags m head "gz_header_s" "name" = some np ∧
    (np ≠ .null → readNatField? tags m head "gz_header_s" "name_max" = some nmax) ∧
    readField? tags m head "gz_header_s" "comment" = some cp ∧
    (cp ≠ .null → readNatField? tags m head "gz_header_s" "comm_max" = some cmax) ∧
    (ep = .null ∨ (Writable m ep emax ∧ DisjointFrom ep owned)) ∧
    (np = .null ∨ (Writable m np nmax ∧ DisjointFrom np owned)) ∧
    (cp = .null ∨ (Writable m cp cmax ∧ DisjointFrom cp owned)) ∧
    PtrDisjoint head ep ∧ PtrDisjoint head np ∧ PtrDisjoint head cp ∧
    PtrDisjoint ep np ∧ PtrDisjoint ep cp ∧ PtrDisjoint np cp)
def DeflateDictionaryLength (tags : TypeEnv) (m : Mem) (st : Val) (wsize : Nat) : Nat :=
  let field := fun f => (readNatField? tags m st "internal_state" f).getD 0
  min wsize (field "strstart" + field "lookahead")

def DictWritable (tags : TypeEnv) (owned : BlockSet) (m : Mem) (strm dict : Val) (isDeflate : Bool) : Prop :=
  let st := (readField? tags m strm "z_stream_s" "state").getD .null
  let field := fun tag name => (readNatField? tags m st tag name).getD 32768
  let size := min (if isDeflate then DeflateDictionaryLength tags m st (field "internal_state" "w_size")
                   else field "inflate_state" "whave") 32768
  dict = .null ∨ (DisjointFrom dict owned ∧
    SeparatedSlices dict size strm (sizeofTy tags (.structTy "z_stream_s")) ∧
    Writable m dict size)

def StreamInitPost (tags : TypeEnv) (m m' : Mem) (strm : Val) (isDeflate : Bool) : Prop :=
  TypedCell tags m' strm (.structTy "z_stream_s") ∧
  readNatField? tags m' strm "z_stream_s" "total_in" = some 0 ∧
  readNatField? tags m' strm "z_stream_s" "total_out" = some 0 ∧
  (∀ f ∈ ["next_in", "avail_in", "next_out", "avail_out"],
    readField? tags m' strm "z_stream_s" f = readField? tags m strm "z_stream_s" f) ∧
  ∃ sb blk, (m.blocks sb).isNone = true ∧ m'.blocks sb = some blk ∧ blk.kind = .heap ∧
    readField? tags m' strm "z_stream_s" "state" = some (.ptr sb 0) ∧
    if isDeflate then readField? tags m' (.ptr sb 0) "internal_state" "gzhead" = some .null
    else readField? tags m' (.ptr sb 0) "inflate_state" "head" = some .null ∧
      readNatField? tags m' (.ptr sb 0) "inflate_state" "wsize" = some 0

def StreamResetPost (tags : TypeEnv) (m m' : Mem) (strm : Val) (isDeflate : Bool) : Prop :=
  TypedCell tags m' strm (.structTy "z_stream_s") ∧
  readNatField? tags m' strm "z_stream_s" "total_in" = some 0 ∧
  readNatField? tags m' strm "z_stream_s" "total_out" = some 0 ∧
  (∀ f ∈ ["state", "next_in", "avail_in", "next_out", "avail_out"],
    readField? tags m' strm "z_stream_s" f = readField? tags m strm "z_stream_s" f) ∧
  ∃ sb, PtrBlock strm ≠ some sb ∧ readField? tags m' strm "z_stream_s" "state" = some (.ptr sb 0) ∧
    if isDeflate then readField? tags m' (.ptr sb 0) "internal_state" "gzhead" = some .null
    else readField? tags m' (.ptr sb 0) "inflate_state" "head" = some .null ∧
      readNatField? tags m' (.ptr sb 0) "inflate_state" "wsize" = some 0

def StreamStepPost (tags : TypeEnv) (m m' : Mem) (strm : Val) (isDeflate : Bool) : Prop :=
  strm = .null ∨
  (TypedCell tags m' strm (.structTy "z_stream_s") ∧
    (∃ ti, readNatField? tags m' strm "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? tags m' strm "z_stream_s" "total_out" = some to_) ∧
    readField? tags m' strm "z_stream_s" "state" = readField? tags m strm "z_stream_s" "state" ∧
    (∃ nIn nIn' avIn avIn' nOut nOut' avOut avOut',
      readField? tags m strm "z_stream_s" "next_in" = some nIn ∧
      readNatField? tags m strm "z_stream_s" "avail_in" = some avIn ∧
      readField? tags m' strm "z_stream_s" "next_in" = some nIn' ∧
      readNatField? tags m' strm "z_stream_s" "avail_in" = some avIn' ∧
      readField? tags m strm "z_stream_s" "next_out" = some nOut ∧
      readNatField? tags m strm "z_stream_s" "avail_out" = some avOut ∧
      readField? tags m' strm "z_stream_s" "next_out" = some nOut' ∧
      readNatField? tags m' strm "z_stream_s" "avail_out" = some avOut' ∧
      avIn' ≤ avIn ∧ avOut' ≤ avOut ∧ PtrBlock nIn' = PtrBlock nIn ∧ PtrBlock nOut' = PtrBlock nOut ∧
      (avIn' = 0 ∨ Readable m' nIn' avIn') ∧ (avOut' = 0 ∨ Writable m' nOut' avOut') ∧
      ∃ sb, PtrBlock strm ≠ some sb ∧ readField? tags m' strm "z_stream_s" "state" = some (.ptr sb 0) ∧
        if isDeflate then
          readField? tags m' (.ptr sb 0) "internal_state" "gzhead" =
            readField? tags m (.ptr sb 0) "internal_state" "gzhead"
        else
          readField? tags m' (.ptr sb 0) "inflate_state" "head" =
            readField? tags m (.ptr sb 0) "inflate_state" "head" ∧
          ((0 < avOut ∨ readNatField? tags m (.ptr sb 0) "inflate_state" "wsize" = some 0 ∨
            Readable m nOut 0) →
           avOut' > 0 ∨ readNatField? tags m' (.ptr sb 0) "inflate_state" "wsize" = some 0 ∨
            Readable m' nOut' 0)))

end Zlib.Spec
