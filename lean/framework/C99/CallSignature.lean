import C99.Semantics

namespace C99.Sem

mutual
private def typeDepth : CTy → Nat
  | .typedef _ t | .aligned _ t | .const_ t | .atomic t | .ptr t | .array t _
  | .bitField t _ _ | .vector t _ => 1 + typeDepth t
  | .fnPtr r ps _ => 1 + max (typeDepth r) (paramDepth ps)
  | .anonStruct fs | .anonUnion fs => 1 + fieldDepths fs
  | _ => 1
private def paramDepth : List CTy → Nat
  | [] => 0 | t :: ts => max (typeDepth t) (paramDepth ts)
private def fieldDepths : List (String × CTy) → Nat
  | [] => 0 | f :: fs => max (fieldDepth f) (fieldDepths fs)
private def fieldDepth : String × CTy → Nat | (_, t) => typeDepth t
end

private def signatureHead : CTy → CTy
  | .typedef n (.anonStruct fs) => .typedef n (.anonStruct fs)
  | .typedef n (.anonUnion fs) => .typedef n (.anonUnion fs)
  | .typedef _ t | .aligned _ t => signatureHead t
  | .const_ t => match signatureHead t with
    | .array e len => .array (.const_ e) len | .const_ u => .const_ u | u => .const_ u
  | t => t

/-- Compare parameter types after array adjustment and removal of top-level qualifiers.
Qualifiers below a pointer and nested callback prototypes are significant. Anonymous aggregates
require the same typedef and compatible fields. -/
private def compatibleType : Nat → Bool → CTy → CTy → Bool
  | 0, _, _, _ => false
  | n+1, param, a, b =>
    let cmp := compatibleType n
    let a := signatureHead a
    let b := signatureHead b
    match a, b with
    | .typedef x (.anonStruct fs), .typedef y (.anonStruct gs)
    | .typedef x (.anonUnion fs), .typedef y (.anonUnion gs) =>
      x == y && fs.length == gs.length && (fs.zip gs).all (fun (f, g) => f.1 == g.1 && cmp false f.2 g.2)
    | .const_ t, .const_ u => cmp param t u
    | .atomic t, .atomic u => cmp param t u
    | .const_ t, _ | .atomic t, _ => param && cmp true t b
    | _, .const_ u | _, .atomic u => param && cmp true a u
    | .array t l, .array u k => (param || l.isNone || k.isNone || l == k) && cmp false t u
    | .array t _, .ptr u | .ptr t, .array u _ => param && cmp false t u
    | .ptr t, .ptr u => cmp false t u
    | .fnPtr r ps v, .fnPtr s qs w =>
      v == w && cmp false r s && ps.length == qs.length && (ps.zip qs).all (fun (p, q) => cmp true p q)
    | .enumTy _ unsigned, .int k | .int k, .enumTy _ unsigned => k == (if unsigned then .u32 else .i32)
    | .bitField t w i, .bitField u x j => w == x && i == j && cmp false t u
    | .vector t l, .vector u k => l == k && cmp false t u
    | .void, .void | .bool, .bool | .vaList, .vaList => true
    | .int k, .int l => k == l
    | .flt k, .flt l => k == l
    | .structTy t, .structTy u | .unionTy t, .unionTy u => t == u
    | .enumTy t i, .enumTy u j => t == u && i == j
    | .int128 i, .int128 j => i == j
    | _, _ => false

def dispatchParameter (p : CTy) : CTy :=
  match p.unqual with
  | .array .. | .anonStruct .. | .anonUnion .. | .aligned .. | .atomic .. => p
  | t => t

/-- The type carried by the callee expression must be compatible with the resolved definition. -/
def internalCallCompatible (ty : CTy) (fn : FnDef) : Bool :=
  let ty := match ty.unqual with | .fnPtr r ps v => .fnPtr r (ps.map dispatchParameter) v | _ => ty
  let target := CTy.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic
  compatibleType (typeDepth ty + typeDepth target + 1) true ty target

def internalPrototypeOK (prog : Prog) (sym : String) : Bool :=
  match prog.fnProtos sym, prog.fns sym with
  | some (r, ps, v), some fn => internalCallCompatible (.fnPtr r ps v) fn
  | _, _ => false

def internalCallSignatureOK (prog : Prog) (cfg : PointerConfig) (s : RunState) : Bool :=
  match stepDet prog cfg s with
  | some (.callFn sym ty ..) => (prog.fns sym).all (internalCallCompatible ty)
  | _ => true

/-- A C step with internal call signatures checked. A mismatch has exactly one successor, UB. -/
def SignatureCheckedStep (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (s t : RunState) : Prop :=
  if internalCallSignatureOK prog cfg s then Step prog cfg ext s t else t = .ub

end C99.Sem
