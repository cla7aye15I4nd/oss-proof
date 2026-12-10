import Core.Contract

/-!
# Lightweight Lean 4 Contract Syntax (`Core.Notation`)

Zero-TCB scoped syntactic sugar elaborating directly to `Core.FnContract` (definitionally equal
to the raw AST; zero parser code, zero external dependencies). Activate with
`import Core.Notation` and `open scoped Core.Notation` in contract files only.

Example:
```lean
def mainContract : Core.FnContract :=
  c_contract "main" (argc : int, argv : char**) -> int
    requires argc >= 0 && posix_argv(argc, argv)
    ensures  no_ub
```
-/

namespace Core.Notation

declare_syntax_cat c_ty
declare_syntax_cat c_term
declare_syntax_cat c_prop
declare_syntax_cat c_param

/-- C types in contract signatures. -/
scoped syntax "void" : c_ty
scoped syntax "bool" : c_ty
scoped syntax "char" : c_ty
scoped syntax "unsigned" "char" : c_ty
scoped syntax "int" : c_ty
scoped syntax "unsigned" : c_ty
scoped syntax "int64_t" : c_ty
scoped syntax "size_t" : c_ty
scoped syntax "const" c_ty : c_ty
scoped syntax c_ty "*" : c_ty
scoped syntax c_ty "**" : c_ty

scoped syntax "c_ty(" c_ty ")" : term
macro_rules
  | `(c_ty(void))          => `(Core.CTy.void)
  | `(c_ty(bool))          => `(Core.CTy.bool)
  | `(c_ty(char))          => `(Core.CTy.int .i8)
  | `(c_ty(unsigned char)) => `(Core.CTy.int .u8)
  | `(c_ty(int))           => `(Core.CTy.int .i32)
  | `(c_ty(unsigned))      => `(Core.CTy.int .u32)
  | `(c_ty(int64_t))       => `(Core.CTy.int .i64)
  | `(c_ty(size_t))        => `(Core.CTy.int .u64)
  | `(c_ty(const $t:c_ty)) => `(Core.CTy.const_ c_ty($t))
  | `(c_ty($t:c_ty *))     => `(Core.CTy.ptr c_ty($t))
  | `(c_ty($t:c_ty **))    => `(Core.CTy.ptr (Core.CTy.ptr c_ty($t)))

/-- Terms inside `requires` / `ensures` clauses. -/
scoped syntax ident : c_term
scoped syntax "result" : c_term
scoped syntax "NULL" : c_term
scoped syntax num : c_term
scoped syntax "-" num : c_term
scoped syntax "(" c_term ")" : c_term
scoped syntax:65 c_term:65 "+" c_term:66 : c_term
scoped syntax:65 c_term:65 "-" c_term:66 : c_term
scoped syntax:70 c_term:70 "*" c_term:71 : c_term

scoped syntax "c_term(" c_term ")" : term
macro_rules
  | `(c_term($x:ident))              => `($x)
  | `(c_term(result))                => `(Core.SpecTerm.ret)
  | `(c_term(NULL))                  => `(Core.SpecTerm.nullPtr)
  | `(c_term($n:num))                => `(Core.SpecTerm.intLit $n)
  | `(c_term(- $n:num))              => `(Core.SpecTerm.intLit (- ($n : Int)))
  | `(c_term(($t:c_term)))           => `(c_term($t))
  | `(c_term($a:c_term + $b:c_term)) => `(Core.SpecTerm.add c_term($a) c_term($b))
  | `(c_term($a:c_term - $b:c_term)) => `(Core.SpecTerm.sub c_term($a) c_term($b))
  | `(c_term($a:c_term * $b:c_term)) => `(Core.SpecTerm.mul c_term($a) c_term($b))

/-- Predicates inside `requires` / `ensures` clauses. -/
scoped syntax "no_ub" : c_prop
scoped syntax "always" : c_prop
scoped syntax "never" : c_prop
scoped syntax "(" c_prop ")" : c_prop
scoped syntax "!" c_prop:40 : c_prop
scoped syntax:35 c_prop:35 "&&" c_prop:36 : c_prop
scoped syntax:30 c_prop:30 "||" c_prop:31 : c_prop
scoped syntax:25 c_prop:26 "=>" c_prop:25 : c_prop
scoped syntax c_term "==" c_term : c_prop
scoped syntax c_term "!=" c_term : c_prop
scoped syntax c_term "<"  c_term : c_prop
scoped syntax c_term "<=" c_term : c_prop
scoped syntax c_term ">"  c_term : c_prop
scoped syntax c_term ">=" c_term : c_prop
scoped syntax "readable(" c_term "," c_term ")" : c_prop
scoped syntax "writable(" c_term "," c_term ")" : c_prop
scoped syntax "cstr(" c_term ")" : c_prop
scoped syntax "posix_argv(" c_term "," c_term ")" : c_prop

scoped syntax "c_prop(" c_prop ")" : term
macro_rules
  | `(c_prop(no_ub))                            => `(Core.SpecProp.tt)
  | `(c_prop(always))                           => `(Core.SpecProp.tt)
  | `(c_prop(never))                            => `(Core.SpecProp.ff)
  | `(c_prop(($p:c_prop)))                      => `(c_prop($p))
  | `(c_prop(!$p:c_prop))                       => `(Core.SpecProp.not c_prop($p))
  | `(c_prop($p:c_prop && $q:c_prop))           => `(Core.SpecProp.and c_prop($p) c_prop($q))
  | `(c_prop($p:c_prop || $q:c_prop))           => `(Core.SpecProp.or c_prop($p) c_prop($q))
  | `(c_prop($p:c_prop => $q:c_prop))           => `(Core.SpecProp.imp c_prop($p) c_prop($q))
  | `(c_prop($a:c_term == $b:c_term))           => `(Core.SpecProp.eq c_term($a) c_term($b))
  | `(c_prop($a:c_term != $b:c_term))           => `(Core.SpecProp.ne c_term($a) c_term($b))
  | `(c_prop($a:c_term <  $b:c_term))           => `(Core.SpecProp.lt c_term($a) c_term($b))
  | `(c_prop($a:c_term <= $b:c_term))           => `(Core.SpecProp.le c_term($a) c_term($b))
  | `(c_prop($a:c_term >  $b:c_term))           => `(Core.SpecProp.gt c_term($a) c_term($b))
  | `(c_prop($a:c_term >= $b:c_term))           => `(Core.SpecProp.ge c_term($a) c_term($b))
  | `(c_prop(readable($p:c_term, $n:c_term)))   => `(Core.SpecProp.readable c_term($p) c_term($n))
  | `(c_prop(writable($p:c_term, $n:c_term)))   => `(Core.SpecProp.writable c_term($p) c_term($n))
  | `(c_prop(cstr($p:c_term)))                  => `(Core.SpecProp.cstr c_term($p))
  | `(c_prop(posix_argv($a:c_term, $v:c_term))) => `(Core.SpecProp.posixArgv c_term($a) c_term($v))

/-- Parameter declaration `name : type`. -/
scoped syntax ident ":" c_ty : c_param

/-- Internal helper binding parameter identifiers to `Core.SpecTerm.param idx name`. -/
scoped syntax "c_bind_params(" num "," c_param,* "=>" term ")" : term
macro_rules
  | `(c_bind_params($_:num, => $body:term)) => `($body)
  | `(c_bind_params($i:num, $x:ident : $_:c_ty => $body:term)) =>
    let nameLit := Lean.Syntax.mkStrLit x.getId.toString
    `(let $x : Core.SpecTerm := Core.SpecTerm.param $i $nameLit; $body)
  | `(c_bind_params($i:num, $x:ident : $_:c_ty, $rest:c_param,* => $body:term)) =>
    let nameLit := Lean.Syntax.mkStrLit x.getId.toString
    let nextIdx := Lean.Syntax.mkNumLit (toString (i.getNat + 1))
    `(let $x : Core.SpecTerm := Core.SpecTerm.param $i $nameLit
      c_bind_params($nextIdx, $rest,* => $body))

scoped syntax "c_param_names(" c_param,* ")" : term
macro_rules
  | `(c_param_names()) => `(([] : List String))
  | `(c_param_names($x:ident : $_:c_ty)) =>
    let nameLit := Lean.Syntax.mkStrLit x.getId.toString
    `([$nameLit])
  | `(c_param_names($x:ident : $_:c_ty, $rest:c_param,*)) =>
    let nameLit := Lean.Syntax.mkStrLit x.getId.toString
    `($nameLit :: c_param_names($rest,*))

scoped syntax "c_param_tys(" c_param,* ")" : term
macro_rules
  | `(c_param_tys()) => `(([] : List Core.CTy))
  | `(c_param_tys($_:ident : $t:c_ty)) => `([c_ty($t)])
  | `(c_param_tys($_:ident : $t:c_ty, $rest:c_param,*)) => `(c_ty($t) :: c_param_tys($rest,*))

/-- Public function contract declaration elaborating directly to `Core.FnContract`. -/
scoped syntax "c_contract " str "(" c_param,* ")" " -> " c_ty
  " requires " c_prop " ensures " c_prop : term
macro_rules
  | `(c_contract $fn:str ($ps:c_param,*) -> $rty:c_ty requires $pre:c_prop ensures $post:c_prop) =>
    `(({ fnSym := ⟨none, $fn⟩
         paramNames := c_param_names($ps,*)
         paramTys := c_param_tys($ps,*)
         retTy := c_ty($rty)
         pre := c_bind_params(0, $ps,* => c_prop($pre))
         post := c_bind_params(0, $ps,* => c_prop($post)) } : Core.FnContract))

end Core.Notation
