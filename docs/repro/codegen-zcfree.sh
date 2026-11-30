#!/bin/sh
# Reproduce the single-TU experiment from docs/CODEGEN-AUDIT.zh.md.
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p build
work=$(mktemp -d "$root/build/codegen-audit.XXXXXX")
echo "Audit output: $work"

python3 -IB scripts/translate-sweep.py --out "$work/translation" --obj --jobs 1 \
    --only /zlib/zutil.c zlib
# The sweep can exit zero with a failed row. Require exactly the requested TU.
awk -F '\t' 'END {exit !(NR == 1 && $1 == "zlib" && $2 == "zutil.c" && $4 == "ok" && $6 == "ok" && $8 == "ok")}' \
    "$work/translation/report.tsv"
cmp "$work/translation/zlib/zutil.gen.o" "$work/translation/zlib/zutil.ref.o"

# Isolate fresh declarations from the older Zlib.Code.Zutil imported by the proof.
sed -e 's/^namespace Zlib\.Zutil$/namespace AuditGen/' \
    -e 's/^end Zlib\.Zutil$/end AuditGen/' \
    "$work/translation/zlib/zutil.lean" > "$work/AuditGen.lean"

export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
compile_module() {
    lake env lean -DwarningAsError=true --root="$work" -o "$work/$1.olean" "$work/$1.lean"
}
compile_module AuditGen
cat > "$work/Inventory.lean" <<'LEAN'
import AuditGen

def main : IO Unit := do
  for item in AuditGen.zutilTU.items do
    if let .fnDef fn := item then IO.println fn.name
LEAN
lake env lean --run "$work/Inventory.lean" > "$work/functions.txt"

cat > "$work/AuditCode.lean" <<'LEAN'
import AuditGen
import C99.Logic.LibcSpecs

namespace AuditCode
open C99 C99.Sem C99.Logic C99.Proof

structure Entry (fn : FnDef) where
  contract : FnSpec
  signature : FnDefOK fn contract
LEAN

# Generate a typed declaration for each definition in the elaborated TU.
# This experiment supplies one reviewed contract. A missing contract stays explicit.
while IFS= read -r symbol
do
    if [ "$symbol" != zcfree ]; then
        printf '\ndef «%s» : Option (Entry AuditGen.«zutilTU_fn_%s») := none\n' \
            "$symbol" "$symbol" >> "$work/AuditCode.lean"
        continue
    fi
    cat >> "$work/AuditCode.lean" <<'LEAN'

abbrev body := AuditGen.zutilTU_fn_zcfree

def zcfree : Entry body where
  contract := {
    paramTys := body.params.map (·.ty)
    variadic := body.variadic
    retTy := body.retTy
    pre := fun _ args h => ∃ op ptr, args = [op, ptr] ∧
      ((ptr = .null ∧ h = PMem.empty) ∨ ∃ b sz, ptr = .ptr b 0 ∧ heapBlock b sz h)
    post := fun _ _ _ h => h = PMem.empty }
  signature := ⟨rfl, rfl, rfl⟩
LEAN
done < "$work/functions.txt"
echo 'end AuditCode' >> "$work/AuditCode.lean"

cat > "$work/AuditProof.lean" <<'LEAN'
import AuditCode
import Zlib.Proofs.Zutil.Ownership

namespace AuditProof
open C99 C99.Sem C99.Logic C99.Proof C99.Policy Zlib.ZutilSafety

example : AuditCode.zcfree.contract = zcfreeSpec := rfl

theorem zcfree_checked {prog : Prog} {ext : ExtHandler} {G : PMem}
    (linked : Linked prog) (n : Nat)
    (imports : TableValid prog strictC17 ext G (SpecTable.ofList [("free", freeSpec)]) n) :
    BodyValid prog strictC17 ext G n AuditCode.body.name AuditCode.body AuditCode.zcfree.contract :=
  zcfree_body_of_imports linked n imports

#print axioms zcfree_checked
end AuditProof
LEAN

compile_module AuditCode
compile_module AuditProof
lake env leanchecker --fresh AuditProof
echo 'zcfree: generated body and attached ownership contract passed fresh kernel replay.'
