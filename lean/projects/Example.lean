import C99
import Example.Code.«bytes.c»

/-!
# Worked Example Project (`Example`)

A two-function C file (`upstream/bytes.c`) written in the `C99` DSL, with contracts on its
functions. Template for a new project on top of the `C99` framework: it imports nothing from
`Zlib`.
-/

namespace Example

/-- All translation units of the example (one file, no headers). -/
def allFiles : List C99.TU := [Example.Bytes.bytesTU]

/-- All public contracts written on `c_fn` declarations. -/
def allContracts : List (C99.FnContract Unit) := Example.Bytes.bytesTUContracts

end Example
