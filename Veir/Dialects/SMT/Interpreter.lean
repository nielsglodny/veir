module

public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir

/--
Interpret an `smt` operation on concrete values: a value of sort `!smt.bool` is a `Bool`.

A free variable has no value of its own: `smt.declare_fun` asks the enclosing `smt.solver` for
one, and `smt.assert` hands an assertion to that solver. `smt.solver` and `smt.check` run
regions, so `CTree.interpretOp` interprets them with `SMT.interpretSolverCTree` and
`SMT.interpretCheckCTree` instead. Here, and so in Puddle patterns, they fail.
-/
def SMT.interpretOpCTree {EIn : Type} {E : EIn → Type} [ErrorE -< E] [SmtE -< E]
    (opType : SMT) (operands : Array RuntimeValue) (mem : MemoryState) :
    CTree E FreezeC (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opType, operands.toList with
  | .not, [.smtBool x] => return (#[.smtBool !x], mem, none)
  | .eq, [.smtBool x, .smtBool y] => return (#[.smtBool (x == y)], mem, none)
  | .declare_fun, [] => do
    let x ← CTree.trigger (SubE := SmtE) .declare
    return (#[.smtBool x], mem, none)
  | .assert, [.smtBool holds] => do
    CTree.trigger (SubE := SmtE) (.assert holds)
    return (#[], mem, none)
  | .yield, _ => return (#[], mem, some (.return operands))
  | _, _ => fail

/--
`smt.solver` runs its body on its operands. `CTree.interpretRegion` hands the tree of a solver body
to a solver (`SMT.solve`), which decides the checks in it.
-/
def SMT.interpretSolverCTree {ctx : WfIRContext OpCode} (regions : Array RegionPtr)
    (operands : Array RuntimeValue) (mem : MemoryState) :
    RegionTree ctx MemoryState (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let [body] := regions.toList | fail
  if h : body.InBounds ctx.raw then
    let (mem, results) ← runRegion body operands mem
    return (results, mem, none)
  else
    fail

/-- `smt.check` runs its `sat` or `unsat` region, as the enclosing `smt.solver` answers. -/
def SMT.interpretCheckCTree {ctx : WfIRContext OpCode} (regions : Array RegionPtr) (mem : MemoryState) :
    RegionTree ctx MemoryState (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let [sat, _unknown, unsat] := regions.toList | fail
  let region := if ← CTree.trigger (SubE := SmtE) .check then sat else unsat
  if h : region.InBounds ctx.raw then
    let (mem, results) ← runRegion region #[] mem
    return (results, mem, none)
  else
    fail

end Veir
