module

public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir

/--
Interpret an `smt` operation on concrete values: a value of sort `!smt.bool` is a `Bool`.

A free variable has no value of its own: `smt.declare_fun` asks the enclosing `smt.solver` for
one, and `smt.assert` hands an assertion to that solver. `smt.solver` and `smt.check` run
regions, so `CTree.interpretOp` interprets them with `SMT.interpretRegionOpCTree` instead. Here,
and so in Puddle patterns, they fail.
-/
def SMT.interpretOpCTree {EIn : Type} {E : EIn → Type} [ErrorE -< E] [SmtE -< E]
    (opType : SMT) (properties : SMT.propertiesOf opType) (operands : Array RuntimeValue)
    (mem : MemoryState) :
    CTree E FreezeC (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opType, properties, operands.toList with
  | .constant, (value : Bool), [] => return (#[.smtBool value], mem, none)
  | .not, _, [.smtBool x] => return (#[.smtBool !x], mem, none)
  | .or, _, inputs => do
    let some inputs := inputs.mapM (fun | .smtBool x => some x | _ => none) | fail
    return (#[.smtBool (inputs.any id)], mem, none)
  | .eq, _, [.smtBool x, .smtBool y] => return (#[.smtBool (x == y)], mem, none)
  | .declare_fun, _, [] => do
    let x ← CTree.trigger (SubE := SmtE) .declare
    return (#[.smtBool x], mem, none)
  | .assert, _, [.smtBool holds] => do
    CTree.trigger (SubE := SmtE) (.assert holds)
    return (#[], mem, none)
  | .yield, _, _ => return (#[], mem, some (.return operands))
  | _, _, _ => fail

/--
Interpret an `smt` operation with regions. `smt.solver` runs its body on its operands, which
`CTree.interpretRegion` hands to the solver (`SMT.solve`). `smt.check` runs its `sat` or `unsat`
region, as the enclosing solver answers.
-/
def SMT.interpretRegionOpCTree {ctx : WfIRContext OpCode} (opType : SMT) (regions : Array RegionPtr)
    (operands : Array RuntimeValue) (mem : MemoryState) :
    RegionTree ctx MemoryState (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let (region, values) ← match opType, regions.toList with
    | .solver, [body] => pure (body, operands)
    | .check, [sat, _unknown, unsat] => do
      let isSat ← CTree.trigger (SubE := SmtE) .check
      pure (if isSat then sat else unsat, #[])
    | _, _ => fail
  if h : region.InBounds ctx.raw then
    let (mem, results) ← runRegion region values mem
    return (results, mem, none)
  else
    fail

/-- Whether `region` is the body of an `smt.solver`. -/
def SMT.isSolverBody {ctx : WfIRContext OpCode} (region : RegionPtr) : Bool :=
  (region.getParent! ctx.raw).any (·.getOpType! ctx.raw == .smt .solver)

end Veir
