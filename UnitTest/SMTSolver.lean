import Veir.Dialects.SMT.Solver
import Veir.Interpreter.CTreeRunner

/-! The solver of `smt.solver` on hand-written trees of solver bodies. -/

namespace SMTSolverTest

open Veir Veir.SMT CTree

private def declare : FunctionTree Bool := CTree.trigger (SubE := SmtE) SmtEIn.declare
private def assertThat (holds : Bool) : FunctionTree Unit :=
  CTree.trigger (SubE := SmtE) (.assert holds)
private def check : FunctionTree Bool := CTree.trigger (SubE := SmtE) SmtEIn.check

/-- Whether the solver on `body` returns `expected`. -/
private def solvesTo [DecidableEq α] (body : FunctionTree α) (expected : α) : Bool :=
  let tree : Tree α := CTree.interp (fun
    | .inl _ => fail
    | .inr e => CTree.trigger (SubE := SmtE ⊕ₑ (ErrorE ⊕ₑ UBE)) e)
    (solve body)
  match tree.run with
  | .ok result => result = expected
  | _ => false

-- `x` is satisfiable.
#guard solvesTo (do assertThat (← declare); check) true

-- `x ∧ ¬x` is unsatisfiable.
#guard solvesTo (do let x ← declare; assertThat x; assertThat !x; check) false

-- Incremental solving: `x` is satisfiable, until `¬x` is asserted as well.
#guard solvesTo
  (do let x ← declare; assertThat x; let r₁ ← check; assertThat !x; let r₂ ← check; return (r₁, r₂))
  (true, false)

-- The check of `x` is `sat` by the declarative definition: the assignment `[true]` is a witness.
example : isSat [] (do assertThat (← declare); check) = true := by
  simp only [isSat, decide_eq_true_eq]
  refine ⟨[true], .declare (k := fun x => assertThat x >>= fun _ => check) ?_ ?_⟩
  · simp [declare, CTree.trigger_def, CTree.bind_vis, unfold_vis]
  · refine .assert (k := fun _ => check) ?_ (.check (k := pure) ?_)
    · simp [assertThat, CTree.trigger_def, CTree.bind_vis, unfold_vis]
    · simp [check, CTree.trigger_def, unfold_vis]

end SMTSolverTest
