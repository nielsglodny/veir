module

public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir.SMT

variable {α : Type}

/--
The declarative semantics of `smt.check`. `Run σ answers t`: if the `smt.declare_fun`s of `t` are
answered by the assignment `σ`, and its first checks by `answers`, all assertions of `t` hold until
it reaches its next check. That check is `sat` iff some assignment `σ` exists.
-/
inductive Run : List Bool → List Bool → FunctionTree α → Prop
  | tau {k} : t.unfold = .tau (.inl .c1) k → Run σ answers (k ()) → Run σ answers t
  | declare {k} : t.unfold = .vis (.inr (.inl .declare)) k → Run σ answers (k x) →
      Run (x :: σ) answers t
  | assert {k} : t.unfold = .vis (.inr (.inl (.assert true))) k → Run σ answers (k ()) →
      Run σ answers t
  | answer {k} : t.unfold = .vis (.inr (.inl .check)) k → Run σ answers (k a) →
      Run σ (a :: answers) t
  | check {k} : t.unfold = .vis (.inr (.inl .check)) k → Run [] [] t

/-- Search for an assignment, for `Run`, so that the interpreter can run. -/
partial def isSatImpl (answers : List Bool) (t : FunctionTree α) : Bool :=
  match t.unfold, answers with
  | .tau (.inl .c1) k, _ => isSatImpl answers (k ())
  | .vis (.inr (.inl .declare)) k, _ => isSatImpl answers (k false) || isSatImpl answers (k true)
  | .vis (.inr (.inl (.assert holds))) k, _ => holds && isSatImpl answers (k ())
  | .vis (.inr (.inl .check)) _, [] => true
  | .vis (.inr (.inl .check)) k, answer :: answers => isSatImpl answers (k answer)
  | _, _ => false

open Classical in
/-- Whether the next check of `body` after `answers` is `sat`. -/
@[implemented_by isSatImpl]
def isSat (answers : List Bool) (body : FunctionTree α) : Bool :=
  decide (∃ σ, Run σ answers body)

/--
The oracle that runs a solver body: it answers each check by `isSat`, keeping the answers so far
as its state. The body runs with all free variables `false`: no SMT value leaves a solver (the
verifier ensures this) or decides control flow, so its results do not depend on them. A body must
not call functions or make choices before a check, as `Run` does not step over them.
-/
def handle (body : FunctionTree α) :
    (e : _) → StateT (List Bool) FunctionTree ((CallE ⊕ₑ (SmtE ⊕ₑ (ErrorE ⊕ₑ UBE))) e)
  | .inr (.inl .declare) => return false
  | .inr (.inl (.assert _)) => return ()
  | .inr (.inl .check) => modifyGet fun answers =>
    let sat := isSat answers body
    (sat, answers ++ [sat])
  | e => StateT.lift (.vis e pure)

/-- Run a solver body, answering its checks. -/
def solve (body : FunctionTree α) : FunctionTree α :=
  StateT.run' (CTree.interp_state (handle body) body) []

/-- `solve` a solver body whose nested regions are requests `R`, which `runRegion` runs. -/
def solveRegion {RIn : Type} {R : RIn → Type}
    (runRegion :
      (r : RIn) → CTree (R ⊕ₑ (CallE ⊕ₑ (SmtE ⊕ₑ (ErrorE ⊕ₑ UBE)))) FreezeC (R r))
    (body : CTree (R ⊕ₑ (CallE ⊕ₑ (SmtE ⊕ₑ (ErrorE ⊕ₑ UBE)))) FreezeC α) :
    CTree (R ⊕ₑ (CallE ⊕ₑ (SmtE ⊕ₑ (ErrorE ⊕ₑ UBE)))) FreezeC α :=
  CTree.interp CTree.trigger (solve (CTree.interp_mrec runRegion body))

end Veir.SMT
