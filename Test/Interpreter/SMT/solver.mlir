// RUN: lake env veir-interpret --ctree %s | filecheck %s

// An `smt.solver` runs its body on its operands. Solvers with more free
// variables or checks are tested in `UnitTest/SMTSolver.lean`, as the CTree interpreter is slow on
// them.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> i32}> ({
    %c1 = "arith.constant"() <{value = 1 : i32}> : () -> i32
    %result = "smt.solver"(%c1) ({
    ^bb0(%x : i32):
      %y = "arith.addi"(%x, %x) : (i32, i32) -> i32
      "smt.yield"(%y) : (i32) -> ()
    }) : (i32) -> i32
    "func.return"(%result) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00000002#32]
