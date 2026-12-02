// RUN: not veir-opt %s 2>&1 | filecheck %s

// No SMT value may leave an `smt.solver`.

// CHECK: Error verifying input program: smt.solver: Expected results not to have an SMT sort
"builtin.module"() ({
  %r = "smt.solver"() ({
    %x = "smt.declare_fun"() : () -> !smt.bool
    "smt.yield"(%x) : (!smt.bool) -> ()
  }) : () -> !smt.bool
}) : () -> ()
