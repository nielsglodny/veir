// RUN: not lake env veir-interpret --ctree %s 2>&1 | filecheck %s

// An SMT command outside of an `smt.solver` fails.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> i32}> ({
    %x = "smt.declare_fun"() : () -> !smt.bool
    %c1 = "arith.constant"() <{value = 1 : i32}> : () -> i32
    "func.return"(%c1) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: error: failed to interpret module
