// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

// `smt.constant` holds a `BoolAttr`, and `smt.or` is variadic.

// CHECK: %{{.*}} = "smt.constant"() <{"value" = true}> : () -> !smt.bool
// CHECK-NEXT: %{{.*}} = "smt.constant"() <{"value" = false}> : () -> !smt.bool
// CHECK-NEXT: %{{.*}} = "smt.or"(%{{.*}}, %{{.*}}, %{{.*}}) : (!smt.bool, !smt.bool, !smt.bool) -> !smt.bool

"builtin.module"() ({
  %t = "smt.constant"() <{value = true}> : () -> !smt.bool
  %f = "smt.constant"() <{value = false}> : () -> !smt.bool
  %o = "smt.or"(%t, %f, %t) : (!smt.bool, !smt.bool, !smt.bool) -> !smt.bool
}) : () -> ()
