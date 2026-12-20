module

@[expose] public section

/-! # Arithmetic checks on supplied integers

These computations verify coefficient cancellation, a gap width and
cross-products. They do not construct primal or dual solutions, prove
positive semidefiniteness, or certify an optimization hierarchy separation.
The historical declaration names are retained for compatibility. -/

namespace CutSplitSA3.SA3AndLasserre23

/-- Twelve supplied signed coefficients. -/
def refined12TripleCoeffs : List Int :=
  [112, -24, -8, -8, -16, -120, -252, -10, 112, -122, 168, 168]

/-- Length, two cancellations and the arithmetic for 7776/20165 − 952/2475. -/
theorem sa3_refined_12triple_and_gap_exact :
    refined12TripleCoeffs.length = 12 ∧
    refined12TripleCoeffs.foldl (· + ·) 0 = 0 ∧
    (8 : Int) + 8 - 16 = 0 ∧
    (7776 : Nat) * 2475 - 952 * 20165 = 48520 ∧
    (20165 : Nat) * 2475 = 49908375 ∧
    (48520 : Nat) * 9981675 = 9704 * 49908375 := by
  decide

/-- Locate the supplied ratio 23A/B strictly between 6.025723 and 6.025724 and check a subtraction. -/
theorem lasserre3_z23_strict_separation :
    let A : Nat := 320047651484154131256
    let B : Nat := 1221612038034493144412
    23 * A * 1000000 < 6025724 * B ∧
    6025723 * B < 23 * A * 1000000 ∧
    (6920849 : Nat) - 6025724 = 895125 := by
  decide

/-- Three strict numerical comparisons. No claim about priority follows. -/
theorem wave3_dyadic_slope_and_intercept_world_records :
    (337 : Nat) * 72240 < 487729 * 50 ∧
    (337 : Nat) * 25 < 169 * 50 ∧
    (71 : Nat) * 5 < 9 * 40 := by
  decide

end CutSplitSA3.SA3AndLasserre23
