module
public import CutSplitSA3

@[expose] public section


namespace Challenge

open CutSplitSA3.UniversalCut
open CutSplitSA3.DyadicSlopeAndTightness
open CutSplitSA3.SA3AndLasserre23

/-- 1. Universal All-`Nat` Cut Bound (`40*(r x + r y) ≤ 71*r(x+y)`, shattering `Pair.lean`'s `4/5`
    to `31/40 = 0.775`) and Simultaneous World-Record Dyadic Split Telescoping (`71/40 + (337/50)*Δ`)! -/
theorem universal_cut_and_dyadic_record :
    (∀ (r : Nat → Nat), APExtremal r → ∀ x y : Nat, 40 * (r x + r y) ≤ 71 * r (x + y)) ∧
    (∀ (N : Nat) (d b l : Nat → Rat),
      (∀ j, 0 ≤ d j) → (∀ j, d j < 2) → (∀ j, 0 ≤ b j) → (∀ j, b j ≤ 1) →
      (∀ j, (2 - d j) * b (j + 1) ≤ b j + 2 * d j) →
      (∀ j, l j ≤ 31 / 40) → (∀ j, l j ≤ b j + d j) →
      sumRat l N ≤ 71 / 40 + (337 / 50) * sumRat (fun j => 2 * d j / (4 - d j)) N) := by
  sorry

/-- 2. Universal Nonlinear Lower Bound (`19897/2960` at cap `31/40`), Universal Scalar Intercept
    Tightness (`1 + α`), `SA_3` 12-Triple Zero-Sum Cancellation, and `L_3^+(Z_23) < L_2^+(Z_23)`! -/
theorem tightness_sa3_and_lasserre23 :
    (∀ (Φ : Rat → Rat) (C : Rat),
      (∀ d b c l : Rat,
        0 ≤ d → d < 2 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
        (2 - d) * c ≤ b + 2 * d → l ≤ 31 / 40 → l ≤ b + d →
        l ≤ Φ b - Φ c + C * (2 * d / (4 - d))) →
      (19897 : Rat) / 2960 ≤ C) ∧
    (∀ A Q m : Nat, A * 2 ^ m + Q * geomTailSum m + Q = (Q + A) * 2 ^ m) ∧
    (refined12TripleCoeffs.foldl (· + ·) 0 = 0) ∧
    (23 * (320047651484154131256 : Nat) * 1000000 < 6025724 * 1221612038034493144412) := by
  sorry

end Challenge
