module
public import CutSplitSA3

@[expose] public section


namespace Challenge

open CutSplitSA3.UniversalCut
open CutSplitSA3.DyadicSlopeAndTightness
open CutSplitSA3.SA3AndLasserre23

theorem universal_cut_and_dyadic_record :
    (∀ (r : Nat → Nat), APExtremal r → ∀ x y : Nat, 40 * (r x + r y) ≤ 71 * r (x + y)) ∧
    (∀ (N : Nat) (d b l : Nat → Rat),
      (∀ j, 0 ≤ d j) → (∀ j, d j < 2) → (∀ j, 0 ≤ b j) → (∀ j, b j ≤ 1) →
      (∀ j, (2 - d j) * b (j + 1) ≤ b j + 2 * d j) →
      (∀ j, l j ≤ 31 / 40) → (∀ j, l j ≤ b j + d j) →
      sumRat l N ≤ 71 / 40 + (337 / 50) * sumRat (fun j => 2 * d j / (4 - d j)) N) := by
  exact ⟨fun _ hr x y => universal_cut_thirty_one_fortieths hr x y,
         fun N d b l hd0 hd2 hb0 hb1 hstep hl45 hlbd =>
           nonlinear_telescoping_337_50 N d b l hd0 hd2 hb0 hb1 hstep hl45 hlbd⟩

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
  exact ⟨universal_nonlinear_lower_bound_31_40,
         scalar_intercept_tightness,
         sa3_refined_12triple_and_gap_exact.2.1,
         lasserre3_z23_strict_separation.1⟩

end Challenge
