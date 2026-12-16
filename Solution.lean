/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — CutSplitSA3.
Discharges all 5 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import CutSplitSA3

@[expose] public section

namespace CutSplitSA3.Palomar

structure APExtremal (r : Nat → Nat) : Prop where
  mono : ∀ a b, a ≤ b → r a ≤ r b
  sub  : ∀ a b, r (a + b) ≤ r a + r b
  pack : ∀ a b n, b ≤ a → 2 * a + b ≤ n + 1 → r a + r b ≤ r n

def sumRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumRat f n + f n

def geomTailSum : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * geomTailSum n + 1

private theorem toCoreExt {r : Nat → Nat} (hr : APExtremal r) :
    CutSplitSA3.UniversalCut.APExtremal r where
  mono := hr.mono
  sub := hr.sub
  pack := hr.pack

private theorem sumRat_eq (f : Nat → Rat) :
    ∀ n, sumRat f n = CutSplitSA3.DyadicSlopeAndTightness.sumRat f n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRat, CutSplitSA3.DyadicSlopeAndTightness.sumRat, sumRat_eq f n]

private theorem geomTailSum_eq :
    ∀ n, geomTailSum n = CutSplitSA3.DyadicSlopeAndTightness.geomTailSum n
  | 0 => rfl
  | n + 1 => by
    simp only [geomTailSum, CutSplitSA3.DyadicSlopeAndTightness.geomTailSum, geomTailSum_eq n]

theorem target_doubling_mesh (r : Nat → Nat) (hr : APExtremal r) (N : Nat) :
    160 * r N ≤ 137 * r (2 * N) :=
  CutSplitSA3.UniversalCut.doubling_mesh (toCoreExt hr) N

theorem target_universal_cut_31_40 (r : Nat → Nat) (hr : APExtremal r) (x y : Nat) :
    40 * (r x + r y) ≤ 71 * r (x + y) :=
  CutSplitSA3.UniversalCut.universal_cut_thirty_one_fortieths (toCoreExt hr) x y

theorem target_nonlinear_telescoping_337_50 (N : Nat) (d b l : Nat → Rat)
    (hd0 : ∀ j, 0 ≤ d j) (hd2 : ∀ j, d j < 2)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (hstep : ∀ j, (2 - d j) * b (j + 1) ≤ b j + 2 * d j)
    (hl45 : ∀ j, l j ≤ 31 / 40)
    (hlbd : ∀ j, l j ≤ b j + d j) :
    sumRat l N ≤ 71 / 40 + (337 / 50) * sumRat (fun j => 2 * d j / (4 - d j)) N := by
  rw [sumRat_eq, sumRat_eq]
  exact CutSplitSA3.DyadicSlopeAndTightness.nonlinear_telescoping_337_50
    N d b l hd0 hd2 hb0 hb1 hstep hl45 hlbd

theorem target_universal_lower_bound_19897_2960 (Φ : Rat → Rat) (C : Rat)
    (hvalid : ∀ d b c l : Rat,
      0 ≤ d → d < 2 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      (2 - d) * c ≤ b + 2 * d → l ≤ 31 / 40 → l ≤ b + d →
      l ≤ Φ b - Φ c + C * (2 * d / (4 - d))) :
    (19897 : Rat) / 2960 ≤ C :=
  CutSplitSA3.DyadicSlopeAndTightness.universal_nonlinear_lower_bound_31_40 Φ C hvalid

theorem target_scalar_intercept_tightness (A Q m : Nat) :
    A * 2 ^ m + Q * geomTailSum m + Q = (Q + A) * 2 ^ m := by
  rw [geomTailSum_eq]
  exact CutSplitSA3.DyadicSlopeAndTightness.scalar_intercept_tightness A Q m

end CutSplitSA3.Palomar
