import Endpoint
import CutSplitSA3.UniversalCut
import CutSplitSA3.DyadicSlopeAndTightness

/-!
# From the rational recurrence to actual interval maxima

All quantities refer to the closed shells of Energy, including zero parts.
Only the three interval laws are supplied to UniversalCut. The rational
witnesses below are exact lifts, including the attained maximum.
-/
set_option autoImplicit false
namespace IntervalBridge
open Extremal Finset Triple
open CutSplitSA3.UniversalCut CutSplitSA3.DyadicSlopeAndTightness
variable {k : ℕ}

theorem laws (hk : 3 ≤ k) : APExtremal (r k) := by
  refine ⟨Extremal.mono k, Extremal.sub k, ?_⟩
  intro a b n ba h
  have aux := glue_tight hk (n-a-b) a b (by omega) (by omega)
  rwa [show n-a-b+a+b = n by omega] at aux

theorem cut (hk : 3 ≤ k) (j : ℕ) : Energy.L k j ≤ 31/40 := by
  obtain ⟨x,y,lo,_,eq⟩ := Energy.attains k j
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  have hr : 40 * ((r k x : ℝ) + r k y) ≤ 71 * (r k (x+y) : ℝ) := by
    exact_mod_cast universal_cut_thirty_one_fortieths (laws hk) x y
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  linarith only [hr]

private theorem liftLoss (k j : ℕ) : ∃ q : ℚ, (q : ℝ) = Energy.L k j := by
  obtain ⟨x,y,_,_,eq⟩ := Energy.attains k j
  refine ⟨((r k x : ℚ) + r k y) / r k (x+y) - 1, ?_⟩
  rw [eq]
  push_cast
  rfl

private theorem castSum (f : ℕ → ℚ) (h : ℕ) :
    (sumRat f h : ℝ) = ∑ i ∈ range h, (f i : ℝ) := by
  induction h with
  | zero => simp [sumRat]
  | succ h ih => rw [sumRat, Rat.cast_add, ih, sum_range_succ]

private theorem qle {x y : ℚ} (h : (x : ℝ) ≤ (y : ℝ)) : x ≤ y := by
  exact_mod_cast h

private theorem qlt {x y : ℚ} (h : (x : ℝ) < (y : ℝ)) : x < y := by
  exact_mod_cast h

private theorem charge (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 71/40 + (337/50) *
      ∑ i ∈ range h, (2 * Moment.d k (a+i) / (4 - Moment.d k (a+i))) := by
  let D : ℕ → ℚ := fun i => 2 - (r k (2^(a+i+1)) : ℚ) / r k (2^(a+i))
  let B : ℕ → ℚ := fun i => (budget hk (2^(a+i)) : ℚ) / r k (2^(a+i))
  have hD (i : ℕ) : (D i : ℝ) = Moment.d k (a+i) := by
    unfold D Moment.d
    push_cast
    rfl
  have hB (i : ℕ) : (B i : ℝ) = b hk (a+i) := by
    unfold B b
    push_cast
    rfl
  choose L hL using fun i : ℕ => liftLoss k (a+i)
  have rbound := nonlinear_telescoping_337_50 h D B L
    (fun i => qle (by rw [Rat.cast_zero, hD]; exact Moment.d_nonneg hk _))
    (fun i => qlt (by push_cast; rw [hD]; exact d_lt hk _))
    (fun i => qle (by rw [Rat.cast_zero, hB]; exact (b_bounds hk _).1))
    (fun i => qle (by rw [Rat.cast_one, hB]; exact (b_bounds hk _).2))
    (fun i => qle (by
      push_cast
      rw [hD, hB, hB, ← Nat.add_assoc]
      exact normalized hk _))
    (fun i => qle (by push_cast; rw [hL]; exact cut hk _))
    (fun i => qle (by rw [Rat.cast_add, hL, hB, hD]; exact (envelope hk _).2))
  have realBound := (Rat.cast_le (K := ℝ)).mpr rbound
  rw [Rat.cast_add, Rat.cast_mul, castSum, castSum] at realBound
  push_cast at realBound
  simpa only [hD, hL] using realBound

private theorem totalCharge (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, (2 * Moment.d k (a+i) / (4 - Moment.d k (a+i))) ≤
      Energy.delta k a h := by
  unfold Energy.delta
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    have p := log_lower hk (a+h)
    unfold ell at p
    linarith only [ih, p]

theorem interval (hk : 3 ≤ k) (a h : ℕ) :
    Energy.delta k a h ≤ ∑ i ∈ range h, Energy.L k (a+i) ∧
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 71/40 + (337/50)*Energy.delta k a h := by
  refine ⟨Energy.lower hk a h, ?_⟩
  linarith only [charge hk a h, totalCharge hk a h]

theorem issueTwo (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 71/40 + 14*Energy.delta k a h := by
  linarith only [(interval hk a h).2, Triple.nonneg hk a h]

#print axioms laws
#print axioms cut
#print axioms interval
#print axioms issueTwo
end IntervalBridge
