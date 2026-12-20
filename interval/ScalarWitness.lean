import Endpoint
import CutSplitSA3.DyadicSlopeAndTightness

/-! The sharp intercept for the rational recurrence at its proved slope.
The witness has zero charge and makes no realizability claim about finite sets. -/
set_option autoImplicit false
namespace ScalarWitness
open CutSplitSA3.DyadicSlopeAndTightness

def Valid (cap A C : ℚ) : Prop :=
  ∀ (N : ℕ) (d b l : ℕ → ℚ),
    (∀ j, 0 ≤ d j) → (∀ j, d j < 2) →
    (∀ j, 0 ≤ b j) → (∀ j, b j ≤ 1) →
    (∀ j, (2 - d j) * b (j + 1) ≤ b j + 2 * d j) →
    (∀ j, l j ≤ cap) → (∀ j, l j ≤ b j + d j) →
    sumRat l N ≤ A + C * sumRat (fun j => 2 * d j / (4 - d j)) N

def loss (cap : ℚ) : ℕ → ℚ
  | 0 => cap
  | n+1 => (1/2:ℚ)^(n+1)

theorem total (cap : ℚ) (n : ℕ) :
    sumRat (loss cap) (n+1) = 1 + cap - (1/2:ℚ)^n := by
  induction n with
  | zero => simp [sumRat,loss]
  | succ n ih =>
    rw [sumRat, ih, loss, pow_succ]
    ring

private theorem zeros (n : ℕ) : sumRat (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRat,ih,add_zero]

theorem necessary {cap A C : ℚ} (lo : 1/2 ≤ cap) (hi : cap ≤ 1)
    (h : Valid cap A C) : 1 + cap ≤ A := by
  by_contra! hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hs) (show (1/2:ℚ) < 1 by norm_num)
  have step (j : ℕ) : (1/2:ℚ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have u := h (n+1) (fun _ => 0) (fun j => (1/2:ℚ)^j) (loss cap)
    (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => by positivity) step
    (fun j => by rw [pow_succ]; linarith)
    (by
      intro j
      cases j with
      | zero => exact le_rfl
      | succ j =>
        rw [loss,pow_succ]
        linarith only [step j,lo])
    (by
      intro j
      cases j with
      | zero => simpa [loss] using hi
      | succ j => simp [loss])
  rw [total] at u
  simp only [mul_zero,zero_div,zeros,add_zero] at u
  linarith only [u,hn]

theorem fixedSlope (A : ℚ) : Valid (31/40) A (337/50) ↔ 71/40 ≤ A := by
  constructor
  · intro h
    linarith only [necessary (by norm_num) (by norm_num) h]
  · intro h N d b l hd hd' hb hb' step lc lb
    linarith only [h, nonlinear_telescoping_337_50 N d b l hd hd' hb hb' step lc lb]

theorem zeroSlope (A : ℚ) : ¬ Valid (31/40) A 0 := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*A)
  have sum (i : ℕ) : sumRat (fun _ => 1/2) i = (i:ℚ)/2 := by
    induction i with
    | zero => simp [sumRat]
    | succ i ih => rw [sumRat,ih,Nat.cast_succ]; ring
  have u := h n (fun _ => 1) (fun _ => 1) (fun _ => 1/2)
    (by intro j; norm_num) (by intro j; norm_num)
    (by intro j; norm_num) (by intro j; norm_num)
    (by intro j; norm_num) (by intro j; norm_num) (by intro j; norm_num)
  rw [sum,zero_mul,add_zero] at u
  linarith only [u,hn]

#print axioms total
#print axioms necessary
#print axioms fixedSlope
#print axioms zeroSlope
end ScalarWitness
