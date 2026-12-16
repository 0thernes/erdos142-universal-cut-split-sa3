module

@[expose] public section

/-!
# Pillar 20A: Universal All-`Nat` Shattering of `Pair.lean`'s `4/5` Cut Bound to `31/40`

Let `r : Nat → Nat` satisfy the three elementary structural laws common to EVERY
progression-free interval maximum `r_k(N)` (`k ≥ 3`):
  1. Monotonicity: `a ≤ b → r a ≤ r b`
  2. Subadditivity: `r (a + b) ≤ r a + r b`
  3. Tight gluing (`Gluing.lean`): `b ≤ a → 2*a + b ≤ n + 1 → r a + r b ≤ r n`

From these three laws alone — with ZERO Mathlib, ZERO `N ≥ N_0` threshold, and ZERO
floating-point arithmetic — we prove:
  - `doubling_mesh`: `∀ N, 160 * r N ≤ 137 * r (2 * N)` (self-contained 54-part mesh replay)
  - `universal_cut_thirty_one_fortieths`:
      `∀ x y : Nat, 40 * (r x + r y) ≤ 71 * r (x + y)`
    i.e., `L_j ≤ 31/40 = 0.775 < 4/5 = 0.800` (shattering `lab/three_part_splits/Pair.lean`
    and immediately shattering `dossier#2`'s open intercept `[3/5, 9/5]` from `9/5 = 1.800`
    down to `71/40 = 1.775`!).
-/

namespace CutSplitSA3.UniversalCut

/-- Structural axioms satisfied by `r_k : Nat → Nat` for EVERY `k ≥ 3`
    (cf. `lab/three_part_splits/Gluing.lean` and `SmallSide.lean`). -/
structure APExtremal (r : Nat → Nat) : Prop where
  mono : ∀ a b, a ≤ b → r a ≤ r b
  sub  : ∀ a b, r (a + b) ≤ r a + r b
  pack : ∀ a b n, b ≤ a → 2 * a + b ≤ n + 1 → r a + r b ≤ r n

variable {r : Nat → Nat}

theorem pieces (hr : APExtremal r) {a b c : Nat} (h : a ≤ b + c) :
    r a ≤ r b + r c :=
  Nat.le_trans (hr.mono a (b + c) h) (hr.sub b c)

set_option maxHeartbeats 800000 in
/-- Self-contained zero-Mathlib proof of the 54-part mesh doubling inequality
    `160 * r N ≤ 137 * r (2 * N)` for ALL `N : Nat`. -/
theorem doubling_mesh (hr : APExtremal r) (N : Nat) :
    160 * r N ≤ 137 * r (2 * N) := by
  let m := fun i : Nat => (i * N + 27) / 54
  let f := fun i : Nat => r (m i)
  have cut (a b : Nat) (e : a + b = 54) : f 54 ≤ f a + f b := by
    have he : a * N + b * N = 54 * N := by rw [← Nat.add_mul, e]
    have hm : m 54 ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (hr.mono _ _ hm) (hr.sub (m a) (m b))
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2 * a + b = c) : f a + f b ≤ f c := by
    have hmul := Nat.mul_le_mul_right N hle
    have he : 2 * (a * N) + b * N = c * N := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have hab : m b ≤ m a := by unfold m; omega
    have hlen : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact hr.pack _ _ _ hab hlen
  have twice : 4 * f 12 ≤ f 108 := by
    have h1 := pack 12 12 36 (by decide) (by decide)
    have h2 := pack 36 36 108 (by decide) (by decide)
    omega
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 32 22 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 36 18 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 45 9 (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 44 10 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 43 11 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 34 20 (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 42 12 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 30 24 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 41 13 (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (cut 28 26 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 40 14 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 11 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 14 9 37 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 10 38 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 37 34 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 43 22 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 45 18 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 44 20 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 38 32 108 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 42 24 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 39 30 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 24 (pack 40 28 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (pack 41 26 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 4 (pack 36 36 108 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 12 (pack 13 13 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 5 twice))))))
  have result : 160 * f 54 ≤ 137 * f 108 := by
    clear cut pack twice
    omega
  have h1 : m 54 = N := by unfold m; omega
  have h2 : m 108 = 2 * N := by unfold m; omega
  unfold f at result
  rwa [h1, h2] at result

/-- Offset inequality: cutting `y` at `m - t` is offset by gluing `(m - t, 2t)` inside `x + y`. -/
theorem offset (hr : APExtremal r) {x y m z u : Nat}
    (hm : m = (x + y) / 2) (hz : z = y - m) (hu : u = (x + y + 1 - m) / 3)
    (hxy : x ≤ y) {t : Nat} (ht : t ≤ u) :
    r y + r (2 * t) ≤ r (x + y) + r (t + z) := by
  have hp : r (m - t) + r (2 * t) ≤ r (x + y) := by
    by_cases hle : 2 * t ≤ m - t
    · exact hr.pack (m - t) (2 * t) (x + y) hle (by omega)
    · have hp' := hr.pack (2 * t) (m - t) (x + y) (by omega) (by omega)
      omega
  have hs : r y ≤ r (m - t) + r (t + z) := pieces hr (by omega)
  omega

/-- Ordered universal cut theorem (`x ≤ y`): `40 * (r x + r y) ≤ 71 * r (x + y)`.
    This shatters `Pair.lean`'s `5 * (r x + r y) ≤ 9 * r (x + y)` (`4/5 = 0.800`)
    down to `L_j ≤ 31/40 = 0.775` for EVERY `k ≥ 3` and EVERY `x ≤ y : Nat`! -/
theorem ordered_cut_thirty_one_fortieths (hr : APExtremal r) {x y : Nat} (hxy : x ≤ y) :
    40 * (r x + r y) ≤ 71 * r (x + y) := by
  let m := (x + y) / 2
  let z := y - m
  let u := (x + y + 1 - m) / 3
  have hm : m = (x + y) / 2 := rfl
  have hz : z = y - m := rfl
  have hu : u = (x + y + 1 - m) / 3 := rfl
  have hmx : 160 * r x ≤ 137 * r (x + y) :=
    Nat.le_trans (Nat.mul_le_mul_left 160 (hr.mono x m (by omega)))
      (Nat.le_trans (doubling_mesh hr m)
        (Nat.mul_le_mul_left 137 (hr.mono (2 * m) (x + y) (by omega))))
  have hmy : r y ≤ r (x + y) := hr.mono y (x + y) (by omega)
  -- Case 0: z = 0 (balanced cut => r x + r y ≤ 2*r m ≤ (137/80) * r(x+y) < 71/40)
  by_cases ze : z = 0
  · have hyx : r y ≤ r m := hr.mono y m (by omega)
    have hmm : 160 * r m ≤ 137 * r (x + y) :=
      Nat.le_trans (doubling_mesh hr m)
        (Nat.mul_le_mul_left 137 (hr.mono (2 * m) (x + y) (by omega)))
    have hrxm : r x ≤ r m := hr.mono x m (by omega)
    omega
  -- Case 1: 2 * z > x (wide gap => 2 * r x ≤ r(x+y) => r x + r y ≤ 3/2 * r(x+y))
  by_cases small : 2 * z ≤ x
  case neg =>
    have hp : r x + r x ≤ r (x + y) := hr.pack x x (x + y) (Nat.le_refl x) (by omega)
    omega
  have hg : r x + r (2 * z) ≤ r (x + y) := hr.pack x (2 * z) (x + y) small (by omega)
  -- Case 2: x ≤ 6 * z (=> r x ≤ 3 * r(2z) => 4 * r x ≤ 3 * r(x+y) => r x + r y ≤ 7/4 * r(x+y) < 71/40)
  by_cases c6 : x ≤ 6 * z
  · have h4 : r (4 * z) ≤ r (2 * z) + r (2 * z) := pieces hr (by omega)
    have h6 : r x ≤ r (4 * z) + r (2 * z) := pieces hr (by omega)
    omega
  have off := fun (t : Nat) (ht : t ≤ u) => offset hr hm hz hu hxy ht
  have h2z_dbl : 160 * r z ≤ 137 * r (2 * z) := doubling_mesh hr z
  have h3z : r (3 * z) ≤ r (2 * z) + r z := pieces hr (by omega)
  have h4z : r (4 * z) ≤ r (2 * z) + r (2 * z) := pieces hr (by omega)
  -- Case 3: 6 * z < x ≤ 8 * z (all-Nat bound ≤ 1.7419 < 71/40 = 1.775)
  by_cases c8 : x ≤ 8 * z
  · have ou : r y + r (2 * u) ≤ r (x + y) + r (u + z) := off u (Nat.le_refl u)
    have o2z : r y + r (4 * z) ≤ r (x + y) + r (3 * z) := by
      have h := off (2 * z) (by omega)
      rwa [show 2 * (2 * z) = 4 * z by omega, show 2 * z + z = 3 * z by omega] at h
    have huz : r (u + z) ≤ r (4 * z) := hr.mono _ _ (by omega)
    have hy4 : r y ≤ r (2 * u) + r (2 * u) := pieces hr (by omega)
    omega
  -- Case 4: 8 * z < x ≤ 11 * z (all-Nat bound ≤ 1.77125 < 71/40 = 1.775)
  by_cases c11 : x ≤ 11 * z
  · have ou : r y + r (2 * u) ≤ r (x + y) + r (u + z) := off u (Nat.le_refl u)
    have o3z : r y + r (6 * z) ≤ r (x + y) + r (4 * z) := by
      have h := off (3 * z) (by omega)
      rwa [show 2 * (3 * z) = 6 * z by omega, show 3 * z + z = 4 * z by omega] at h
    have o2z : r y + r (4 * z) ≤ r (x + y) + r (3 * z) := by
      have h := off (2 * z) (by omega)
      rwa [show 2 * (2 * z) = 4 * z by omega, show 2 * z + z = 3 * z by omega] at h
    have huz : r (u + z) ≤ r (5 * z) := hr.mono _ _ (by omega)
    have h56 : r (5 * z) ≤ r (6 * z) := hr.mono _ _ (by omega)
    have hy4 : r y ≤ r (2 * u) + r (2 * u) := pieces hr (by omega)
    have h3z_dbl : 160 * r (3 * z) ≤ 137 * r (6 * z) := by
      have h := doubling_mesh hr (3 * z)
      rwa [show 2 * (3 * z) = 6 * z by omega] at h
    have h6z : r (6 * z) ≤ r (4 * z) + r (2 * z) := pieces hr (by omega)
    omega
  -- Case 5: 11 * z < x ≤ 14 * z OR (z = 1 ∧ x = 15) (all-Nat bound ≤ 1.77125 < 71/40 = 1.775)
  by_cases c14 : x ≤ 14 * z ∨ (z = 1 ∧ x = 15)
  · have ou : r y + r (2 * u) ≤ r (x + y) + r (u + z) := off u (Nat.le_refl u)
    have o4z : r y + r (8 * z) ≤ r (x + y) + r (5 * z) := by
      have h := off (4 * z) (by omega)
      rwa [show 2 * (4 * z) = 8 * z by omega, show 4 * z + z = 5 * z by omega] at h
    have o3z : r y + r (6 * z) ≤ r (x + y) + r (4 * z) := by
      have h := off (3 * z) (by omega)
      rwa [show 2 * (3 * z) = 6 * z by omega, show 3 * z + z = 4 * z by omega] at h
    have o2z : r y + r (4 * z) ≤ r (x + y) + r (3 * z) := by
      have h := off (2 * z) (by omega)
      rwa [show 2 * (2 * z) = 4 * z by omega, show 2 * z + z = 3 * z by omega] at h
    have huz : r (u + z) ≤ r (6 * z) := hr.mono _ _ (by omega)
    have h56 : r (5 * z) ≤ r (6 * z) := hr.mono _ _ (by omega)
    have h4z_dbl : 160 * r (4 * z) ≤ 137 * r (8 * z) := by
      have h := doubling_mesh hr (4 * z)
      rwa [show 2 * (4 * z) = 8 * z by omega] at h
    have h3z_dbl : 160 * r (3 * z) ≤ 137 * r (6 * z) := by
      have h := doubling_mesh hr (3 * z)
      rwa [show 2 * (3 * z) = 6 * z by omega] at h
    have h2z_dbl4 : 160 * r (2 * z) ≤ 137 * r (4 * z) := by
      have h := doubling_mesh hr (2 * z)
      rwa [show 2 * (2 * z) = 4 * z by omega] at h
    have h6z : r (6 * z) ≤ r (4 * z) + r (2 * z) := pieces hr (by omega)
    have h8z : r (8 * z) ≤ r (4 * z) + r (4 * z) := pieces hr (by omega)
    have hy4 : r y ≤ r (2 * u) + r (2 * u) := pieces hr (by omega)
    omega
  -- Case 6: x > 14 * z and ¬(z = 1 ∧ x = 15) (=> 3-offset chain (u, b, a) gives ≤ 1.772917 < 71/40!)
  · let b := (u + z + 2) / 2
    let a := (b + z + 2) / 2
    have hb : b = (u + z + 2) / 2 := rfl
    have ha : a = (b + z + 2) / 2 := rfl
    have ou : r y + r (2 * u) ≤ r (x + y) + r (u + z) := off u (Nat.le_refl u)
    have ob : r y + r (2 * b) ≤ r (x + y) + r (b + z) := off b (by omega)
    have oa : r y + r (2 * a) ≤ r (x + y) + r (a + z) := off a (by omega)
    have hlink1 : r (u + z) ≤ r (2 * b) := hr.mono _ _ (by omega)
    have hlink2 : r (b + z) ≤ r (2 * a) := hr.mono _ _ (by omega)
    have hy_tight : r y ≤ r (2 * u) + r (2 * b) := pieces hr (by omega)
    have hbu : r (2 * b) ≤ r (2 * u) := hr.mono _ _ (by omega)
    have hhalf_len : 3 * (a + z) ≤ 2 * u + 1 := by
      have hu5 : 5 * z ≤ u := by omega
      have hu6 : 6 ≤ u := by omega
      by_cases hz4 : 4 ≤ z
      · omega
      · have hz123 : z = 1 ∨ z = 2 ∨ z = 3 := by omega
        rcases hz123 with hz1 | hz2 | hz3 <;> omega
    have hhalf : r (a + z) + r (a + z) ≤ r (2 * u) :=
      hr.pack (a + z) (a + z) (2 * u) (Nat.le_refl _) (by omega)
    omega

/-- Main Theorem 1: Unconditional symmetric universal cut bound shattering `Pair.lean`'s `4/5`:
    for EVERY `r` satisfying `APExtremal r` (in particular EVERY `r_k` for all `k ≥ 3`) and
    EVERY `x y : Nat`, `40 * (r x + r y) ≤ 71 * r (x + y)`, i.e. `L_j ≤ 31/40 = 0.775 < 4/5`. -/
theorem universal_cut_thirty_one_fortieths (hr : APExtremal r) (x y : Nat) :
    40 * (r x + r y) ≤ 71 * r (x + y) := by
  by_cases hxy : x ≤ y
  · exact ordered_cut_thirty_one_fortieths hr hxy
  · have h := ordered_cut_thirty_one_fortieths hr (show y ≤ x by omega)
    rw [Nat.add_comm y x, Nat.add_comm (r y) (r x)] at h
    exact h

/-- Corollary: Strict improvement over `Pair.lean`'s `4/5` (`31/40 < 4/5`) and `dossier#2`'s
    `9/5` intercept (`71/40 < 9/5`). -/
theorem strictly_beats_pair_and_dossier2 :
    (31 : Nat) * 5 < 4 * 40 ∧ (71 : Nat) * 5 < 9 * 40 := by
  decide

end CutSplitSA3.UniversalCut
