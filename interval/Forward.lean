import IntervalCut

/-! # Forward bounds for the split loss of progression-free intervals

The theorem Forward.block applies to closed shells including both endpoints.
The import comes from the pinned rounded cuts study in the Dossier.
-/

/- A short interval of totals, compared with the maximum at a fixed base length.
The half-up rounding argument follows the rounded_cuts library. -/
set_option autoImplicit false
namespace Forward
open MeshCut
variable {r : Nat → Nat}

set_option maxHeartbeats 1800000 in
private theorem zone0 (hr : Laws r) (x y m : Nat)
    (hx : 32 * x ≤ 17 * m) (hy : 32 * y ≤ 20 * m) :
    13 * (r x + r y) ≤ 25 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 32) / 64
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 32 * t ≤ d * m) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * m + b * m = d * m := by rw [← Nat.add_mul, e]
    have hl : t ≤ g a + g b := by unfold g; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have join (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right m hle
    have he : 2 * (a * m) + b * m = c * m := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : g b ≤ g a := by unfold g; omega
    have h2 : 2 * g a + g b ≤ g c + 1 := by unfold g; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (split x 3 14 hx (by decide)))
        (Nat.mul_le_mul_left 4 (split x 4 13 hx (by decide))))
        (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 6 11 hx (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 7 (split y 8 12 hy (by decide)))
        (Nat.mul_le_mul_left 3 (split y 10 10 hy (by decide))))))
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 4 3 11 (by decide) (by decide)))
        (Nat.mul_le_mul_left 6 (join 11 10 32 (by decide) (by decide))))
        (Nat.add_le_add (Nat.mul_le_mul_left 7 (join 12 8 32 (by decide) (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 4 (join 13 6 32 (by decide) (by decide)))
        (Nat.mul_le_mul_left 2 (join 14 4 32 (by decide) (by decide)))))))
  have hn : f 32 = r m := by
    have e : g 32 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

set_option maxHeartbeats 1800000 in
private theorem zone1 (hr : Laws r) (x y m : Nat)
    (hx : 40 * x ≤ 22 * m) (hy : 40 * y ≤ 24 * m) :
    13 * (r x + r y) ≤ 25 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 40) / 80
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 40 * t ≤ d * m) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * m + b * m = d * m := by rw [← Nat.add_mul, e]
    have hl : t ≤ g a + g b := by unfold g; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have join (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right m hle
    have he : 2 * (a * m) + b * m = c * m := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : g b ≤ g a := by unfold g; omega
    have h2 : 2 * g a + g b ≤ g c + 1 := by unfold g; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 5 17 hx (by decide)))
        (Nat.mul_le_mul_left 4 (split x 6 16 hx (by decide))))
        (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 8 14 hx (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 7 (split y 8 16 hy (by decide)))
        (Nat.mul_le_mul_left 2 (split y 10 14 hy (by decide))))))
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (split y 12 12 hy (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 5 5 15 (by decide) (by decide)))
        (Nat.mul_le_mul_left 6 (join 14 12 40 (by decide) (by decide)))))
        (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 15 10 40 (by decide) (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 11 (join 16 8 40 (by decide) (by decide)))
        (Nat.mul_le_mul_left 4 (join 17 6 40 (by decide) (by decide)))))))
  have hn : f 40 = r m := by
    have e : g 40 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

set_option maxHeartbeats 1800000 in
private theorem zone2 (hr : Laws r) (x y m : Nat)
    (hx : 64 * x ≤ 36 * m) (hy : 64 * y ≤ 37 * m) :
    13 * (r x + r y) ≤ 25 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 64) / 128
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 64 * t ≤ d * m) (e : a+b=d) :
      r t ≤ f a + f b := by
    have he : a * m + b * m = d * m := by rw [← Nat.add_mul, e]
    have hl : t ≤ g a + g b := by unfold g; omega
    exact Nat.le_trans (hr.mono _ _ hl) (hr.sub _ _)
  have join (a b c : Nat) (hle : b ≤ a) (e : 2*a+b=c) :
      f a + f b ≤ f c := by
    have hb := Nat.mul_le_mul_right m hle
    have he : 2 * (a * m) + b * m = c * m := by rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have h1 : g b ≤ g a := by unfold g; omega
    have h2 : 2 * g a + g b ≤ g c + 1 := by unfold g; omega
    exact hr.pack _ _ _ h1 h2
  have total :=
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 9 27 hx (by decide)))
        (Nat.mul_le_mul_left 6 (split x 10 26 hx (by decide))))
        (Nat.add_le_add (Nat.mul_le_mul_left 3 (split x 18 18 hx (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 1 (split y 10 27 hy (by decide)))
        (Nat.mul_le_mul_left 6 (split y 12 25 hy (by decide))))))
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (split y 14 23 hy (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 9 9 27 (by decide) (by decide)))
        (Nat.mul_le_mul_left 6 (join 23 18 64 (by decide) (by decide)))))
        (Nat.add_le_add (Nat.mul_le_mul_left 6 (join 25 14 64 (by decide) (by decide)))
        (Nat.add_le_add (Nat.mul_le_mul_left 6 (join 26 12 64 (by decide) (by decide)))
        (Nat.mul_le_mul_left 7 (join 27 10 64 (by decide) (by decide)))))))
  have hn : f 64 = r m := by
    have e : g 64 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega


private theorem half (hr : Laws r) {x m : Nat} (h : 2*x ≤ m) :
    50 * r x ≤ 43 * r m := by
  have hh := MeshCut.cut hr x x
  have := hr.mono (x+x) m (by omega)
  omega

private theorem ordered (hr : Laws r) {x y m : Nat} (h : 8*(x+y) ≤ 9*m) (hxy : x ≤ y) :
    13 * (r x + r y) ≤ 25 * r m := by
  by_cases hbig : m ≤ y
  · have sub := hr.sub m (y-m)
    rw [Nat.add_sub_of_le hbig] at sub
    have p : r x + r (y-m) ≤ r (2*(x+(y-m))) := by
      by_cases q : x ≤ y-m
      · have := hr.pack (y-m) x (2*(x+(y-m))) q (by omega)
        omega
      exact hr.pack x (y-m) _ (by omega) (by omega)
    have := half hr (x := 2*(x+(y-m))) (m := m) (by omega)
    omega
  by_cases hs : 2*x ≤ m
  · have := half hr hs
    have := hr.mono y m (by omega)
    omega
  by_cases hc : 32*x ≤ 17*m
  · exact zone0 hr x y m hc (by omega)
  by_cases hd : 40*x ≤ 22*m
  · exact zone1 hr x y m hd (by omega)
  exact zone2 hr x y m (by omega) (by omega)

theorem short (hr : Laws r) {x y m : Nat} (h : 8*(x+y) ≤ 9*m) :
    13 * (r x + r y) ≤ 25 * r m := by
  by_cases hn : x ≤ y
  · exact ordered hr h hn
  have := ordered hr (x := y) (y := x) (m := m) (by omega) (by omega)
  omega

end Forward

/-! A future endpoint constrains the second and third shells.
The endpoint enters through subadditivity at several copies of the cut total.
-/
set_option autoImplicit false
namespace Forward
open Extremal Triple Finset Real
variable {k : ℕ}

theorem copies (k n j : ℕ) : r k (j*n) ≤ j * r k n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact le_trans (Extremal.sub k _ _) (Nat.add_le_add_right ih _)

theorem small (hk : 3 ≤ k) (m x y q : ℕ)
    (hs : 8*(x+y) ≤ (8*q+9)*m) :
    13 * (r k x + r k y) ≤ (13*q+25)*r k m := by
  induction q generalizing x y with
  | zero =>
    exact short (TwoCuts.laws hk) (by simpa using hs)
  | succ q ih =>
    rw [Nat.mul_succ, show 8*q+8+9=8*q+9+8 by omega, Nat.add_mul] at hs
    rw [Nat.mul_succ, show 13*q+13+25=13*q+25+13 by omega, Nat.add_mul]
    by_cases hx : m ≤ x
    · have h1 := ih (x-m) y (by omega)
      have h2 := Extremal.sub k (x-m) m
      rw [Nat.sub_add_cancel hx] at h2
      omega
    by_cases hy : m ≤ y
    · have h1 := ih x (y-m) (by omega)
      have h2 := Extremal.sub k (y-m) m
      rw [Nat.sub_add_cancel hy] at h2
      omega
    have h1 := Extremal.mono k x m (by omega)
    have h2 := Extremal.mono k y m (by omega)
    rw [Nat.add_mul (13*q) 25]
    omega

theorem padded (hk : 3 ≤ k) (m x y u : ℕ) (hu : x+y ≤ (u+2)*m) :
    r k x + r k y + r k ((u+2)*m) ≤ r k (x+y) + (u+3)*r k m := by
  have hcov : Covers k ((u+2)*m) ((u+3)*r k m) := by
    clear hu
    induction u with
    | zero =>
      change Covers k (2*m) ((2+1)*r k m)
      rw [Nat.succ_mul 2 (r k m)]
      exact cap_two hk m
    | succ i ih =>
      rw [show i+1+2 = (i+2)+1 by omega, show i+1+3 = (i+3)+1 by omega,
        Nat.succ_mul (i+2) m, Nat.succ_mul (i+3) (r k m)]
      exact extend ih (Nat.mul_le_mul_right _ (by omega))
  have h := hcov x y ((u+2)*m-(x+y)) (by omega)
  have v := Extremal.sub k (x+y) ((u+2)*m-(x+y))
  rw [Nat.add_sub_of_le hu] at v
  omega

theorem fill (k m n j p q : ℕ) (h : j*m ≤ p*n+q*m) :
    r k (j*m) ≤ p*r k n+q*r k m :=
  (Extremal.mono k _ _ h).trans ((Extremal.sub k _ _).trans
    (Nat.add_le_add (copies k n p) (copies k m q)))

theorem delta_add (k a i j : ℕ) :
    Energy.delta k a (i+j) = Energy.delta k a i + Energy.delta k (a+i) j := by
  unfold Energy.delta
  rw [Nat.cast_add, ← Nat.add_assoc]
  ring

theorem growth (hk : 3 ≤ k) (a H i : ℕ) (hi : i ≤ H) :
    (2:ℝ)^i * r k (2^a) * (1 - Energy.delta k a H) ≤ r k (2^i*2^a) := by
  have he := delta_add k a i (H-i)
  rw [Nat.add_sub_of_le hi] at he
  have he' : Energy.delta k a i ≤ Energy.delta k a H := by
    linarith only [he, Triple.nonneg hk (a+i) (H-i)]
  have hf := Moment.pos hk a
  have hg := Moment.pos hk (a+i)
  have hp : 0 < (2:ℝ)^i * r k (2^a) := by positivity
  have h := log_le_sub_one_of_pos (div_pos hg hp)
  rw [log_div hg.ne' hp.ne', log_mul (by positivity) hf.ne', log_pow] at h
  rw [Nat.mul_comm, ← pow_add]
  rw [mul_comm _ (1 - Energy.delta k a H)]
  apply (le_div_iff₀ hp).mp
  unfold Energy.delta at he' ⊢
  linarith only [h, he']


end Forward

/-! Two improved shell bounds from the endpoint at 64 times the initial length. -/
set_option autoImplicit false
namespace Forward
open Extremal Triple Finset Real
variable {k : ℕ}

theorem shell2 (hk : 3 ≤ k) (a H : ℕ) (h : 6 ≤ H)
    (hD : Energy.delta k a H ≤ 1/32) :
    Energy.L k (a+1) ≤ 8/17 + 3*Energy.delta k a H := by
  obtain ⟨x,y,lo,hi,eq⟩ := Energy.attains k (a+1)
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  rw [show (2:ℕ)^(a+1) = 2*2^a by ring] at lo
  rw [show (2:ℕ)^(a+1+1) = 4*2^a by ring] at hi
  have hd := Triple.nonneg hk a H
  have hf := (Moment.pos hk a).le
  have hdF := mul_nonneg hd hf
  have hs := mul_nonneg hdF (sub_nonneg.mpr hD)
  by_cases ht : 8*(x+y) ≤ 17*2^a
  · have u : (13:ℝ) * ((r k x : ℝ) + r k y) ≤ 38 * r k (2^a) := by
      exact_mod_cast small hk (2^a) x y 1 ht
    have v := growth hk a H 1 (by omega)
    norm_num at v
    have lb := v.trans (Nat.cast_le.mpr (Extremal.mono k _ _ lo))
    have pos : 0 ≤ 8/17 + 3*Energy.delta k a H + 1 := by positivity
    linarith only [u, mul_le_mul_of_nonneg_left lb pos, hdF, hs, hf]
  · have u : (r k x : ℝ) + r k y + r k (4*2^a) ≤
        (r k (x+y) : ℝ) + 5*r k (2^a) := by
      exact_mod_cast padded hk (2^a) x y 2 hi
    have w : (r k (64*2^a) : ℝ) ≤ 16*(r k (x+y) : ℝ)+30*r k (2^a) := by
      exact_mod_cast fill k (2^a) (x+y) 64 16 30 (by omega)
    have v := growth hk a H 2 (by omega)
    have z := growth hk a H 6 h
    norm_num at v z
    have lb : (2 + 1/8 - 4*Energy.delta k a H) * r k (2^a) ≤ (r k (x+y) : ℝ) := by
      linarith only [w,z]
    have pos : 0 ≤ 8/17 + 3*Energy.delta k a H := by positivity
    linarith only [u, v, mul_le_mul_of_nonneg_left lb pos, hdF, hs]

theorem shell4 (hk : 3 ≤ k) (a H : ℕ) (h : 6 ≤ H)
    (hD : Energy.delta k a H ≤ 1/32) :
    Energy.L k (a+2) ≤ 8/33 + 3*Energy.delta k a H := by
  obtain ⟨x,y,lo,hi,eq⟩ := Energy.attains k (a+2)
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  rw [show (2:ℕ)^(a+2) = 4*2^a by ring] at lo
  rw [show (2:ℕ)^(a+2+1) = 8*2^a by ring] at hi
  have hd := Triple.nonneg hk a H
  have hf := (Moment.pos hk a).le
  have hdF := mul_nonneg hd hf
  have hs := mul_nonneg hdF (sub_nonneg.mpr hD)
  by_cases ht : 8*(x+y) ≤ 33*2^a
  · have u : (13:ℝ) * ((r k x : ℝ) + r k y) ≤ 64 * r k (2^a) := by
      exact_mod_cast small hk (2^a) x y 3 ht
    have v := growth hk a H 2 (by omega)
    norm_num at v
    have lb := v.trans (Nat.cast_le.mpr (Extremal.mono k _ _ lo))
    have pos : 0 ≤ 8/33 + 3*Energy.delta k a H + 1 := by positivity
    linarith only [u, mul_le_mul_of_nonneg_left lb pos, hdF, hs, hf]
  · have u : (r k x : ℝ) + r k y + r k (8*2^a) ≤
        (r k (x+y) : ℝ) + 9*r k (2^a) := by
      exact_mod_cast padded hk (2^a) x y 6 hi
    have w : (r k (64*2^a) : ℝ) ≤ 8*(r k (x+y) : ℝ)+31*r k (2^a) := by
      exact_mod_cast fill k (2^a) (x+y) 64 8 31 (by omega)
    have v := growth hk a H 3 (by omega)
    have z := growth hk a H 6 h
    norm_num at v z
    have lb : (4 + 1/8 - 8*Energy.delta k a H) * r k (2^a) ≤ (r k (x+y) : ℝ) := by
      linarith only [w,z]
    have pos : 0 ≤ 8/33 + 3*Energy.delta k a H := by positivity
    linarith only [u, v, mul_le_mul_of_nonneg_left lb pos, hdF, hs]

end Forward

/-! The last shell retains a discount in short blocks. -/
set_option autoImplicit false
namespace Forward
open Extremal Triple Finset Real
variable {k : ℕ}

theorem one (k a : ℕ) : Energy.delta k a 1 = ell k a := by
  simp [Energy.delta, ell]

theorem doubledLoss (hk : 3 ≤ k) (a : ℕ) : Moment.d k a ≤ 2*ell k a := by
  simpa [Moment.d,ell] using LogBudget.telescope hk a 1

theorem shift (hk : 3 ≤ k) (a : ℕ) :
    2*b hk (a+1) ≤ b hk a + 6*ell k a := by
  linarith only [normalized hk a, doubledLoss hk a,
    mul_le_mul_of_nonneg_left (b_bounds hk (a+1)).2 (Moment.d_nonneg hk a)]

theorem peel (k a h : ℕ) :
    ∑ i ∈ range (h+1), Energy.L k (a+i) =
    (∑ i ∈ range h, Energy.L k (a+1+i)) + Energy.L k a := by
  rw [sum_range_succ', Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show a+(i+1) = a+1+i by omega]

theorem discount (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤
    2*(1-(1/2:ℝ)^h) * b hk a + 8 * Energy.delta k a h := by
  induction h generalizing a with
  | zero => simp [Energy.delta]
  | succ h ih =>
    have he := delta_add k a 1 h
    rw [one, Nat.add_comm 1 h] at he
    have hn : 0 ≤ ell k a := by
      rw [← one]
      exact Triple.nonneg hk a 1
    have hc : 0 ≤ 1-(1/2:ℝ)^h :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    rw [peel, pow_succ]
    linarith only [ih (a+1), he, (envelope hk a).2, doubledLoss hk a,
      mul_le_mul_of_nonneg_left (shift hk a) hc,
      mul_nonneg (show 0 ≤ (1/2:ℝ)^h by positivity) hn]

theorem brief (hk : 3 ≤ k) (a h : ℕ) (hh : h ≤ 4) :
    ∑ i ∈ range (h+1), Energy.L k (a+i) ≤
    94417/56100 + 14 * Energy.delta k a (h+1) := by
  have he := delta_add k a 1 h
  rw [one, Nat.add_comm 1 h] at he
  have hn : 0 ≤ ell k a := by
    rw [← one]
    exact Triple.nonneg hk a 1
  have hc : 2*(1-(1/2:ℝ)^h) ≤ 15/8 := by
    interval_cases h <;> norm_num
  rw [peel]
  linarith only [discount hk (a+1) h, he, hn, Triple.nonneg hk (a+1) h,
    (b_bounds hk a).2, shift hk a, TwoCuts.shell hk a,
    mul_le_mul_of_nonneg_right hc (b_bounds hk (a+1)).1]

end Forward

/-! A smaller additive constant at the fixed coefficient 14 for actual intervals. -/
set_option autoImplicit false
namespace Forward
open Extremal Triple Finset Real
variable {k : ℕ}

theorem long (hk : 3 ≤ k) (a t : ℕ) (h : 6 ≤ t+3)
    (hd : Energy.delta k a (t+3) ≤ 1/32) :
    ∑ i ∈ range (t+3), Energy.L k (a+i) ≤
    94417/56100 + 14 * Energy.delta k a (t+3) := by
  have s := shell2 hk a (t+3) h hd
  have u := shell4 hk a (t+3) h hd
  have he : Energy.delta k a (t+3) = ell k a + ell k (a+1) +
      ell k (a+2) + Energy.delta k (a+3) t := by
    rw [Nat.add_comm t 3, delta_add]
    unfold Energy.delta ell
    norm_num
    ring
  have h0 := shift hk a
  have h1 := shift hk (a+1)
  have h2 := shift hk (a+2)
  have n0 : 0 ≤ ell k a := by rw [← one]; exact Triple.nonneg hk a 1
  have n1 : 0 ≤ ell k (a+1) := by rw [← one]; exact Triple.nonneg hk _ 1
  have n2 : 0 ≤ ell k (a+2) := by rw [← one]; exact Triple.nonneg hk _ 1
  rw [peel, peel, peel]
  linarith only [he, h0, h1, h2, n0, n1, n2, (b_bounds hk a).2,
    TwoCuts.shell hk a, s, u, TwoCuts.tail_bound hk (a+3) t,
    Triple.nonneg hk (a+3) t, (b_bounds hk (a+3+t)).1]

/-- Closed dyadic shells. No hypothesis on the size of the drop or block. -/
theorem block (hk : 3 ≤ k) (a H : ℕ) :
    Energy.delta k a H ≤ ∑ i ∈ range H, Energy.L k (a+i) ∧
    ∑ i ∈ range H, Energy.L k (a+i) ≤
      94417/56100 + 14 * Energy.delta k a H := by
  refine ⟨Energy.lower hk a H, ?_⟩
  by_cases h : 6 ≤ H
  · by_cases hd : Energy.delta k a H ≤ 1/32
    · obtain ⟨t, rfl⟩ : ∃ t, H = t+3 := ⟨H-3, by omega⟩
      exact long hk a t h hd
    · linarith only [hd, (TwoCuts.block hk a H).2]
  cases H with
  | zero => norm_num [Energy.delta]
  | succ t => exact brief hk a t (by omega)

#print axioms short
#print axioms growth
#print axioms shell2
#print axioms shell4
#print axioms discount
#print axioms block
end Forward
