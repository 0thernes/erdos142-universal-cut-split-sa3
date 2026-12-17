import Forward

/-! # A uniform affine bound relative to a single base length
The four rows below are verified by adding natural number inequalities.
Grid rounding follows the Dossier rounded cuts argument. -/
set_option autoImplicit false
namespace AffineCut
open Extremal MeshCut
variable {k : ℕ}

set_option maxHeartbeats 2400000 in
theorem grid8 {r : ℕ → ℕ} (hr : Laws r) (x m : ℕ) (h : 8*x ≤ 4*m) :
    7 * r x ≤ 6 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 8) / 16
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 8 * t ≤ d * m) (e : a+b=d) :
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
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 1 3 h (by decide)))
      (Nat.mul_le_mul_left 3 (split x 2 2 h (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 1 1 3 (by decide) (by decide)))
      (Nat.mul_le_mul_left 6 (join 3 2 8 (by decide) (by decide)))))
  have hn : f 8 = r m := by
    have e : g 8 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

set_option maxHeartbeats 2400000 in
theorem grid9 {r : ℕ → ℕ} (hr : Laws r) (x m : ℕ) (h : 9*x ≤ 4*m) :
    4 * r x ≤ 3 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 9) / 18
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 9 * t ≤ d * m) (e : a+b=d) :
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
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 1 3 h (by decide)))
      (Nat.mul_le_mul_left 2 (join 1 1 3 (by decide) (by decide))))
      (Nat.mul_le_mul_left 3 (join 3 3 9 (by decide) (by decide))))
  have hn : f 9 = r m := by
    have e : g 9 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

set_option maxHeartbeats 2400000 in
theorem grid63 {r : ℕ → ℕ} (hr : Laws r) (x m : ℕ) (h : 63*x ≤ 34*m) :
    12 * r x ≤ 11 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 63) / 126
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 63 * t ≤ d * m) (e : a+b=d) :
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
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (split x 9 25 h (by decide)))
      (Nat.mul_le_mul_left 6 (split x 13 21 h (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (join 9 9 27 (by decide) (by decide)))
      (Nat.mul_le_mul_left 3 (join 21 21 63 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (join 25 13 63 (by decide) (by decide)))
      (Nat.mul_le_mul_left 2 (join 27 9 63 (by decide) (by decide)))))
  have hn : f 63 = r m := by
    have e : g 63 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

set_option maxHeartbeats 2400000 in
theorem grid120 {r : ℕ → ℕ} (hr : Laws r) (x m : ℕ) (h : 120*x ≤ 68*m) :
    34 * r x ≤ 33 * r m := by
  let g := fun a : Nat => (2 * (a * m) + 120) / 240
  let f := fun a => r (g a)
  have split (t a b : Nat) {d : Nat} (ht : 120 * t ≤ d * m) (e : a+b=d) :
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
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (split x 17 51 h (by decide)))
      (Nat.mul_le_mul_left 6 (split x 18 50 h (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (split x 20 48 h (by decide)))
      (Nat.mul_le_mul_left 3 (split x 21 47 h (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (split x 24 44 h (by decide)))
      (Nat.mul_le_mul_left 3 (split x 26 42 h (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (split x 32 36 h (by decide)))
      (Nat.mul_le_mul_left 2 (join 17 17 51 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (join 21 0 42 (by decide) (by decide)))
      (Nat.mul_le_mul_left 6 (join 42 36 120 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 6 (join 44 32 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 3 (join 47 26 120 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (join 48 24 120 (by decide) (by decide)))
      (Nat.mul_le_mul_left 6 (join 50 20 120 (by decide) (by decide))))
      (Nat.mul_le_mul_left 6 (join 51 18 120 (by decide) (by decide))))))
  have hn : f 120 = r m := by
    have e : g 120 = m := by unfold g; omega
    exact congrArg r e
  clear split join
  omega

end AffineCut

/-! An upper line for every length, including arguments larger than the base. -/
set_option autoImplicit false
namespace AffineCut
open Extremal Triple Finset
variable {k : ℕ}

theorem line (hk : 3 ≤ k) (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u)
    (e : (m:ℝ)*u = r k m) (x : ℕ) :
    (r k x : ℝ) ≤ x*u + (13/30)*r k m := by
  have hr := TwoCuts.laws hk
  have hf : (0:ℝ) ≤ r k m := by positivity
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases big : m ≤ x
    · have s : (r k x : ℝ) ≤ (r k (x-m) : ℝ) + r k m := by
        have a := Extremal.sub k (x-m) m
        rw [Nat.sub_add_cancel big] at a
        exact_mod_cast a
      have a := ih (x-m) (by omega)
      rw [Nat.cast_sub big] at a
      linarith only [a,s,e]
    have triple (t : ℕ) : 2*r k t ≤ r k (3*t) := by
      have p := hr.pack t t (3*t) le_rfl (by omega)
      omega
    by_cases sm : 9*x ≤ m
    · have a : (4:ℝ)*r k x ≤ r k m := by
        have j := hr.mono (3*(3*x)) m (by omega)
        have n : 4*r k x ≤ r k m := by
          have t := triple x
          have u' := triple (3*x)
          omega
        exact_mod_cast n
      linarith only [a,hf,mul_nonneg (Nat.cast_nonneg x) hu]
    by_cases sm1 : 3*x ≤ m
    · have a : (2:ℝ)*r k x ≤ r k m := by
        exact_mod_cast (triple x).trans (hr.mono _ _ sm1)
      have h : (m:ℝ) ≤ 9*x := by exact_mod_cast (show m ≤ 9*x by omega)
      linarith only [a,hf,e,mul_le_mul_of_nonneg_right h hu]
    by_cases sm9 : 9*x ≤ 4*m
    · have a : (4:ℝ)*r k x ≤ 3*(r k m : ℝ) := by
        exact_mod_cast grid9 hr x m sm9
      have h : (1:ℝ)*m ≤ 3*x := by exact_mod_cast (show 1*m ≤ 3*x by omega)
      linarith only [a,hf,e,mul_le_mul_of_nonneg_right h hu]
    by_cases sm8 : 8*x ≤ 4*m
    · have a : (7:ℝ)*r k x ≤ 6*(r k m : ℝ) := by
        exact_mod_cast grid8 hr x m sm8
      have h : (4:ℝ)*m ≤ 9*x := by exact_mod_cast (show 4*m ≤ 9*x by omega)
      linarith only [a,hf,e,mul_le_mul_of_nonneg_right h hu]
    by_cases sm63 : 63*x ≤ 34*m
    · have a : (12:ℝ)*r k x ≤ 11*(r k m : ℝ) := by
        exact_mod_cast grid63 hr x m sm63
      have h : (4:ℝ)*m ≤ 8*x := by exact_mod_cast (show 4*m ≤ 8*x by omega)
      linarith only [a,hf,e,mul_le_mul_of_nonneg_right h hu]
    by_cases sm120 : 120*x ≤ 68*m
    · have a : (34:ℝ)*r k x ≤ 33*(r k m : ℝ) := by
        exact_mod_cast grid120 hr x m sm120
      have h : (34:ℝ)*m ≤ 63*x := by exact_mod_cast (show 34*m ≤ 63*x by omega)
      linarith only [a,hf,e,mul_le_mul_of_nonneg_right h hu]
    have a : (r k x : ℝ) ≤ r k m := by
      exact_mod_cast hr.mono x m (by omega)
    have h : (68:ℝ)*m ≤ 120*x := by exact_mod_cast (show 68*m ≤ 120*x by omega)
    linarith only [a,e,mul_le_mul_of_nonneg_right h hu]

end AffineCut

/-! Filling a later endpoint by repeated copies and one exact remainder. -/
set_option autoImplicit false
namespace AffineCut
open Extremal Triple Finset
variable {k : ℕ}

theorem copies_gap (hk : 3 ≤ k) (m x y p N : ℕ) (hm : 0 < m)
    (hp : p*(x+y) ≤ N*m) :
    (p:ℝ) * ((r k x : ℝ) + r k y - r k (x+y)) + r k (N*m) ≤
    (N:ℝ)*r k m + (2*p+1)*(13/30)*(r k m : ℝ) := by
  let u : ℝ := (r k m : ℝ) / m
  have hu : 0 ≤ u := by unfold u; positivity
  have he : (m:ℝ)*u = r k m := by
    unfold u
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')
  have h := line hk m hm hu he
  let z := N*m-p*(x+y)
  have hz : p*(x+y)+z = N*m := Nat.add_sub_of_le hp
  have hz' : (p:ℝ)*(x+y)+z = (N:ℝ)*m := by exact_mod_cast hz
  have hn : (r k (N*m) : ℝ) ≤ (p:ℝ)*r k (x+y) + r k z := by
    have h₁ := Extremal.sub k (p*(x+y)) z
    rw [hz] at h₁
    exact_mod_cast h₁.trans (Nat.add_le_add_right (Forward.copies k (x+y) p) _)
  linarith only [hn, h z, congrArg (fun v : ℝ => v*u) hz',
    congrArg (fun v : ℝ => (N:ℝ)*v) he,
    mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left (h y) (Nat.cast_nonneg p)]

theorem charge {X Y Q D C s : ℝ} (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (hc : 0 ≤ C+s*D) (hs : C+s*D ≤ s-2)
    (h : X-Y ≤ C*Q+2*Q*D) (hy : Q*(1-D) ≤ Y) :
    X ≤ (C+s*D+1)*Y := by
  linarith only [h, mul_le_mul_of_nonneg_left hy hc,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hq hd)]

theorem shell (hk : 3 ≤ k) (a H j p : ℕ) (hj : j ≤ H) (hp : 0 < p)
    (e : 2^H = 2*p*2^j) (C s : ℝ)
    (eq : (2*(p:ℝ)+1)*(13/30) = C*p*2^j)
    (hc : 0 ≤ C+s*Energy.delta k a H) (hs : C+s*Energy.delta k a H ≤ s-2) :
    Energy.L k (a+j) ≤ C+s*Energy.delta k a H := by
  obtain ⟨x,y,lo,hi,att⟩ := Energy.attains k (a+j)
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  rw [att, sub_le_iff_le_add, div_le_iff₀ hn]
  have h1 : 2^j*2^a ≤ x+y := by rwa [← pow_add, Nat.add_comm]
  have h2 : p*(x+y) ≤ 2^H*2^a := by
    refine (Nat.mul_le_mul_left p hi).trans ?_
    rw [e,pow_succ,pow_add]
    exact le_of_eq (by ring)
  have v := copies_gap hk (2^a) x y p (2^H) (by positivity) h2
  have g := Forward.growth hk a H H le_rfl
  have l := (Forward.growth hk a H j hj).trans (Nat.cast_le.mpr (Extremal.mono k _ _ h1))
  have e' : (2:ℝ)^H = 2*p*2^j := by exact_mod_cast e
  push_cast at v
  rw [e'] at g v
  rw [eq] at v
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  rw [← mul_assoc, mul_comm (p:ℝ) (C+s*Energy.delta k a H+1), mul_assoc]
  apply charge (Q := (p:ℝ)*2^j*r k (2^a)) (by positivity) (Triple.nonneg hk a H) hc hs
  · linarith only [v,g]
  · linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg p)]

end AffineCut

/-! A geometrically discounted endpoint allowance with the smaller logarithmic coefficient. -/
set_option autoImplicit false
namespace AffineCut
open Extremal Triple Finset
variable {k : ℕ}

theorem discount (hk : 3 ≤ k) (a t : ℕ) :
    ∑ i ∈ range t, Energy.L k (a+i) ≤
    2*(1-(1/2:ℝ)^t)*b hk a + (168/25)*Energy.delta k a t := by
  induction t generalizing a with
  | zero => simp [Energy.delta]
  | succ t ih =>
    have he := Forward.delta_add k a 1 t
    rw [Forward.one, Nat.add_comm 1 t] at he
    have hn : 0 ≤ ell k a := by
      rw [← Forward.one]
      exact Triple.nonneg hk a 1
    have hc : 0 ≤ 1-(1/2:ℝ)^t :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hf : Energy.L k a ≤ b hk a + (168/25)*ell k a := by
      linarith only [(envelope hk a).2,Forward.doubledLoss hk a,hn]
    rw [Forward.peel,pow_succ]
    linarith only [ih (a+1),he,
      mul_le_mul_of_nonneg_left (TwoCuts.step hk a) hc,
      mul_le_mul_of_nonneg_left hf (show 0 ≤ (1/2:ℝ)^t by positivity)]

theorem tail (hk : 3 ≤ k) (a t : ℕ) :
    ∑ i ∈ range t, Energy.L k (a+3+i) ≤
    (1-(1/2:ℝ)^t)/4 + (168/25)*Energy.delta k a (t+3) := by
  have he : Energy.delta k a (t+3) = ell k a + ell k (a+1) +
      ell k (a+2) + Energy.delta k (a+3) t := by
    rw [Nat.add_comm t 3, Forward.delta_add]
    unfold Energy.delta ell
    norm_num
    ring
  have n0 : 0 ≤ ell k a := by rw [← Forward.one]; exact Triple.nonneg hk _ 1
  have n1 : 0 ≤ ell k (a+1) := by rw [← Forward.one]; exact Triple.nonneg hk _ 1
  have n2 : 0 ≤ ell k (a+2) := by rw [← Forward.one]; exact Triple.nonneg hk _ 1
  have hb : 2*b hk (a+3) ≤ 1/4 + 6*(ell k a + ell k (a+1) + ell k (a+2)) := by
    linarith only [Forward.shift hk a,Forward.shift hk (a+1),
      Forward.shift hk (a+2),(b_bounds hk a).2,n0,n1]
  have hc : 0 ≤ 1-(1/2:ℝ)^t :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  linarith only [discount hk (a+3) t, he,n0,n1,n2, mul_le_mul_of_nonneg_left hb hc,
    mul_nonneg (show 0 ≤ (1/2:ℝ)^t by positivity) (add_nonneg (add_nonneg n0 n1) n2)]

end AffineCut

/-! Joining the two shell bounds and the discounted remainder. -/
set_option autoImplicit false
namespace AffineCut
open Extremal Triple Finset
variable {k : ℕ}

theorem refined (hk : 3 ≤ k) (a t : ℕ) (hd : Energy.delta k a (t+3) ≤ 1/32) :
    ∑ i ∈ range (t+3), Energy.L k (a+i) ≤
      81/50 - (1/2:ℝ)^t/30 + (1783/150)*Energy.delta k a (t+3) := by
  have h := Triple.nonneg hk a (t+3)
  have hu : (1/2:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz : (1/2:ℝ)^t*2^t = 1 := by rw [← mul_pow]; norm_num
  have s := shell hk a (t+3) 1 (2*2^t) (by omega) (by positivity) (by ring)
    (13/30+(13/120)*(1/2:ℝ)^t) (8/3)
    (by push_cast; linarith only [hz]) (by positivity) (by linarith only [hd,hu])
  have u := shell hk a (t+3) 2 (2^t) (by omega) (by positivity) (by ring)
    (13/60+(13/120)*(1/2:ℝ)^t) (5/2)
    (by push_cast; linarith only [hz]) (by positivity) (by linarith only [hd,hu])
  rw [Forward.peel,Forward.peel,Forward.peel]
  linarith only [TwoCuts.shell hk a,s,u,tail hk a t]

/-- The actual interval maxima, with no condition on block length or density. -/
theorem block (hk : 3 ≤ k) (a H : ℕ) :
    Energy.delta k a H ≤ ∑ i ∈ range H, Energy.L k (a+i) ∧
    ∑ i ∈ range H, Energy.L k (a+i) ≤
      81/50 + (1783/150)*Energy.delta k a H := by
  refine ⟨Energy.lower hk a H, ?_⟩
  by_cases h : 3 ≤ H
  · by_cases hd : Energy.delta k a H ≤ 1/32
    · obtain ⟨t,rfl⟩ : ∃ t, H = t+3 := ⟨H-3,by omega⟩
      linarith only [refined hk a t hd,show 0 ≤ (1/2:ℝ)^t by positivity]
    · linarith only [hd,(TwoCuts.block hk a H).2]
  have hn := Triple.nonneg hk a H
  have hH : H ≤ 2 := by omega
  interval_cases H <;> simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero] <;>
    linarith only [hn,TwoCuts.shell hk a,TwoCuts.shell hk (a+1)]

theorem slope14 (hk : 3 ≤ k) (a H : ℕ) :
    ∑ i ∈ range H, Energy.L k (a+i) ≤ 81/50 + 14 * Energy.delta k a H := by
  linarith only [(block hk a H).2,Triple.nonneg hk a H]

#print axioms line
#print axioms copies_gap
#print axioms shell
#print axioms discount
#print axioms refined
#print axioms block
#print axioms slope14
end AffineCut
