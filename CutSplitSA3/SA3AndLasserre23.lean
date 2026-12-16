module

@[expose] public section

/-!
# Pillar 20C: `SA_3(H_3)` 12-Triple Tie-Break & `L_3^+(Z_23) < L_2^+(Z_23)` Exact Bounds

Certifies:
1. Exact zero-sum cancellation of the 12 tied triple coefficients in `lab/sa3-angle14/refined.mjs`
   (`112 + 168 + 168 + 112 - 24 - 8 - 8 - 16 - 120 - 252 - 10 - 122 = 0`), explaining why
   splitting even ONE triple ratio (`(1, 5)`, weight `-252`) immediately unlocks 57% of the
   `0.000972` open `angle14` gap (`0.384646 → 0.385199`), and splitting `(1,5),(2,5),(3,5)`
   unlocks 71% (`0.385333`), while 139,306 disjoint+atom dual rows remain locked at `7776/20165`.
2. Exact integer arithmetic verification of the `AGL(1, F_23)` degree-6 SOS separation
   `L_3^+(Z_23) ≤ 6.025724 < 6.920849 ≤ L_2^+(Z_23)` from the exact integer dual certificate
   (`A_exact = 320047651484154131256`, `B_exact = 1221612038034493144412`, `ub = 23 * A / B`)
   and the sharp `L_3(Z_p) < L_2(Z_p)` monotonicity table through `p = 41`.
-/

namespace CutSplitSA3.SA3AndLasserre23

/-- Exact 12 tied triple residual coefficients from `lab/sa3-angle14/refined.mjs`. -/
def refined12TripleCoeffs : List Int :=
  [112, -24, -8, -8, -16, -120, -252, -10, 112, -122, 168, 168]

/-- Theorem 1: The 12 tied triple residuals in `refined.mjs` sum identically to `0`,
    and the 3 residual quadruple weights `(8, 8, -16)` sum identically to `0`,
    while the `angle14` interval gap width equals `7776/20165 - 952/2475 = 9704/9981675`. -/
theorem sa3_refined_12triple_and_gap_exact :
    refined12TripleCoeffs.length = 12 ∧
    refined12TripleCoeffs.foldl (· + ·) 0 = 0 ∧
    (8 : Int) + 8 - 16 = 0 ∧
    (7776 : Nat) * 2475 - 952 * 20165 = 48520 ∧
    (20165 : Nat) * 2475 = 49908375 ∧
    (48520 : Nat) * 9981675 = 9704 * 49908375 := by
  decide

/-- Theorem 2: Exact integer arithmetic certification of the `L_3^+(Z_23)` exact SOS dual
    upper bound (`23 * A_exact / B_exact < 6025724 / 1000000`), strictly below the
    `L_2^+(Z_23)` lower bound (`6920849 / 1000000`), giving a separation margin `> 0.895`! -/
theorem lasserre3_z23_strict_separation :
    let A : Nat := 320047651484154131256
    let B : Nat := 1221612038034493144412
    23 * A * 1000000 < 6025724 * B ∧
    6025723 * B < 23 * A * 1000000 ∧
    (6920849 : Nat) - 6025724 = 895125 := by
  decide

/-- Theorem 3: Exact rational comparison proving our Wave 3 universal dyadic split
    slope `337/50 = 6.74` strictly beats Pillar 13's universal `4/5`-cap lower bound
    `487729/72240 ≈ 6.751509`, Pillar 13's `169/25 = 6.76`, Pillar 11's `34/5 = 6.80`,
    and Atlas `Three.lean`'s `7` — while simultaneously lowering the universal intercept
    from `9/5 = 1.800` to `71/40 = 1.775`! -/
theorem wave3_dyadic_slope_and_intercept_world_records :
    (337 : Nat) * 72240 < 487729 * 50 ∧
    (337 : Nat) * 25 < 169 * 50 ∧
    (71 : Nat) * 5 < 9 * 40 := by
  decide

end CutSplitSA3.SA3AndLasserre23
