import BioProblems.Statements.SmallestBimolecularVerticalHopf

/-!
# Proofs for the Smallest Bimolecular Mass-Action System with a Vertical Andronov-Hopf Bifurcation

Complete machine-checked Lean 4 proofs for Murad Banaji, Balazs Boros, and Josef Hofbauer (2023),
*Applied Mathematics Letters* 143:108671, arXiv:2210.06119.
-/

open MeasureTheory Filter

namespace BioProblems.SmallestBimolecularVerticalHopf

/-! ### Helper algebraic square-root and complex-polynomial lemmas -/

private lemma eqX_sqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h3 : 0 < k3) (h4 : 0 < k4) :
    eqX k1 k2 k3 k4 = Real.sqrt k3 * Real.sqrt k4 / (Real.sqrt k1 * Real.sqrt k2) := by
  unfold eqX
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul h3.le, Real.sqrt_mul h1.le]

private lemma eqY_sqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h2 : 0 < k2) (h4 : 0 < k4) :
    eqY k1 k2 k3 k4 = Real.sqrt k1 * Real.sqrt k4 / (Real.sqrt k2 * Real.sqrt k3) := by
  unfold eqY
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul h1.le, Real.sqrt_mul h2.le]

private lemma eqZ_sqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h2 : 0 < k2) (h4 : 0 < k4) :
    eqZ k1 k2 k3 k4 = Real.sqrt k2 * Real.sqrt k4 / (Real.sqrt k1 * Real.sqrt k3) := by
  unfold eqZ
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul h2.le, Real.sqrt_mul h1.le]

private lemma alphaParam_sqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h3 : 0 < k3) (h4 : 0 < k4) :
    alphaParam k1 k2 k3 k4 = Real.sqrt k1 * Real.sqrt k3 * Real.sqrt k4 / Real.sqrt k2 := by
  unfold alphaParam
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul h1.le]

private lemma charA2_sqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h3 : 0 < k3) (h4 : 0 < k4) :
    charA2 k1 k2 k3 k4 = 2 * (Real.sqrt k1 * Real.sqrt k3 * Real.sqrt k4 / Real.sqrt k2) := by
  unfold charA2
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul h1.le]

private lemma charA0_sqrt_eq {k1 k2 k3 k4 : ℝ}
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4) :
    charA0 k1 k2 k3 k4 = 4 * (Real.sqrt k1 * Real.sqrt k2 * Real.sqrt k3 * Real.sqrt k4 ^ 3) := by
  unfold charA0
  have hsq : Real.sqrt (k4 ^ 3) = Real.sqrt k4 ^ 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have h4sq : Real.sqrt k4 ^ 2 = k4 := Real.sq_sqrt h4.le
    calc k4 ^ 3 = (Real.sqrt k4 ^ 2) ^ 3 := by rw [h4sq]
      _ = (Real.sqrt k4 ^ 3) ^ 2 := by ring
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul h1.le, hsq]

private lemma rhSqrt_eq {k1 k2 k3 k4 : ℝ} (h1 : 0 < k1) (h3 : 0 < k3) (h4 : 0 < k4) :
    Real.sqrt (k1 * k3 * k4 ^ 3 / k2) =
      Real.sqrt k1 * Real.sqrt k3 * Real.sqrt k4 ^ 3 / Real.sqrt k2 := by
  have hsq : Real.sqrt (k4 ^ 3) = Real.sqrt k4 ^ 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have h4sq : Real.sqrt k4 ^ 2 = k4 := Real.sq_sqrt h4.le
    calc k4 ^ 3 = (Real.sqrt k4 ^ 2) ^ 3 := by rw [h4sq]
      _ = (Real.sqrt k4 ^ 3) ^ 2 := by ring
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul h1.le, hsq]

private lemma cubic_re_im (a2 a1 a0 : ℝ) (lam : ℂ) :
    (lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ)).re =
      lam.re ^ 3 - 3 * lam.re * lam.im ^ 2 + a2 * (lam.re ^ 2 - lam.im ^ 2) + a1 * lam.re + a0 ∧
    (lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ)).im =
      lam.im * (3 * lam.re ^ 2 - lam.im ^ 2 + 2 * a2 * lam.re + a1) := by
  rcases lam with ⟨u, v⟩
  have h2 : (⟨u, v⟩ : ℂ) ^ 2 = ⟨u ^ 2 - v ^ 2, 2 * u * v⟩ := by
    rw [sq]; apply Complex.ext
    · simp; ring
    · simp; ring
  have h3 : (⟨u, v⟩ : ℂ) ^ 3 = ⟨u ^ 3 - 3 * u * v ^ 2, 3 * u ^ 2 * v - v ^ 3⟩ := by
    rw [pow_succ, h2]; apply Complex.ext
    · simp; ring
    · simp; ring
  rw [h3, h2]
  constructor
  · simp
  · simp; ring

private lemma cubic_unstable_root {a2 a1 a0 : ℝ}
    (ha2_pos : 0 < a2) (ha0_pos : 0 < a0) (hrh_neg : a2 * a1 - a0 < 0) :
    ∃ lam : ℂ, lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ) = 0 ∧ 0 < lam.re := by
  let P : ℝ → ℝ := fun u => 8 * u ^ 3 + 8 * a2 * u ^ 2 + 2 * (a2 ^ 2 + a1) * u + (a2 * a1 - a0)
  have hP0 : P 0 < 0 := by dsimp [P]; linarith
  set M : ℝ := 1 + |a2 ^ 2 + a1| + |a2 * a1 - a0|
  have hM1 : 1 ≤ M := by
    dsimp [M]; linarith [abs_nonneg (a2 ^ 2 + a1), abs_nonneg (a2 * a1 - a0)]
  have hPM : 0 < P M := by
    dsimp [P]
    have h1a : -|a2 ^ 2 + a1| ≤ a2 ^ 2 + a1 := neg_abs_le _
    have h2a : -|a2 * a1 - a0| ≤ a2 * a1 - a0 := neg_abs_le _
    have hM_ge_a : |a2 ^ 2 + a1| ≤ M := by
      dsimp [M]; linarith [abs_nonneg (a2 * a1 - a0)]
    have hM_ge_b : |a2 * a1 - a0| ≤ M := by
      dsimp [M]; linarith [abs_nonneg (a2 ^ 2 + a1)]
    have hM2 : M ≤ M ^ 2 := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_right hM1 (by linarith)
        _ = M ^ 2 := (sq M).symm
    have hM3 : M ^ 2 ≤ M ^ 3 := by
      calc M ^ 2 = 1 * M ^ 2 := (one_mul _).symm
        _ ≤ M * M ^ 2 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg M)
        _ = M ^ 3 := by ring
    have h_a : -2 * M ^ 2 ≤ 2 * (a2 ^ 2 + a1) * M := by
      have htmp := mul_le_mul_of_nonneg_right (by linarith : -M ≤ a2 ^ 2 + a1) (by linarith : (0 : ℝ) ≤ 2 * M)
      linarith
    have h_b : -M ^ 2 ≤ a2 * a1 - a0 := by linarith
    have h_c : 0 ≤ 8 * a2 * M ^ 2 := by positivity
    have h_d : 0 < M ^ 2 := by positivity
    linarith
  have hPcont : ContinuousOn P (Set.Icc 0 M) := by dsimp [P]; fun_prop
  obtain ⟨u0, ⟨hu0_lo, _⟩, hPu0⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M) hPcont ⟨hP0.le, hPM.le⟩
  have hu0_pos : 0 < u0 := lt_of_le_of_ne hu0_lo (fun h => by rw [← h] at hPu0; linarith)
  set W : ℝ := 3 * u0 ^ 2 + 2 * a2 * u0 + a1
  by_cases hW : 0 ≤ W
  · refine ⟨⟨u0, Real.sqrt W⟩, ?_, hu0_pos⟩
    obtain ⟨hcre, hcim⟩ := cubic_re_im a2 a1 a0 ⟨u0, Real.sqrt W⟩
    have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
    apply Complex.ext
    · rw [hcre, hsqW, Complex.zero_re]
      have hPu0' : 8 * u0 ^ 3 + 8 * a2 * u0 ^ 2 + 2 * (a2 ^ 2 + a1) * u0 + (a2 * a1 - a0) = 0 := hPu0
      dsimp [W]
      linear_combination -hPu0'
    · rw [hcim, hsqW, Complex.zero_im]
      dsimp [W]
      ring
  · push Not at hW
    let Q : ℝ → ℝ := fun u => u ^ 3 + a2 * u ^ 2 + a1 * u + a0
    have hQ0 : 0 < Q 0 := by dsimp [Q]; linarith
    have hQu0 : Q u0 < 0 := by
      have hQid : Q u0 = (3 * u0 + a2) * W - P u0 := by dsimp [Q, P, W]; ring
      rw [hQid, hPu0, sub_zero]
      exact mul_neg_of_pos_of_neg (by linarith) hW
    have hQcont : ContinuousOn Q (Set.Icc 0 u0) := by dsimp [Q]; fun_prop
    obtain ⟨r0, ⟨hr0_lo, _⟩, hQr0⟩ := intermediate_value_Icc' hu0_pos.le hQcont ⟨hQu0.le, hQ0.le⟩
    have hr0_pos : 0 < r0 := lt_of_le_of_ne hr0_lo (fun h => by rw [← h] at hQr0; linarith)
    refine ⟨(r0 : ℂ), ?_, by simp [hr0_pos]⟩
    have hQr0C : ((r0 ^ 3 + a2 * r0 ^ 2 + a1 * r0 + a0 : ℝ) : ℂ) = 0 := by exact_mod_cast hQr0
    push_cast at hQr0C
    exact hQr0C

/-! ### Theorem 1: Unique Positive Equilibrium and Routh-Hurwitz Spectral Trichotomy -/

theorem solution_equilibrium_and_routh_hurwitz :
    StatementEquilibriumAndRouthHurwitz := by
  intro k1 k2 k3 k4 h1 h2 h3 h4
  set s1 := Real.sqrt k1
  set s2 := Real.sqrt k2
  set s3 := Real.sqrt k3
  set s4 := Real.sqrt k4
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr h2
  have hs3 : 0 < s3 := Real.sqrt_pos.mpr h3
  have hs4 : 0 < s4 := Real.sqrt_pos.mpr h4
  have hq1 : s1 ^ 2 = k1 := Real.sq_sqrt h1.le
  have hq2 : s2 ^ 2 = k2 := Real.sq_sqrt h2.le
  have hq3 : s3 ^ 2 = k3 := Real.sq_sqrt h3.le
  have hq4 : s4 ^ 2 = k4 := Real.sq_sqrt h4.le
  have hxs : eqX k1 k2 k3 k4 = s3 * s4 / (s1 * s2) := eqX_sqrt_eq h1 h3 h4
  have hys : eqY k1 k2 k3 k4 = s1 * s4 / (s2 * s3) := eqY_sqrt_eq h1 h2 h4
  have hzs : eqZ k1 k2 k3 k4 = s2 * s4 / (s1 * s3) := eqZ_sqrt_eq h1 h2 h4
  have ha2 : charA2 k1 k2 k3 k4 = 2 * (s1 * s3 * s4 / s2) := charA2_sqrt_eq h1 h3 h4
  have ha0 : charA0 k1 k2 k3 k4 = 4 * (s1 * s2 * s3 * s4 ^ 3) := charA0_sqrt_eq h1 h2 h3 h4
  have hrh : Real.sqrt (k1 * k3 * k4 ^ 3 / k2) = s1 * s3 * s4 ^ 3 / s2 := rhSqrt_eq h1 h3 h4
  have ha2_pos : 0 < charA2 k1 k2 k3 k4 := by rw [ha2]; positivity
  have ha0_pos : 0 < charA0 k1 k2 k3 k4 := by rw [ha0]; positivity
  have hrh_id :
      charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4 =
        2 * Real.sqrt (k1 * k3 * k4 ^ 3 / k2) * (k1 - k2 - k3) := by
    rw [ha2, ha0, hrh]; unfold charA1
    simp only [← hq1, ← hq2, ← hq3, ← hq4]
    field_simp [hs2.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Positive equilibrium, uniqueness, product, and hyperplane characterization
    refine ⟨by rw [hxs]; positivity, by rw [hys]; positivity, by rw [hzs]; positivity, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      constructor
      · rintro ⟨hox, hoy, hoz⟩
        unfold odeX at hox; unfold odeY at hoy; unfold odeZ at hoz
        have hxz : k1 * z = k2 * y := sub_eq_zero.mp ((mul_eq_zero.mp hox).resolve_left hx.ne')
        have hyz : k2 * x = k3 * z := sub_eq_zero.mp ((mul_eq_zero.mp hoy).resolve_left hy.ne')
        have hy_eq : y = k1 / k2 * z := by field_simp [h2.ne']; linarith
        have hx_eq : x = k3 / k2 * z := by field_simp [h2.ne']; linarith
        have hz_sq : z ^ 2 = eqZ k1 k2 k3 k4 ^ 2 := by
          have h12 : z * (-k3 * (k1 / k2 * z) - k1 * (k3 / k2 * z)) + 2 * k4 = 0 := by
            rw [← hx_eq, ← hy_eq]; exact hoz
          have h13 : k1 * k3 * z ^ 2 = k2 * k4 := by
            field_simp [h2.ne'] at h12
            linarith
          have h14 : eqZ k1 k2 k3 k4 ^ 2 = k2 * k4 / (k1 * k3) := by
            rw [hzs, div_pow, mul_pow, mul_pow, hq1, hq2, hq3, hq4]
          rw [h14]
          field_simp [h1.ne', h3.ne']
          linarith
        have hzeq : z = eqZ k1 k2 k3 k4 := by
          have hzpos : 0 < eqZ k1 k2 k3 k4 := by rw [hzs]; positivity
          nlinarith [sq_nonneg (z - eqZ k1 k2 k3 k4)]
        refine ⟨?_, ?_, hzeq⟩
        · rw [hx_eq, hzeq, hxs, hzs]
          simp only [← hq2, ← hq3]
          field_simp [hs1.ne', hs2.ne', hs3.ne']
        · rw [hy_eq, hzeq, hys, hzs]
          simp only [← hq1, ← hq2]
          field_simp [hs1.ne', hs2.ne', hs3.ne']
      · rintro ⟨rfl, rfl, rfl⟩
        unfold odeX odeY odeZ
        rw [hxs, hys, hzs]
        simp only [← hq1, ← hq2, ← hq3, ← hq4]
        refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hs1.ne', hs2.ne', hs3.ne']; ring)
    · rw [hxs, hys]
      simp only [← hq2, ← hq4]
      field_simp [hs1.ne', hs2.ne', hs3.ne']
    · have hcomb :
          eqX k1 k2 k3 k4 - eqY k1 k2 k3 k4 + eqZ k1 k2 k3 k4 =
            s4 / (s1 * s2 * s3) * (k2 + k3 - k1) := by
        rw [hxs, hys, hzs]
        simp only [← hq1, ← hq2, ← hq3]
        field_simp [hs1.ne', hs2.ne', hs3.ne']
        ring
      rw [hcomb]
      have hpos : s4 / (s1 * s2 * s3) ≠ 0 := by positivity
      constructor
      · intro h0
        have hsub : k2 + k3 - k1 = 0 := (mul_eq_zero.mp h0).resolve_left hpos
        linarith
      · intro heq; rw [heq]; ring
  · -- Part 2: Exact Jacobian determinant
    intro lam
    simp [eqJacobian, charA1, Matrix.det_fin_three]
    rw [hxs, hys, hzs, ha2, ha0]
    simp only [← hq1, ← hq2, ← hq3, ← hq4]
    field_simp [hs1.ne', hs2.ne', hs3.ne']
    ring
  · -- Part 3: Signs of a2, a0 and Routh-Hurwitz invariant
    exact ⟨ha2_pos, ha0_pos, hrh_id⟩
  · -- Part 4: k2 + k3 < k1 => all complex roots have negative real part
    intro hgt lam hroot
    have hrh_pos : 0 < charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4 := by
      rw [hrh_id]
      have hsqpos : 0 < Real.sqrt (k1 * k3 * k4 ^ 3 / k2) := by rw [hrh]; positivity
      exact mul_pos (mul_pos (by norm_num) hsqpos) (by linarith)
    have ha1_pos : 0 < charA1 k1 k2 k3 k4 := by
      unfold charA1; exact mul_pos (by linarith) h4
    by_contra hnot
    have hu : 0 ≤ lam.re := le_of_not_gt hnot
    set u := lam.re
    set v := lam.im
    obtain ⟨hcre, hcim⟩ := cubic_re_im (charA2 k1 k2 k3 k4) (charA1 k1 k2 k3 k4) (charA0 k1 k2 k3 k4) lam
    have hre' :
        u ^ 3 - 3 * u * v ^ 2 + charA2 k1 k2 k3 k4 * (u ^ 2 - v ^ 2) +
          charA1 k1 k2 k3 k4 * u + charA0 k1 k2 k3 k4 = 0 := by
      have := congrArg Complex.re hroot
      unfold charPolyC at this
      rw [hcre] at this
      simpa [u, v] using this
    have him' : v * (3 * u ^ 2 - v ^ 2 + 2 * charA2 k1 k2 k3 k4 * u + charA1 k1 k2 k3 k4) = 0 := by
      have := congrArg Complex.im hroot
      unfold charPolyC at this
      rw [hcim] at this
      simpa [u, v] using this
    rcases mul_eq_zero.mp him' with hv0 | hv2
    · rw [hv0] at hre'
      have ht1 : 0 ≤ u ^ 3 := by positivity
      have ht2 : 0 ≤ charA2 k1 k2 k3 k4 * u ^ 2 := by positivity
      have ht3 : 0 ≤ charA1 k1 k2 k3 k4 * u := by positivity
      linarith
    · have hv_sq : v ^ 2 = 3 * u ^ 2 + 2 * charA2 k1 k2 k3 k4 * u + charA1 k1 k2 k3 k4 := by linarith
      have hpoly :
          8 * u ^ 3 + 8 * charA2 k1 k2 k3 k4 * u ^ 2 +
            2 * (charA2 k1 k2 k3 k4 ^ 2 + charA1 k1 k2 k3 k4) * u +
            (charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4) = 0 := by
        linear_combination -(3 * u + charA2 k1 k2 k3 k4) * hv_sq - hre'
      have ht1 : 0 ≤ 8 * u ^ 3 := by positivity
      have ht2 : 0 ≤ 8 * charA2 k1 k2 k3 k4 * u ^ 2 := by positivity
      have ht3 : 0 ≤ 2 * (charA2 k1 k2 k3 k4 ^ 2 + charA1 k1 k2 k3 k4) * u := by positivity
      linarith
  · -- Part 5: Critical factorization at k1 = k2 + k3
    intro hcrit lam
    unfold charPolyC
    have ha1_crit : charA1 k1 k2 k3 k4 = 2 * k2 * k4 := by unfold charA1; rw [hcrit]; ring
    have ha0_crit : charA0 k1 k2 k3 k4 = charA2 k1 k2 k3 k4 * (2 * k2 * k4) := by
      have h0 : charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4 = 0 := by
        rw [hrh_id, hcrit]; ring
      rw [ha1_crit] at h0; linarith
    rw [ha1_crit, ha0_crit]
    push_cast
    ring
  · -- Part 6: k1 < k2 + k3 => existence of a complex root with positive real part
    intro hlt
    have hrh_neg : charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4 < 0 := by
      rw [hrh_id]
      have hsqpos : 0 < Real.sqrt (k1 * k3 * k4 ^ 3 / k2) := by rw [hrh]; positivity
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hsqpos) (by linarith)
    exact cubic_unstable_root ha2_pos ha0_pos hrh_neg

/-! ### Theorem 2: First Integral, Global Diffeomorphism Psi, and Hamiltonian Reduction -/

theorem solution_first_integral_and_diffeomorphism :
    StatementFirstIntegralAndDiffeomorphism := by
  intro k1 k2 k3 k4 h1 h2 h3 h4
  set s1 := Real.sqrt k1
  set s2 := Real.sqrt k2
  set s3 := Real.sqrt k3
  set s4 := Real.sqrt k4
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr h2
  have hs3 : 0 < s3 := Real.sqrt_pos.mpr h3
  have hs4 : 0 < s4 := Real.sqrt_pos.mpr h4
  have hq1 : s1 ^ 2 = k1 := Real.sq_sqrt h1.le
  have hq2 : s2 ^ 2 = k2 := Real.sq_sqrt h2.le
  have hq3 : s3 ^ 2 = k3 := Real.sq_sqrt h3.le
  have hq4 : s4 ^ 2 = k4 := Real.sq_sqrt h4.le
  have halpha : alphaParam k1 k2 k3 k4 = s1 * s3 * s4 / s2 := alphaParam_sqrt_eq h1 h3 h4
  have halpha_pos : 0 < alphaParam k1 k2 k3 k4 := by rw [halpha]; positivity
  have halpha_sq : alphaParam k1 k2 k3 k4 ^ 2 = k1 * k3 * k4 / k2 := by
    unfold alphaParam; exact Real.sq_sqrt (by positivity)
  have hlie : ∀ x y z : ℝ, 0 < x → 0 < y →
      (k2 * (x - y + z) + 2 * k2 * y - 2 * k4 / x) * odeX k1 k2 x y z +
      (-k2 * (x - y + z) + 2 * k2 * x - 2 * k4 / y) * odeY k2 k3 x y z +
      (k2 * (x - y + z)) * odeZ k1 k3 k4 x y z =
        2 * z * (k2 * x * y - k4) * (k1 - k2 - k3) := by
    intro x y z hx hy
    unfold odeX odeY odeZ
    field_simp [hx.ne', hy.ne']
    ring
  refine ⟨hlie, ?_, ?_, ?_, ?_⟩
  · -- Trajectory conservation of V at k1 = k2 + k3
    intro hcrit x y z hx hy hdx hdy hdz t
    have hVderiv : ∀ u : ℝ, HasDerivAt (fun s => firstIntegralV k2 k4 (x s) (y s) (z s)) 0 u := by
      intro u
      have h1d : HasDerivAt (fun s => x s - y s + z s)
          (odeX k1 k2 (x u) (y u) (z u) - odeY k2 k3 (x u) (y u) (z u) +
            odeZ k1 k3 k4 (x u) (y u) (z u)) u :=
        ((hdx u).sub (hdy u)).add (hdz u)
      have h1sq : HasDerivAt (fun s => k2 / 2 * (x s - y s + z s) ^ 2)
          (k2 * (x u - y u + z u) *
            (odeX k1 k2 (x u) (y u) (z u) - odeY k2 k3 (x u) (y u) (z u) +
              odeZ k1 k3 k4 (x u) (y u) (z u))) u :=
        ((h1d.pow 2).const_mul (k2 / 2)).congr_deriv (by ring)
      have hxy : HasDerivAt (fun s => x s * y s)
          (odeX k1 k2 (x u) (y u) (z u) * y u + x u * odeY k2 k3 (x u) (y u) (z u)) u :=
        (hdx u).mul (hdy u)
      have h2d : HasDerivAt (fun s => 2 * k2 * x s * y s)
          (2 * k2 * (odeX k1 k2 (x u) (y u) (z u) * y u + x u * odeY k2 k3 (x u) (y u) (z u))) u := by
        have h := hxy.const_mul (2 * k2)
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring)
      have h3d : HasDerivAt (fun s => 2 * k4 * Real.log (x s * y s))
          (2 * k4 * ((odeX k1 k2 (x u) (y u) (z u) * y u +
            x u * odeY k2 k3 (x u) (y u) (z u)) / (x u * y u))) u :=
        (hxy.log (mul_pos (hx u) (hy u)).ne').const_mul (2 * k4)
      have htot := (h1sq.add h2d).sub h3d
      show HasDerivAt (fun s => k2 / 2 * (x s - y s + z s) ^ 2 + 2 * k2 * x s * y s -
        2 * k4 * Real.log (x s * y s)) 0 u
      refine htot.congr_deriv ?_
      have hl := hlie (x u) (y u) (z u) (hx u) (hy u)
      have hxu : x u ≠ 0 := (hx u).ne'
      have hyu : y u ≠ 0 := (hy u).ne'
      have hcancel :
          k2 * (x u - y u + z u) *
              (odeX k1 k2 (x u) (y u) (z u) - odeY k2 k3 (x u) (y u) (z u) +
                odeZ k1 k3 k4 (x u) (y u) (z u)) +
            2 * k2 * (odeX k1 k2 (x u) (y u) (z u) * y u + x u * odeY k2 k3 (x u) (y u) (z u)) -
            2 * k4 * ((odeX k1 k2 (x u) (y u) (z u) * y u +
              x u * odeY k2 k3 (x u) (y u) (z u)) / (x u * y u)) =
          (k2 * (x u - y u + z u) + 2 * k2 * y u - 2 * k4 / x u) * odeX k1 k2 (x u) (y u) (z u) +
            (-k2 * (x u - y u + z u) + 2 * k2 * x u - 2 * k4 / y u) * odeY k2 k3 (x u) (y u) (z u) +
            (k2 * (x u - y u + z u)) * odeZ k1 k3 k4 (x u) (y u) (z u) := by
        field_simp [hxu, hyu]; ring
      rw [hcancel, hl, hcrit]; ring
    exact is_const_of_deriv_eq_zero (fun u => (hVderiv u).differentiableAt)
      (fun u => (hVderiv u).deriv) t 0
  · -- psiInv ∘ psiMap = id
    intro x y z hx hy
    unfold psiMap psiInv
    dsimp only
    have ha1_pos : 0 < alphaParam k1 k2 k3 k4 / k1 := div_pos halpha_pos h1
    have hk42_pos : 0 < k4 / k2 := div_pos h4 h2
    have hsqrt_eq : Real.sqrt (k3 * k4 / (k1 * k2)) = alphaParam k1 k2 k3 k4 / k1 := by
      rw [halpha, Real.sqrt_div (by positivity), Real.sqrt_mul h3.le, Real.sqrt_mul h1.le]
      change s3 * s4 / (s1 * s2) = s1 * s3 * s4 / s2 / k1
      rw [← hq1]
      field_simp [hs1.ne', hs2.ne']
    have hx_rec :
        alphaParam k1 k2 k3 k4 / k1 *
          Real.exp (-(-Real.log x + Real.log (Real.sqrt (k3 * k4 / (k1 * k2))))) = x := by
      rw [hsqrt_eq, neg_add, neg_neg, Real.exp_add, Real.exp_log hx, Real.exp_neg,
        Real.exp_log ha1_pos]
      field_simp [halpha_pos.ne', h1.ne']
    have hy_rec :
        alphaParam k1 k2 k3 k4 / k3 *
          Real.exp ((Real.log x + Real.log y - Real.log (k4 / k2)) +
            (-Real.log x + Real.log (Real.sqrt (k3 * k4 / (k1 * k2))))) = y := by
      have harg :
          (Real.log x + Real.log y - Real.log (k4 / k2)) +
            (-Real.log x + Real.log (Real.sqrt (k3 * k4 / (k1 * k2)))) =
          Real.log y - Real.log (k4 / k2) + Real.log (alphaParam k1 k2 k3 k4 / k1) := by
        rw [hsqrt_eq]; ring
      rw [harg, Real.exp_add, Real.exp_sub, Real.exp_log hy,
        Real.exp_log hk42_pos, Real.exp_log ha1_pos]
      have hprod : alphaParam k1 k2 k3 k4 / k3 * (alphaParam k1 k2 k3 k4 / k1) = k4 / k2 := by
        calc alphaParam k1 k2 k3 k4 / k3 * (alphaParam k1 k2 k3 k4 / k1)
            = alphaParam k1 k2 k3 k4 ^ 2 / (k1 * k3) := by ring
          _ = (k1 * k3 * k4 / k2) / (k1 * k3) := by rw [halpha_sq]
          _ = k4 / k2 := by field_simp [h1.ne', h2.ne', h3.ne']
      calc alphaParam k1 k2 k3 k4 / k3 * (y / (k4 / k2) * (alphaParam k1 k2 k3 k4 / k1))
          = y * ((alphaParam k1 k2 k3 k4 / k3 * (alphaParam k1 k2 k3 k4 / k1)) / (k4 / k2)) := by ring
        _ = y * ((k4 / k2) / (k4 / k2)) := by rw [hprod]
        _ = y := by field_simp [h2.ne', h4.ne']
    ext
    · exact hx_rec
    · exact hy_rec
    · rw [hx_rec, hy_rec]; ring
  · -- psiMap ∘ psiInv = id
    intro p q r
    unfold psiInv psiMap
    dsimp only
    have ha1_pos : 0 < alphaParam k1 k2 k3 k4 / k1 := div_pos halpha_pos h1
    have ha3_pos : 0 < alphaParam k1 k2 k3 k4 / k3 := div_pos halpha_pos h3
    have hxpos : 0 < alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r) := by positivity
    have hypos : 0 < alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r) := by positivity
    have hsqrt_eq : Real.sqrt (k3 * k4 / (k1 * k2)) = alphaParam k1 k2 k3 k4 / k1 := by
      rw [halpha, Real.sqrt_div (by positivity), Real.sqrt_mul h3.le, Real.sqrt_mul h1.le]
      change s3 * s4 / (s1 * s2) = s1 * s3 * s4 / s2 / k1
      rw [← hq1]
      field_simp [hs1.ne', hs2.ne']
    refine ⟨hxpos, hypos, ?_⟩
    ext
    · ring
    · rw [Real.log_mul ha1_pos.ne' (Real.exp_pos _).ne',
        Real.log_mul ha3_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      have hprod : alphaParam k1 k2 k3 k4 / k1 * (alphaParam k1 k2 k3 k4 / k3) = k4 / k2 := by
        calc alphaParam k1 k2 k3 k4 / k1 * (alphaParam k1 k2 k3 k4 / k3)
            = alphaParam k1 k2 k3 k4 ^ 2 / (k1 * k3) := by ring
          _ = (k1 * k3 * k4 / k2) / (k1 * k3) := by rw [halpha_sq]
          _ = k4 / k2 := by field_simp [h1.ne', h2.ne', h3.ne']
      have hlogsum :
          Real.log (alphaParam k1 k2 k3 k4 / k1) + Real.log (alphaParam k1 k2 k3 k4 / k3) =
            Real.log (k4 / k2) := by
        rw [← Real.log_mul ha1_pos.ne' ha3_pos.ne', hprod]
      linarith
    · rw [hsqrt_eq, Real.log_mul ha1_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  · -- Critical case k1 = k2 + k3: Psi(eq) = 0, pushforward ODE, Hamiltonian, V - H offset
    intro hcrit
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold psiMap
      have hxs : eqX k1 k2 k3 k4 = s3 * s4 / (s1 * s2) := eqX_sqrt_eq h1 h3 h4
      have hys : eqY k1 k2 k3 k4 = s1 * s4 / (s2 * s3) := eqY_sqrt_eq h1 h2 h4
      have hzs : eqZ k1 k2 k3 k4 = s2 * s4 / (s1 * s3) := eqZ_sqrt_eq h1 h2 h4
      have hxy : eqX k1 k2 k3 k4 * eqY k1 k2 k3 k4 = k4 / k2 := by
        rw [hxs, hys]
        simp only [← hq2, ← hq4]
        field_simp [hs1.ne', hs2.ne', hs3.ne']
      ext
      · rw [hxs, hys, hzs]
        have hsum : s1 ^ 2 = s2 ^ 2 + s3 ^ 2 := by rw [hq1, hq2, hq3, hcrit]
        field_simp [hs1.ne', hs2.ne', hs3.ne']
        nlinarith
      · rw [← Real.log_mul (by rw [hxs]; positivity) (by rw [hys]; positivity), hxy, sub_self]
      · unfold eqX; ring
    · intro p q r
      unfold psiInv odeX odeY odeZ pqrP pqrQ pqrR
      dsimp only
      have hprod : alphaParam k1 k2 k3 k4 / k1 * (alphaParam k1 k2 k3 k4 / k3) = k4 / k2 := by
        calc alphaParam k1 k2 k3 k4 / k1 * (alphaParam k1 k2 k3 k4 / k3)
            = alphaParam k1 k2 k3 k4 ^ 2 / (k1 * k3) := by ring
          _ = (k1 * k3 * k4 / k2) / (k1 * k3) := by rw [halpha_sq]
          _ = k4 / k2 := by field_simp [h1.ne', h2.ne', h3.ne']
      have hexp_mul : Real.exp (-r) * Real.exp (q + r) = Real.exp q := by
        rw [← Real.exp_add]; congr 1; ring
      have ha1 : alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r) ≠ 0 := by positivity
      have ha3 : alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r) ≠ 0 := by positivity
      refine ⟨?_, ?_, ?_⟩
      · have hxy : (alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r)) *
            (alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r)) = k4 / k2 * Real.exp q := by
          calc _ = (alphaParam k1 k2 k3 k4 / k1 * (alphaParam k1 k2 k3 k4 / k3)) *
                  (Real.exp (-r) * Real.exp (q + r)) := by ring
            _ = k4 / k2 * Real.exp q := by rw [hprod, hexp_mul]
        have hstep :
            (alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r)) *
                (k1 * (p - alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r) +
                    alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r)) -
                  k2 * (alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r))) -
              (alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r)) *
                (k2 * (alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r)) -
                  k3 * (p - alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r) +
                    alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r))) +
              ((p - alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r) +
                  alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r)) *
                (-k3 * (alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r)) -
                  k1 * (alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r))) + 2 * k4) =
            -2 * k2 * ((alphaParam k1 k2 k3 k4 / k1 * Real.exp (-r)) *
                (alphaParam k1 k2 k3 k4 / k3 * Real.exp (q + r))) + 2 * k4 := by ring
        rw [hstep, hxy]
        field_simp [h2.ne']
        ring
      · rw [mul_div_cancel_left₀ _ ha1, mul_div_cancel_left₀ _ ha3]
        rw [hcrit]; ring
      · rw [mul_div_cancel_left₀ _ ha1]
        field_simp [h1.ne', h3.ne']
        rw [hcrit]; ring
    · intro p q
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold hamiltonianH pqrQ
        exact (((hasDerivAt_pow 2 p).const_mul (k2 / 2)).add (hasDerivAt_const p _)).congr_deriv (by ring)
      · unfold hamiltonianH pqrP
        exact ((hasDerivAt_const q _).add ((((Real.hasDerivAt_exp q).sub (hasDerivAt_id q)).sub
          (hasDerivAt_const q 1)).const_mul (2 * k4))).congr_deriv (by ring)
      · unfold hamiltonianH
        have hexp : 0 ≤ Real.exp q - q - 1 := by linarith [Real.add_one_le_exp q]
        nlinarith [sq_nonneg p]
      · unfold hamiltonianH
        constructor
        · intro h0
          have hexp : 0 ≤ Real.exp q - q - 1 := by linarith [Real.add_one_le_exp q]
          have hp2 : p ^ 2 = 0 := by nlinarith [sq_nonneg p]
          have hp0 : p = 0 := sq_eq_zero_iff.mp hp2
          have hqexp : Real.exp q = q + 1 := by nlinarith [sq_nonneg p]
          have hq0 : q = 0 := by
            by_contra hne
            have hlt := Real.add_one_lt_exp hne
            linarith
          exact ⟨hp0, hq0⟩
        · rintro ⟨rfl, rfl⟩
          simp
    · intro x y z hx hy
      unfold psiMap firstIntegralV hamiltonianH
      dsimp only
      have hk42_pos : 0 < k4 / k2 := div_pos h4 h2
      have hexp : Real.exp (Real.log x + Real.log y - Real.log (k4 / k2)) = k2 * x * y / k4 := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hx, Real.exp_log hy,
          Real.exp_log hk42_pos]
        field_simp [h2.ne', h4.ne']
      rw [hexp, Real.log_mul hx.ne' hy.ne', Real.log_div h4.ne' h2.ne', Real.log_div h2.ne' h4.ne']
      field_simp [h4.ne']
      ring

/-! ### Theorem 3: Stable Manifold Exact Flow and Invariant Cylinder Contraction -/

theorem solution_stable_manifold_and_cylinder_contraction :
    StatementStableManifoldAndCylinderContraction := by
  intro k2 k3 k4 h2 h3 h4
  set k1 := k2 + k3
  have h1 : 0 < k1 := by linarith
  set a := alphaParam k1 k2 k3 k4
  have ha : 0 < a := by unfold a alphaParam; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Stable manifold equivalence in R^3_{>=0}
    intro x y z hx0 hy0 hz0
    unfold psiMap
    dsimp only
    constructor
    · rintro ⟨hxyz, hxy⟩
      have hxpos : 0 < x := by
        rcases eq_or_lt_of_le hx0 with rfl | hlt
        · rw [zero_mul] at hxy; exfalso; have : (0 : ℝ) < k4 / k2 := div_pos h4 h2; linarith
        · exact hlt
      have hypos : 0 < y := by
        rcases eq_or_lt_of_le hy0 with rfl | hlt
        · rw [mul_zero] at hxy; exfalso; have : (0 : ℝ) < k4 / k2 := div_pos h4 h2; linarith
        · exact hlt
      refine ⟨hxpos, hypos, hxyz, ?_, ?_⟩
      · rw [← Real.log_mul hxpos.ne' hypos.ne', hxy, sub_self]
      · have hxy_le : x ≤ y := by linarith
        have hx2 : x ^ 2 ≤ k4 / k2 := by nlinarith
        have hsqrt_le : x ≤ Real.sqrt (k4 / k2) := by
          rw [← Real.sqrt_sq hxpos.le]
          exact Real.sqrt_le_sqrt hx2
        have hratio : Real.sqrt (k3 / k1) ≤ Real.sqrt (k3 * k4 / (k1 * k2)) / x := by
          rw [le_div_iff₀ hxpos]
          have hprod : Real.sqrt (k3 / k1) * Real.sqrt (k4 / k2) =
              Real.sqrt (k3 * k4 / (k1 * k2)) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; ring
          rw [← hprod]
          exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        have hlog_le : Real.log (Real.sqrt (k3 / k1)) ≤
            Real.log (Real.sqrt (k3 * k4 / (k1 * k2)) / x) :=
          Real.log_le_log (by positivity) hratio
        rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) hxpos.ne'] at hlog_le
        linarith
    · rintro ⟨hxpos, hypos, hxyz, hq0, _⟩
      refine ⟨hxyz, ?_⟩
      have hlogxy : Real.log (x * y) = Real.log (k4 / k2) := by
        rw [Real.log_mul hxpos.ne' hypos.ne']; linarith
      have := congrArg Real.exp hlogxy
      rwa [Real.exp_log (mul_pos hxpos hypos), Real.exp_log (div_pos h4 h2)] at this
  · -- Part 2: Exact closed-form flow on the invariant r-axis
    intro r0
    set c := (Real.exp r0 - 1) / (Real.exp r0 + 1)
    have her0 : 0 < Real.exp r0 := Real.exp_pos r0
    have hden_pos : 0 < Real.exp r0 + 1 := by linarith
    have hc_abs : |c| < 1 := by
      rw [abs_lt]
      constructor
      · dsimp [c]; rw [lt_div_iff₀ hden_pos]; linarith
      · dsimp [c]; rw [div_lt_iff₀ hden_pos]; linarith
    have hw_bounds : ∀ t : ℝ, 0 ≤ t →
        0 < 1 + c * Real.exp (-2 * a * t) ∧ 0 < 1 - c * Real.exp (-2 * a * t) := by
      intro t ht
      have he_pos : 0 < Real.exp (-2 * a * t) := Real.exp_pos _
      have he_le : Real.exp (-2 * a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have habs : |c * Real.exp (-2 * a * t)| < 1 := by
        rw [abs_mul, abs_of_pos he_pos]
        calc |c| * Real.exp (-2 * a * t) ≤ |c| * 1 :=
              mul_le_mul_of_nonneg_left he_le (abs_nonneg c)
          _ < 1 := by linarith
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold rAxisFlow
      dsimp only
      simp only [mul_zero, Real.exp_zero, mul_one]
      have hfrac : (1 + c) / (1 - c) = Real.exp r0 := by
        dsimp [c]; field_simp [hden_pos.ne']; ring
      rw [hfrac, Real.log_exp]
    · intro t ht
      obtain ⟨h1p, h1m⟩ := hw_bounds t ht
      set w := c * Real.exp (-2 * a * t)
      have hwd : HasDerivAt (fun s => c * Real.exp (-2 * a * s)) (-2 * a * w) t := by
        have h1d : HasDerivAt (fun s => -2 * a * s) (-2 * a) t :=
          ((hasDerivAt_id t).const_mul (-2 * a)).congr_deriv (by ring)
        have h2d := ((Real.hasDerivAt_exp (-2 * a * t)).comp t h1d).const_mul c
        exact h2d.congr_deriv (by dsimp [w]; ring)
      have hnum : HasDerivAt (fun s => 1 + c * Real.exp (-2 * a * s)) (-2 * a * w) t :=
        ((hasDerivAt_const t (1 : ℝ)).add hwd).congr_deriv (by ring)
      have hden : HasDerivAt (fun s => 1 - c * Real.exp (-2 * a * s)) (2 * a * w) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hwd).congr_deriv (by ring)
      have hlog : HasDerivAt (fun s => Real.log ((1 + c * Real.exp (-2 * a * s)) /
          (1 - c * Real.exp (-2 * a * s))))
          (((-2 * a * w) * (1 - w) - (1 + w) * (2 * a * w)) / (1 - w) ^ 2 / ((1 + w) / (1 - w))) t :=
        (hnum.div hden h1m.ne').log (div_pos h1p h1m).ne'
      show HasDerivAt (fun s => Real.log ((1 + c * Real.exp (-2 * a * s)) /
        (1 - c * Real.exp (-2 * a * s))))
        (pqrR k1 k2 k3 k4 0 0 (rAxisFlow a r0 t)) t
      refine hlog.congr_deriv ?_
      unfold pqrR rAxisFlow
      dsimp only
      have hexp_pos : Real.exp (Real.log ((1 + w) / (1 - w))) = (1 + w) / (1 - w) :=
        Real.exp_log (div_pos h1p h1m)
      have hexp_neg : Real.exp (-Real.log ((1 + w) / (1 - w))) = (1 - w) / (1 + w) := by
        rw [Real.exp_neg, hexp_pos, inv_div]
      simp only [mul_zero, zero_add]
      rw [hexp_pos, hexp_neg]
      field_simp [h1p.ne', h1m.ne']
      ring
    · have htend_e : Tendsto (fun t => Real.exp (-2 * a * t)) atTop (nhds 0) := by
        have hmul : Tendsto (fun t => 2 * a * t) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
        refine hcomp.congr (fun t => ?_)
        simp only [Function.comp_apply]
        congr 1; ring
      have htend_w : Tendsto (fun t => c * Real.exp (-2 * a * t)) atTop (nhds 0) := by
        simpa using htend_e.const_mul c
      have htend_num : Tendsto (fun t => 1 + c * Real.exp (-2 * a * t)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add htend_w
      have htend_den : Tendsto (fun t => 1 - c * Real.exp (-2 * a * t)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub htend_w
      have htend_div : Tendsto (fun t => (1 + c * Real.exp (-2 * a * t)) /
          (1 - c * Real.exp (-2 * a * t))) atTop (nhds 1) := by
        have h := htend_num.div htend_den one_ne_zero
        rwa [div_one] at h
      have htend_log := (Real.continuousAt_log one_ne_zero).tendsto.comp htend_div
      rw [Real.log_one] at htend_log
      exact htend_log
    · intro hr0 t ht
      obtain ⟨h1p, h1m⟩ := hw_bounds t ht
      have hlog_neg : Real.log (k3 / k1) / 2 ≤ 0 := by
        have hlt1 : k3 / k1 ≤ 1 := (div_le_one h1).mpr (by linarith)
        linarith [Real.log_nonpos (by positivity) hlt1]
      unfold rAxisFlow
      dsimp only
      by_cases hr0_sign : 0 ≤ r0
      · have hc0 : 0 ≤ c := by
          dsimp [c]
          exact div_nonneg (by linarith [Real.one_le_exp hr0_sign]) hden_pos.le
        have hge1 : 1 ≤ (1 + c * Real.exp (-2 * a * t)) / (1 - c * Real.exp (-2 * a * t)) := by
          rw [one_le_div h1m]
          have : 0 ≤ c * Real.exp (-2 * a * t) := mul_nonneg hc0 (Real.exp_pos _).le
          linarith
        linarith [Real.log_nonneg hge1]
      · push Not at hr0_sign
        have hc0 : c ≤ 0 := by
          dsimp [c]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_one_iff.mpr hr0_sign.le]) hden_pos.le
        have he_le : Real.exp (-2 * a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hcw : c ≤ c * Real.exp (-2 * a * t) := by nlinarith
        have h1mc : 0 < 1 - c := by linarith [(abs_lt.mp hc_abs).2]
        have hfrac_le : Real.exp r0 ≤
            (1 + c * Real.exp (-2 * a * t)) / (1 - c * Real.exp (-2 * a * t)) := by
          have hfr : Real.exp r0 = (1 + c) / (1 - c) := by
            dsimp [c]; field_simp [hden_pos.ne']; ring
          rw [hfr, div_le_div_iff₀ h1mc h1m]
          nlinarith
        have hlog_ge : r0 ≤ Real.log ((1 + c * Real.exp (-2 * a * t)) /
            (1 - c * Real.exp (-2 * a * t))) := by
          rw [← Real.log_exp r0]
          exact Real.log_le_log her0 hfrac_le
        linarith
  · -- Part 3: Uniform vertical contraction partial derivative bound eq:partialbound
    intro p q r
    refine ⟨?_, ?_⟩
    · unfold pqrR
      have h1d : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-r)) r :=
        ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
      have h2d : HasDerivAt (fun s => Real.exp (q + s)) (Real.exp (q + r)) r :=
        ((Real.hasDerivAt_exp (q + r)).comp r
          ((hasDerivAt_const r q).add (hasDerivAt_id r))).congr_deriv (by ring)
      exact ((hasDerivAt_const r (-k1 * p)).add ((h1d.sub h2d).const_mul a)).congr_deriv (by ring)
    · have hamgm : 2 * Real.exp (q / 2) ≤ Real.exp (-r) + Real.exp (q + r) := by
        have hsq : 0 ≤ (Real.exp (-r / 2) - Real.exp ((q + r) / 2)) ^ 2 := sq_nonneg _
        have h1e : Real.exp (-r / 2) ^ 2 = Real.exp (-r) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h2e : Real.exp ((q + r) / 2) ^ 2 = Real.exp (q + r) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h3e : Real.exp (-r / 2) * Real.exp ((q + r) / 2) = Real.exp (q / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      nlinarith
  · -- Part 4: Invariant cylinder bounds, trapping box, and exponential fiber contraction
    intro L hL
    let g : ℝ → ℝ := fun q => 2 * k4 * (Real.exp q - q - 1)
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_deriv : ∀ q, HasDerivAt g (2 * k4 * (Real.exp q - 1)) q := fun q =>
      ((((Real.hasDerivAt_exp q).sub (hasDerivAt_id q)).sub
        (hasDerivAt_const q 1)).const_mul (2 * k4)).congr_deriv (by ring)
    have hg_anti : StrictAntiOn g (Set.Iic 0) :=
      strictAntiOn_of_deriv_neg (convex_Iic 0) hg_cont.continuousOn (fun x hx => by
        rw [interior_Iic] at hx
        rw [(hg_deriv x).deriv]
        have : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
        nlinarith)
    have hg_mono : StrictMonoOn g (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hg_deriv x).deriv]
        have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
        nlinarith)
    set qLoB := -(L / (2 * k4) + 2)
    have hqLoB_neg : qLoB < 0 := by
      dsimp [qLoB]; linarith [div_pos hL (by positivity : (0 : ℝ) < 2 * k4)]
    have hg_qLoB : L < g qLoB := by
      dsimp [g, qLoB]
      have hepos : 0 < Real.exp (-(L / (2 * k4) + 2)) := Real.exp_pos _
      have hmul : 2 * k4 * (L / (2 * k4)) = L := by field_simp [h4.ne']
      nlinarith
    obtain ⟨qLow, ⟨_, hqLow_le⟩, hgqLow⟩ := intermediate_value_Icc' hqLoB_neg.le
      hg_cont.continuousOn ⟨by linarith [hg0], hg_qLoB.le⟩
    have hqLow_neg : qLow < 0 := lt_of_le_of_ne hqLow_le (fun h => by rw [h, hg0] at hgqLow; linarith)
    set qHiB := Real.sqrt (L / k4) + 1
    have hqHiB_pos : 0 < qHiB := by dsimp [qHiB]; positivity
    have hg_qHiB : L < g qHiB := by
      dsimp [g]
      have hquad : 1 + qHiB + qHiB ^ 2 / 2 ≤ Real.exp qHiB := by
        have hsum := Real.sum_le_exp_of_nonneg hqHiB_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hsq : L / k4 < qHiB ^ 2 := by
        dsimp [qHiB]
        have hs : Real.sqrt (L / k4) ^ 2 = L / k4 := Real.sq_sqrt (by positivity)
        have hsn : 0 ≤ Real.sqrt (L / k4) := Real.sqrt_nonneg _
        nlinarith
      have hmul : k4 * (L / k4) = L := by field_simp [h4.ne']
      nlinarith
    obtain ⟨qHigh, ⟨hqHigh_ge, _⟩, hgqHigh⟩ := intermediate_value_Icc hqHiB_pos.le
      hg_cont.continuousOn ⟨by linarith [hg0], hg_qHiB.le⟩
    have hqHigh_pos : 0 < qHigh := lt_of_le_of_ne hqHigh_ge (fun h => by rw [← h, hg0] at hgqHigh; linarith)
    set Pmax := Real.sqrt (2 * L / k2)
    have hPmax_nn : 0 ≤ Pmax := Real.sqrt_nonneg _
    set rHigh := max 1 (Real.log (k1 * Pmax / a + 2) - qLow)
    set rLow := min (-1) (-Real.log (k1 * Pmax / a + Real.exp qHigh + 1))
    have hrHigh_pos : 0 < rHigh := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hrLow_neg : rLow < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hH_bounds : ∀ p q : ℝ, hamiltonianH k2 k4 p q = L →
        qLow ≤ q ∧ q ≤ qHigh ∧ |p| ≤ Pmax := by
      intro p q hH
      have hg_le : g q ≤ L := by
        unfold hamiltonianH at hH
        dsimp [g]; nlinarith [sq_nonneg p]
      have hq_lo : qLow ≤ q := by
        by_contra hlt
        push Not at hlt
        have hgt := hg_anti (le_of_lt (lt_trans hlt hqLow_neg)) hqLow_neg.le hlt
        linarith
      have hq_hi : q ≤ qHigh := by
        by_contra hgt
        push Not at hgt
        have hlt := hg_mono hqHigh_pos.le (le_of_lt (lt_trans hqHigh_pos hgt)) hgt
        linarith
      have hp_le : |p| ≤ Pmax := by
        have hg_nn : 0 ≤ g q := by dsimp [g]; nlinarith [Real.add_one_le_exp q]
        have hp2 : p ^ 2 ≤ 2 * L / k2 := by
          unfold hamiltonianH at hH
          rw [le_div_iff₀ h2]; dsimp [g] at hg_nn; nlinarith
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hp2
      exact ⟨hq_lo, hq_hi, hp_le⟩
    refine ⟨qLow, qHigh, rLow, rHigh, hqLow_neg, hqHigh_pos, hrLow_neg, hrHigh_pos, ?_, ?_, hH_bounds, ?_, ?_⟩
    · unfold hamiltonianH; dsimp [g] at hgqLow; linarith
    · unfold hamiltonianH; dsimp [g] at hgqHigh; linarith
    · intro p q r hH
      obtain ⟨hq_lo, hq_hi, hp_le⟩ := hH_bounds p q hH
      have hp_abs : -Pmax ≤ p ∧ p ≤ Pmax := abs_le.mp hp_le
      refine ⟨?_, ?_⟩
      · intro hr
        unfold pqrR
        have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
        have hr2 : Real.log (k1 * Pmax / a + 2) < q + r := by
          have : Real.log (k1 * Pmax / a + 2) - qLow < r := lt_of_le_of_lt (le_max_right _ _) hr
          linarith
        have he_neg : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have he_pos : k1 * Pmax / a + 2 < Real.exp (q + r) := by
          have harg_pos : 0 < k1 * Pmax / a + 2 := by positivity
          rw [← Real.exp_log harg_pos]
          exact Real.exp_lt_exp.mpr hr2
        have hamul : a * (k1 * Pmax / a) = k1 * Pmax := by field_simp [ha.ne']
        nlinarith
      · intro hr
        unfold pqrR
        have hr1 : r < -1 := lt_of_lt_of_le hr (min_le_left _ _)
        have hr2 : Real.log (k1 * Pmax / a + Real.exp qHigh + 1) < -r := by
          have : r < -Real.log (k1 * Pmax / a + Real.exp qHigh + 1) :=
            lt_of_lt_of_le hr (min_le_right _ _)
          linarith
        have he_pos : k1 * Pmax / a + Real.exp qHigh + 1 < Real.exp (-r) := by
          have harg_pos : 0 < k1 * Pmax / a + Real.exp qHigh + 1 := by positivity
          rw [← Real.exp_log harg_pos]
          exact Real.exp_lt_exp.mpr hr2
        have he_qr : Real.exp (q + r) ≤ Real.exp qHigh :=
          Real.exp_le_exp.mpr (by linarith)
        have hamul : a * (k1 * Pmax / a) = k1 * Pmax := by field_simp [ha.ne']
        nlinarith
    · -- Exponential fiber contraction eq:contraction_flow via differential Grönwall
      intro p q r1 r2 hHL hdr1 hdr2 t ht
      set K := 2 * a * Real.exp (qLow / 2)
      have hmono_r : ∀ (u : ℝ), 0 ≤ u →
          (r2 u - r1 u) * (pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) -
            pqrR k1 k2 k3 k4 (p u) (q u) (r1 u)) ≤ -K * (r2 u - r1 u) ^ 2 := by
        intro u hu
        obtain ⟨hq_lo, _, _⟩ := hH_bounds (p u) (q u) (hHL u hu)
        have hderiv_f3 : ∀ s : ℝ,
            HasDerivAt (fun x => pqrR k1 k2 k3 k4 (p u) (q u) x)
              (-a * (Real.exp (-s) + Real.exp (q u + s))) s := by
          intro s
          unfold pqrR
          have h1d : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          have h2d : HasDerivAt (fun x => Real.exp (q u + x)) (Real.exp (q u + s)) s :=
            ((Real.hasDerivAt_exp (q u + s)).comp s
              ((hasDerivAt_const s (q u)).add (hasDerivAt_id s))).congr_deriv (by ring)
          exact ((hasDerivAt_const s (-k1 * p u)).add ((h1d.sub h2d).const_mul a)).congr_deriv (by ring)
        have hbound_f3 : ∀ s : ℝ, -a * (Real.exp (-s) + Real.exp (q u + s)) ≤ -K := by
          intro s
          have hamgm : 2 * Real.exp (q u / 2) ≤ Real.exp (-s) + Real.exp (q u + s) := by
            have hsq : 0 ≤ (Real.exp (-s / 2) - Real.exp ((q u + s) / 2)) ^ 2 := sq_nonneg _
            have h1e : Real.exp (-s / 2) ^ 2 = Real.exp (-s) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            have h2e : Real.exp ((q u + s) / 2) ^ 2 = Real.exp (q u + s) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            have h3e : Real.exp (-s / 2) * Real.exp ((q u + s) / 2) = Real.exp (q u / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            have hexp : (Real.exp (-s / 2) - Real.exp ((q u + s) / 2)) ^ 2 =
                Real.exp (-s) + Real.exp (q u + s) - 2 * Real.exp (q u / 2) := by
              calc (Real.exp (-s / 2) - Real.exp ((q u + s) / 2)) ^ 2
                  = Real.exp (-s / 2) ^ 2 - 2 * (Real.exp (-s / 2) * Real.exp ((q u + s) / 2)) +
                      Real.exp ((q u + s) / 2) ^ 2 := by ring
                _ = Real.exp (-s) + Real.exp (q u + s) - 2 * Real.exp (q u / 2) := by
                      rw [h1e, h2e, h3e]; ring
            linarith
          have hq_exp : Real.exp (qLow / 2) ≤ Real.exp (q u / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          have h1 : K ≤ 2 * a * Real.exp (q u / 2) := by
            dsimp [K]; exact mul_le_mul_of_nonneg_left hq_exp (by positivity)
          have h2 : a * (2 * Real.exp (q u / 2)) ≤ a * (Real.exp (-s) + Real.exp (q u + s)) :=
            mul_le_mul_of_nonneg_left hamgm ha.le
          linarith
        rcases lt_trichotomy (r1 u) (r2 u) with hlt | heq | hgt
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope
            (fun x => pqrR k1 k2 k3 k4 (p u) (q u) x)
            (fun x => -a * (Real.exp (-x) + Real.exp (q u + x))) hlt
            (fun x _ => (hderiv_f3 x).continuousAt.continuousWithinAt)
            (fun x _ => hderiv_f3 x)
          have hdiff : pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) - pqrR k1 k2 k3 k4 (p u) (q u) (r1 u) =
              (-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u) := by
            have hne : r2 u - r1 u ≠ 0 := sub_ne_zero.mpr hlt.ne'
            rw [eq_div_iff hne] at hslope
            linarith
          rw [hdiff]
          have hb := hbound_f3 ξ
          have hsq : 0 ≤ (r2 u - r1 u) ^ 2 := sq_nonneg _
          calc (r2 u - r1 u) * ((-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u))
              = (-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u) ^ 2 := by ring
            _ ≤ (-K) * (r2 u - r1 u) ^ 2 := mul_le_mul_of_nonneg_right hb hsq
        · rw [heq]; simp
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope
            (fun x => pqrR k1 k2 k3 k4 (p u) (q u) x)
            (fun x => -a * (Real.exp (-x) + Real.exp (q u + x))) hgt
            (fun x _ => (hderiv_f3 x).continuousAt.continuousWithinAt)
            (fun x _ => hderiv_f3 x)
          have hdiff : pqrR k1 k2 k3 k4 (p u) (q u) (r1 u) - pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) =
              (-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r1 u - r2 u) := by
            have hne : r1 u - r2 u ≠ 0 := sub_ne_zero.mpr hgt.ne'
            rw [eq_div_iff hne] at hslope
            linarith
          have hdiff' : pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) - pqrR k1 k2 k3 k4 (p u) (q u) (r1 u) =
              (-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u) := by linarith
          rw [hdiff']
          have hb := hbound_f3 ξ
          have hsq : 0 ≤ (r2 u - r1 u) ^ 2 := sq_nonneg _
          calc (r2 u - r1 u) * ((-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u))
              = (-a * (Real.exp (-ξ) + Real.exp (q u + ξ))) * (r2 u - r1 u) ^ 2 := by ring
            _ ≤ (-K) * (r2 u - r1 u) ^ 2 := mul_le_mul_of_nonneg_right hb hsq
      let phi : ℝ → ℝ := fun u => Real.exp (2 * K * u) * (r2 u - r1 u) ^ 2
      have hphi_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt phi
            (2 * Real.exp (2 * K * u) * (K * (r2 u - r1 u) ^ 2 +
              (r2 u - r1 u) * (pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) -
                pqrR k1 k2 k3 k4 (p u) (q u) (r1 u)))) u := by
        intro u hu
        have hlin : HasDerivAt (fun s => 2 * K * s) (2 * K) u :=
          ((hasDerivAt_id u).const_mul (2 * K)).congr_deriv (by ring)
        have he_d : HasDerivAt (fun s => Real.exp (2 * K * s)) (2 * K * Real.exp (2 * K * u)) u :=
          ((Real.hasDerivAt_exp (2 * K * u)).comp u hlin).congr_deriv (by ring)
        have hsq_d : HasDerivAt (fun s => (r2 s - r1 s) ^ 2)
            (2 * (r2 u - r1 u) * (pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) -
              pqrR k1 k2 k3 k4 (p u) (q u) (r1 u))) u :=
          (((hdr2 u hu).sub (hdr1 u hu)).pow 2).congr_deriv (by simp only [Pi.sub_apply]; ring)
        exact (he_d.mul hsq_d).congr_deriv (by ring)
      have hphi_anti : AntitoneOn phi (Set.Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (fun u hu => (hphi_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hphi_deriv u (interior_subset hu)).hasDerivWithinAt)
          (fun u hu => by
            have hu0 : 0 ≤ u := interior_subset hu
            have hle : K * (r2 u - r1 u) ^ 2 +
                (r2 u - r1 u) * (pqrR k1 k2 k3 k4 (p u) (q u) (r2 u) -
                  pqrR k1 k2 k3 k4 (p u) (q u) (r1 u)) ≤ 0 := by
              linarith [hmono_r u hu0]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
      have hle : phi t ≤ phi 0 := hphi_anti Set.self_mem_Ici ht ht
      dsimp [phi] at hle
      simp only [mul_zero, Real.exp_zero, one_mul] at hle
      have hsq_le : (r2 t - r1 t) ^ 2 ≤ (Real.exp (-K * t) * |r2 0 - r1 0|) ^ 2 := by
        have he_pos : 0 < Real.exp (-2 * K * t) := Real.exp_pos _
        have hcancel : Real.exp (-2 * K * t) * Real.exp (2 * K * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hsq_e : Real.exp (-K * t) ^ 2 = Real.exp (-2 * K * t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [mul_pow, hsq_e, sq_abs]
        calc (r2 t - r1 t) ^ 2
            = Real.exp (-2 * K * t) * (Real.exp (2 * K * t) * (r2 t - r1 t) ^ 2) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ Real.exp (-2 * K * t) * (r2 0 - r1 0) ^ 2 :=
              mul_le_mul_of_nonneg_left hle he_pos.le
      rw [← Real.sqrt_sq_eq_abs (r2 t - r1 t),
        ← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le

/-! ### Helper Gaussian PDF/CDF & Mills-Ratio Lemmas for Theorem 4 -/

private lemma stdNormalPdf_pos (tau : ℝ) : 0 < stdNormalPdf tau := by
  unfold stdNormalPdf; positivity

private lemma stdNormalPdf_continuous : Continuous stdNormalPdf := by
  unfold stdNormalPdf; fun_prop

private lemma stdNormalPdf_even (tau : ℝ) : stdNormalPdf (-tau) = stdNormalPdf tau := by
  unfold stdNormalPdf; simp

private lemma stdNormalPdf_hasDerivAt (tau : ℝ) :
    HasDerivAt stdNormalPdf (-tau * stdNormalPdf tau) tau := by
  show HasDerivAt (fun s => Real.exp (-(s ^ 2) / 2) / Real.sqrt (2 * Real.pi))
    (-tau * (Real.exp (-(tau ^ 2) / 2) / Real.sqrt (2 * Real.pi))) tau
  have h1 : HasDerivAt (fun s => -(s ^ 2) / 2) (-tau) tau :=
    (((hasDerivAt_pow 2 tau).neg).div_const 2).congr_deriv (by ring)
  exact (((Real.hasDerivAt_exp (-(tau ^ 2) / 2)).comp tau h1).div_const
    (Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

private lemma stdNormalPdf_integrable : Integrable stdNormalPdf := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : Integrable (fun s => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi)) :=
    h.div_const (Real.sqrt (2 * Real.pi))
  refine h2.congr (ae_of_all _ fun s => ?_)
  dsimp only
  unfold stdNormalPdf
  have harg : -(1 / 2 : ℝ) * s ^ 2 = -(s ^ 2) / 2 := by ring
  rw [harg]

private lemma integral_stdNormalPdf_univ : ∫ s : ℝ, stdNormalPdf s = 1 := by
  have hg := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun s : ℝ => stdNormalPdf s) =
      fun s => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
    funext s; unfold stdNormalPdf
    have harg : -(s ^ 2) / 2 = -(1 / 2 : ℝ) * s ^ 2 := by ring
    rw [harg]
  rw [heq, integral_div, hg]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, div_self (by positivity)]

private lemma integral_stdNormalPdf_Ioi_zero : ∫ s in Set.Ioi (0 : ℝ), stdNormalPdf s = 1 / 2 := by
  have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
  have heq : (fun s : ℝ => stdNormalPdf s) =
      fun s => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
    funext s; unfold stdNormalPdf
    have harg : -(s ^ 2) / 2 = -(1 / 2 : ℝ) * s ^ 2 := by ring
    rw [harg]
  rw [heq, integral_div, hg]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']

private lemma integral_stdNormalPdf_Iic_zero : ∫ s in Set.Iic (0 : ℝ), stdNormalPdf s = 1 / 2 := by
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic stdNormalPdf_integrable
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [hcompl, integral_stdNormalPdf_Ioi_zero, integral_stdNormalPdf_univ] at hsplit
  linarith

private lemma stdNormalCdf_eq_half_add (tau : ℝ) :
    stdNormalCdf tau = 1 / 2 + ∫ s in (0 : ℝ)..tau, stdNormalPdf s := by
  unfold stdNormalCdf
  by_cases htau : 0 ≤ tau
  · have hunion : Set.Iic tau = Set.Iic 0 ∪ Set.Ioc 0 tau := by
      ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; by_cases hs : s ≤ 0
        · exact Or.inl hs
        · exact Or.inr ⟨lt_of_not_ge hs, h⟩
      · rintro (h | ⟨_, h⟩); exact le_trans h htau; exact h
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 tau) := by
      rw [Set.disjoint_left]; intro s h1 h2; exact not_lt_of_ge h1 h2.1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      stdNormalPdf_integrable.integrableOn stdNormalPdf_integrable.integrableOn,
      integral_stdNormalPdf_Iic_zero, intervalIntegral.integral_of_le htau]
  · push Not at htau
    have hunion : Set.Iic (0 : ℝ) = Set.Iic tau ∪ Set.Ioc tau 0 := by
      ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; by_cases hs : s ≤ tau
        · exact Or.inl hs
        · exact Or.inr ⟨lt_of_not_ge hs, h⟩
      · rintro (h | ⟨_, h⟩); exact le_trans h htau.le; exact h
    have hdisj : Disjoint (Set.Iic tau) (Set.Ioc tau 0) := by
      rw [Set.disjoint_left]; intro s h1 h2; exact not_lt_of_ge h1 h2.1
    have hsum : ∫ s in Set.Iic (0 : ℝ), stdNormalPdf s =
        (∫ s in Set.Iic tau, stdNormalPdf s) + ∫ s in Set.Ioc tau 0, stdNormalPdf s := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        stdNormalPdf_integrable.integrableOn stdNormalPdf_integrable.integrableOn]
    rw [integral_stdNormalPdf_Iic_zero] at hsum
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htau.le]
    linarith

private lemma stdNormalCdf_hasDerivAt (tau : ℝ) :
    HasDerivAt stdNormalCdf (stdNormalPdf tau) tau := by
  have heq : stdNormalCdf = fun u => 1 / 2 + ∫ s in (0 : ℝ)..u, stdNormalPdf s :=
    funext stdNormalCdf_eq_half_add
  rw [heq]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (stdNormalPdf_continuous.intervalIntegrable 0 tau)
    (stdNormalPdf_continuous.stronglyMeasurableAtFilter volume (nhds tau))
    stdNormalPdf_continuous.continuousAt
  exact ((hasDerivAt_const tau (1 / 2 : ℝ)).add hd).congr_deriv (by ring)

private lemma stdNormalCdf_pos (tau : ℝ) : 0 < stdNormalCdf tau := by
  unfold stdNormalCdf
  have hsub : Set.Ioc (tau - 1) tau ⊆ Set.Iic tau := fun s hs => hs.2
  have hle : ∫ s in Set.Ioc (tau - 1) tau, stdNormalPdf s ≤ ∫ s in Set.Iic tau, stdNormalPdf s :=
    setIntegral_mono_set stdNormalPdf_integrable.integrableOn
      (ae_of_all _ fun s => (stdNormalPdf_pos s).le) hsub.eventuallyLE
  have hpos : 0 < ∫ s in Set.Ioc (tau - 1) tau, stdNormalPdf s := by
    rw [← intervalIntegral.integral_of_le (by linarith : tau - 1 ≤ tau)]
    exact intervalIntegral.integral_pos (by linarith) stdNormalPdf_continuous.continuousOn
      (fun s _ => (stdNormalPdf_pos s).le) ⟨tau, by simp, stdNormalPdf_pos tau⟩
  linarith

private lemma stdNormalCdf_lt_one (tau : ℝ) : stdNormalCdf tau < 1 := by
  unfold stdNormalCdf
  have hsplit := integral_add_compl (s := Set.Iic tau) measurableSet_Iic stdNormalPdf_integrable
  have hcompl : (Set.Iic tau)ᶜ = Set.Ioi tau := Set.compl_Iic
  rw [hcompl, integral_stdNormalPdf_univ] at hsplit
  have hsub : Set.Ioc tau (tau + 1) ⊆ Set.Ioi tau := fun s hs => hs.1
  have hle : ∫ s in Set.Ioc tau (tau + 1), stdNormalPdf s ≤ ∫ s in Set.Ioi tau, stdNormalPdf s :=
    setIntegral_mono_set stdNormalPdf_integrable.integrableOn
      (ae_of_all _ fun s => (stdNormalPdf_pos s).le) hsub.eventuallyLE
  have hpos : 0 < ∫ s in Set.Ioc tau (tau + 1), stdNormalPdf s := by
    rw [← intervalIntegral.integral_of_le (by linarith : tau ≤ tau + 1)]
    exact intervalIntegral.integral_pos (by linarith) stdNormalPdf_continuous.continuousOn
      (fun s _ => (stdNormalPdf_pos s).le) ⟨tau, by simp, stdNormalPdf_pos tau⟩
  linarith

private lemma stdNormalCdf_tendsto_atBot : Tendsto stdNormalCdf atBot (nhds 0) := by
  have hdom : Tendsto (fun tau : ℝ => ∫ s : ℝ, (Set.Iic tau).indicator stdNormalPdf s)
      atBot (nhds (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence stdNormalPdf ?_ ?_ stdNormalPdf_integrable ?_
    · exact Eventually.of_forall fun tau =>
        stdNormalPdf_continuous.aestronglyMeasurable.indicator measurableSet_Iic
    · exact Eventually.of_forall fun tau => ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (stdNormalPdf_pos _).le) _)]
        exact Set.indicator_le_self' (fun _ _ => (stdNormalPdf_pos _).le) s
    · refine ae_of_all _ fun s => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot s] with tau htau
      exact (Set.indicator_of_notMem (by simp [not_le_of_gt htau]) stdNormalPdf).symm
  simp only [integral_zero] at hdom
  refine hdom.congr fun tau => ?_
  unfold stdNormalCdf
  rw [MeasureTheory.integral_indicator measurableSet_Iic]

private lemma stdNormalCdf_neg_add (tau : ℝ) : stdNormalCdf (-tau) + stdNormalCdf tau = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s => stdNormalCdf (-s) + stdNormalCdf s) 0 u := by
    intro u
    have h1 := (stdNormalCdf_hasDerivAt (-u)).comp u (hasDerivAt_neg u)
    have h2 := stdNormalCdf_hasDerivAt u
    refine (h1.add h2).congr_deriv ?_
    rw [stdNormalPdf_even]; ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) tau 0
  simp only [neg_zero] at hconst
  rw [hconst, stdNormalCdf_eq_half_add 0]
  simp
  norm_num

private lemma stdNormalCdf_tendsto_atTop : Tendsto stdNormalCdf atTop (nhds 1) := by
  have hneg : Tendsto (fun tau : ℝ => 1 - stdNormalCdf (-tau)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (stdNormalCdf_tendsto_atBot.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at hneg
  refine hneg.congr fun tau => ?_
  linarith [stdNormalCdf_neg_add tau]

private lemma stdNormalPdf_tendsto_atBot : Tendsto stdNormalPdf atBot (nhds 0) := by
  unfold stdNormalPdf
  have h1 : Tendsto (fun tau : ℝ => tau ^ 2 / 2) atBot atTop := by
    have hsq : Tendsto (fun tau : ℝ => (-tau) ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    have hdiv : Tendsto (fun tau : ℝ => (-tau) ^ 2 / 2) atBot atTop :=
      hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    refine hdiv.congr (fun tau => by ring)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := h2.div_const (Real.sqrt (2 * Real.pi))
  rw [zero_div] at h3
  refine h3.congr (fun tau => ?_)
  simp only [Function.comp_apply]
  congr 2; ring

private lemma mul_stdNormalPdf_tendsto_atBot :
    Tendsto (fun tau : ℝ => tau * stdNormalPdf tau) atBot (nhds 0) := by
  have hdom : Tendsto (fun tau : ℝ => Real.exp (-(tau ^ 2) / 4) / Real.sqrt (2 * Real.pi)) atBot (nhds 0) := by
    have h1 : Tendsto (fun tau : ℝ => tau ^ 2 / 4) atBot atTop := by
      have hsq : Tendsto (fun tau : ℝ => (-tau) ^ 2) atBot atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
      have hdiv : Tendsto (fun tau : ℝ => (-tau) ^ 2 / 4) atBot atTop :=
        hsq.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      exact hdiv.congr (fun tau => by ring)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.div_const (Real.sqrt (2 * Real.pi))
    rw [zero_div] at h3
    refine h3.congr (fun tau => ?_)
    simp only [Function.comp_apply]
    congr 2; ring
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_le_atBot (-4 : ℝ)] with tau htau
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos tau), abs_of_nonpos (by linarith)]
  unfold stdNormalPdf
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have hexp_split : Real.exp (-(tau ^ 2) / 4) = Real.exp (tau ^ 2 / 4) * Real.exp (-(tau ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hle := Real.add_one_le_exp (tau ^ 2 / 4)
  nlinarith

private lemma mills_pos (tau : ℝ) : 0 < stdNormalPdf tau + tau * stdNormalCdf tau := by
  by_cases htau : 0 ≤ tau
  · have h1 := stdNormalPdf_pos tau
    have h2 := stdNormalCdf_pos tau
    nlinarith
  · push Not at htau
    set eps := (1 / 2 : ℝ) * ∫ s in (tau - 1)..(tau - 1 / 2), stdNormalPdf s
    have heps : 0 < eps := by
      dsimp [eps]
      have hint : 0 < ∫ s in (tau - 1)..(tau - 1 / 2), stdNormalPdf s :=
        intervalIntegral.integral_pos (by linarith) stdNormalPdf_continuous.continuousOn
          (fun s _ => (stdNormalPdf_pos s).le)
          ⟨tau - 1, Set.left_mem_Icc.mpr (by linarith), stdNormalPdf_pos _⟩
      linarith
    have hbound : ∀ M : ℝ, M ≤ tau - 1 →
        (-tau) * (∫ s in M..tau, stdNormalPdf s) + eps ≤ stdNormalPdf tau := by
      intro M hM
      have hftc : ∫ s in M..tau, (-s * stdNormalPdf s) = stdNormalPdf tau - stdNormalPdf M :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := stdNormalPdf) (f' := fun s => -s * stdNormalPdf s)
          (fun s _ => stdNormalPdf_hasDerivAt s)
          ((continuous_neg.mul stdNormalPdf_continuous).intervalIntegrable M tau)
      have hc : Continuous (fun s => (-s + tau) * stdNormalPdf s) :=
        (continuous_neg.add continuous_const).mul stdNormalPdf_continuous
      have hsplit1 :
          (∫ s in M..(tau - 1), ((-s + tau) * stdNormalPdf s)) +
          (∫ s in (tau - 1)..(tau - 1 / 2), ((-s + tau) * stdNormalPdf s)) =
          ∫ s in M..(tau - 1 / 2), ((-s + tau) * stdNormalPdf s) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable M (tau - 1)) (hc.intervalIntegrable (tau - 1) (tau - 1 / 2))
      have hsplit2 :
          (∫ s in M..(tau - 1 / 2), ((-s + tau) * stdNormalPdf s)) +
          (∫ s in (tau - 1 / 2)..tau, ((-s + tau) * stdNormalPdf s)) =
          ∫ s in M..tau, ((-s + tau) * stdNormalPdf s) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable M (tau - 1 / 2)) (hc.intervalIntegrable (tau - 1 / 2) tau)
      have hpart1 : 0 ≤ ∫ s in M..(tau - 1), ((-s + tau) * stdNormalPdf s) :=
        intervalIntegral.integral_nonneg hM fun s hs =>
          mul_nonneg (by linarith [hs.2]) (stdNormalPdf_pos s).le
      have hpart3 : 0 ≤ ∫ s in (tau - 1 / 2)..tau, ((-s + tau) * stdNormalPdf s) :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs =>
          mul_nonneg (by linarith [hs.2]) (stdNormalPdf_pos s).le
      have hpart2 : eps ≤ ∫ s in (tau - 1)..(tau - 1 / 2), ((-s + tau) * stdNormalPdf s) := by
        dsimp [eps]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          (stdNormalPdf_continuous.const_mul (1 / 2) |>.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)
          fun s hs => ?_
        have hpos := (stdNormalPdf_pos s).le
        nlinarith [hs.2]
      have hlin : ∫ s in M..tau, ((-s + tau) * stdNormalPdf s) =
          (∫ s in M..tau, (-s * stdNormalPdf s)) - (-tau) * (∫ s in M..tau, stdNormalPdf s) := by
        have h1i : IntervalIntegrable (fun s => -s * stdNormalPdf s) volume M tau :=
          (continuous_neg.mul stdNormalPdf_continuous).intervalIntegrable M tau
        have h2i : IntervalIntegrable (fun s => (-tau) * stdNormalPdf s) volume M tau :=
          (stdNormalPdf_continuous.const_mul (-tau)).intervalIntegrable M tau
        have hfun : (fun s => (-s + tau) * stdNormalPdf s) =
            fun s => -s * stdNormalPdf s - (-tau) * stdNormalPdf s := by funext s; ring
        rw [hfun, intervalIntegral.integral_sub h1i h2i, intervalIntegral.integral_const_mul]
      rw [hftc] at hlin
      have hpdfM : 0 < stdNormalPdf M := stdNormalPdf_pos M
      linarith
    have htend : Tendsto (fun M => (-tau) * (∫ s in M..tau, stdNormalPdf s) + eps) atBot
        (nhds ((-tau) * stdNormalCdf tau + eps)) := by
      have hsub : ∀ M : ℝ, ∫ s in M..tau, stdNormalPdf s = stdNormalCdf tau - stdNormalCdf M := by
        intro M
        rw [stdNormalCdf_eq_half_add tau, stdNormalCdf_eq_half_add M]
        have := intervalIntegral.integral_add_adjacent_intervals
          (stdNormalPdf_continuous.intervalIntegrable (μ := volume) M 0)
          (stdNormalPdf_continuous.intervalIntegrable (μ := volume) 0 tau)
        rw [intervalIntegral.integral_symm 0 M] at this
        linarith
      have hlim : Tendsto (fun M => stdNormalCdf tau - stdNormalCdf M) atBot (nhds (stdNormalCdf tau - 0)) :=
        tendsto_const_nhds.sub stdNormalCdf_tendsto_atBot
      rw [sub_zero] at hlim
      exact ((hlim.congr (fun M => (hsub M).symm)).const_mul (-tau)).add tendsto_const_nhds
    have hle_lim : (-tau) * stdNormalCdf tau + eps ≤ stdNormalPdf tau :=
      le_of_tendsto htend (by filter_upwards [eventually_le_atBot (tau - 1)] with M hM; exact hbound M hM)
    linarith

private lemma facetSol_product_lt_one (tau : ℝ) :
    facetSolY 0 tau * facetSolZ 0 tau < 1 := by
  let g : ℝ → ℝ := fun u => (1 + u ^ 2) * stdNormalCdf u + u * stdNormalPdf u
  have hg_deriv : ∀ u, HasDerivAt g (2 * (stdNormalPdf u + u * stdNormalCdf u)) u := by
    intro u
    have h1 : HasDerivAt (fun s => 1 + s ^ 2) (2 * u) u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    have h2 := h1.mul (stdNormalCdf_hasDerivAt u)
    have h3 := (hasDerivAt_id u).mul (stdNormalPdf_hasDerivAt u)
    exact (h2.add h3).congr_deriv (by dsimp only [id]; ring)
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun u => by rw [(hg_deriv u).deriv]; linarith [mills_pos u]
  have hg_lim : Tendsto g atBot (nhds 0) := by
    have hterm1 : Tendsto (fun u => (1 + u ^ 2) * stdNormalCdf u) atBot (nhds 0) := by
      have hdom : Tendsto (fun u => -2 * (u * stdNormalPdf u)) atBot (nhds 0) := by
        simpa using mul_stdNormalPdf_tendsto_atBot.const_mul (-2)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu
      have hPhi_pos : 0 < stdNormalCdf u := stdNormalCdf_pos u
      have hmills := mills_pos u
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) hPhi_pos)]
      have h1 : (-u) * stdNormalCdf u ≤ stdNormalPdf u := by linarith
      have h2 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
      calc (1 + u ^ 2) * stdNormalCdf u
          ≤ (2 * u ^ 2) * stdNormalCdf u := mul_le_mul_of_nonneg_right h2 hPhi_pos.le
        _ = (-2 * u) * ((-u) * stdNormalCdf u) := by ring
        _ ≤ (-2 * u) * stdNormalPdf u := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = -2 * (u * stdNormalPdf u) := by ring
    simpa using hterm1.add mul_stdNormalPdf_tendsto_atBot
  have hg_pos : ∀ u, 0 < g u := by
    intro u
    have hzero_le : 0 ≤ g (u - 1) :=
      le_of_tendsto hg_lim (by filter_upwards [eventually_le_atBot (u - 1)] with v hv; exact hg_mono.monotone hv)
    linarith [hg_mono (by linarith : u - 1 < u)]
  let h : ℝ → ℝ := fun u => stdNormalCdf u ^ 2 - u * stdNormalPdf u * stdNormalCdf u - stdNormalPdf u ^ 2
  have hh_deriv : ∀ u, HasDerivAt h (stdNormalPdf u * g u) u := by
    intro u
    have h1 := (stdNormalCdf_hasDerivAt u).pow 2
    have h2 := ((hasDerivAt_id u).mul (stdNormalPdf_hasDerivAt u)).mul (stdNormalCdf_hasDerivAt u)
    have h3 := (stdNormalPdf_hasDerivAt u).pow 2
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [g]; ring)
  have hh_mono : StrictMono h :=
    strictMono_of_deriv_pos fun u => by
      rw [(hh_deriv u).deriv]
      exact mul_pos (stdNormalPdf_pos u) (hg_pos u)
  have hh_lim : Tendsto h atBot (nhds 0) := by
    have h1 : Tendsto (fun u => stdNormalCdf u ^ 2) atBot (nhds 0) := by
      simpa using stdNormalCdf_tendsto_atBot.pow 2
    have h2 : Tendsto (fun u => u * stdNormalPdf u * stdNormalCdf u) atBot (nhds 0) := by
      simpa using mul_stdNormalPdf_tendsto_atBot.mul stdNormalCdf_tendsto_atBot
    have h3 : Tendsto (fun u => stdNormalPdf u ^ 2) atBot (nhds 0) := by
      simpa using stdNormalPdf_tendsto_atBot.pow 2
    simpa using (h1.sub h2).sub h3
  have hh_pos : 0 < h tau := by
    have h0_le : 0 ≤ h (tau - 1) :=
      le_of_tendsto hh_lim (by filter_upwards [eventually_le_atBot (tau - 1)] with v hv; exact hh_mono.monotone hv)
    linarith [hh_mono (by linarith : tau - 1 < tau)]
  unfold facetSolY facetSolZ
  simp only [add_zero]
  have hP := stdNormalCdf_pos tau
  have hP2 : 0 < stdNormalCdf tau ^ 2 := by positivity
  have hfrac : stdNormalPdf tau / stdNormalCdf tau * (stdNormalPdf tau / stdNormalCdf tau + tau) =
      (stdNormalPdf tau ^ 2 + tau * stdNormalPdf tau * stdNormalCdf tau) / stdNormalCdf tau ^ 2 := by
    field_simp [hP.ne']
  rw [hfrac, div_lt_one hP2]
  dsimp [h] at hh_pos
  linarith

/-! ### Theorem 4: Boundary Trap, Gaussian-Mills Facet Uniqueness, and Boundary Impossibility -/

theorem solution_boundary_trap_and_gaussian_mills_solution :
    StatementBoundaryTrapAndGaussianMillsSolution := by
  have hfacet_deriv : ∀ C tau : ℝ, stdNormalCdf tau + C ≠ 0 →
      HasDerivAt (facetSolY C) (-(facetSolY C tau * facetSolZ C tau)) tau ∧
      HasDerivAt (facetSolZ C) (-(facetSolY C tau * facetSolZ C tau) + 1) tau := by
    intro C tau hne
    have hden : HasDerivAt (fun s => stdNormalCdf s + C) (stdNormalPdf tau) tau :=
      ((stdNormalCdf_hasDerivAt tau).add (hasDerivAt_const tau C)).congr_deriv (by ring)
    have hy : HasDerivAt (facetSolY C) (-(facetSolY C tau * facetSolZ C tau)) tau := by
      show HasDerivAt (fun s => stdNormalPdf s / (stdNormalCdf s + C))
        (-(facetSolY C tau * facetSolZ C tau)) tau
      refine ((stdNormalPdf_hasDerivAt tau).div hden hne).congr_deriv ?_
      unfold facetSolY facetSolZ
      field_simp [hne]
      ring
    have hz : HasDerivAt (facetSolZ C) (-(facetSolY C tau * facetSolZ C tau) + 1) tau := by
      show HasDerivAt (fun s => facetSolY C s + s) (-(facetSolY C tau * facetSolZ C tau) + 1) tau
      exact hy.add (hasDerivAt_id tau)
    exact ⟨hy, hz⟩
  refine ⟨?_, hfacet_deriv, ?_, ?_, ?_, ?_⟩
  · -- Part 1: PDF/CDF properties and Mills-ratio inequalities for C = 0
    intro tau
    have hpdf := stdNormalPdf_pos tau
    have hcdf := stdNormalCdf_pos tau
    have hlt1 := stdNormalCdf_lt_one tau
    refine ⟨hpdf, hcdf, hlt1, stdNormalPdf_hasDerivAt tau, stdNormalCdf_hasDerivAt tau, ?_, ?_,
      facetSol_product_lt_one tau⟩
    · unfold facetSolY; simp only [add_zero]; exact div_pos hpdf hcdf
    · unfold facetSolZ; simp only [add_zero]
      have hm := mills_pos tau
      rw [div_add' _ _ _ hcdf.ne']
      exact div_pos (by linarith) hcdf
  · -- Part 3: -1 < C < 0 => finite-time blow-up tau0 with Phi(tau0) + C = 0
    intro C hC1 hC0
    have hcont : Continuous (fun tau => stdNormalCdf tau + C) :=
      (continuous_iff_continuousAt.mpr fun u => (stdNormalCdf_hasDerivAt u).continuousAt).add continuous_const
    have hlt_ev : ∀ᶠ tau in atBot, stdNormalCdf tau + C < 0 := by
      have hlim : Tendsto (fun tau => stdNormalCdf tau + C) atBot (nhds C) := by
        simpa using stdNormalCdf_tendsto_atBot.add (tendsto_const_nhds : Tendsto (fun _ => C) atBot (nhds C))
      exact hlim.eventually (gt_mem_nhds hC0)
    have hgt_ev : ∀ᶠ tau in atTop, 0 < stdNormalCdf tau + C := by
      have hlim : Tendsto (fun tau => stdNormalCdf tau + C) atTop (nhds (1 + C)) :=
        stdNormalCdf_tendsto_atTop.add (tendsto_const_nhds : Tendsto (fun _ => C) atTop (nhds C))
      exact hlim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨a, ha⟩ := hlt_ev.exists
    obtain ⟨b, hb⟩ := (hgt_ev.and (eventually_ge_atTop a)).exists
    obtain ⟨tau0, _, h0⟩ := intermediate_value_Icc hb.2 hcont.continuousOn ⟨ha.le, hb.1.le⟩
    exact ⟨tau0, h0⟩
  · -- Part 4: C > 0 => Phi(tau) + C > 0 everywhere, yet Z_C(tau1) < 0 for some tau1
    intro C hC
    refine ⟨fun tau => by linarith [stdNormalCdf_pos tau], ?_⟩
    have hlim_y : Tendsto (facetSolY C) atBot (nhds 0) := by
      have hden : Tendsto (fun tau => stdNormalCdf tau + C) atBot (nhds (0 + C)) :=
        stdNormalCdf_tendsto_atBot.add (tendsto_const_nhds : Tendsto (fun _ => C) atBot (nhds C))
      have hlim := stdNormalPdf_tendsto_atBot.div hden (by linarith : (0 : ℝ) + C ≠ 0)
      rwa [zero_div] at hlim
    have hev : ∀ᶠ tau in atBot, facetSolY C tau < 1 := hlim_y.eventually (gt_mem_nhds one_pos)
    obtain ⟨tau1, htau1⟩ := (hev.and (eventually_le_atBot (-2 : ℝ))).exists
    refine ⟨tau1, ?_⟩
    unfold facetSolZ
    change facetSolY C tau1 + tau1 < 0
    linarith [htau1.1, htau1.2]
  · -- Part 5: Complete uniqueness of C = 0 solution among all global nonnegative C^1 solutions on G1
    intro y z hy0 hz0 hdy hdz
    set t0 := y 0 - z 0
    have hzy : ∀ t : ℝ, z t = y t + (t - t0) := by
      have hd : ∀ t, HasDerivAt (fun s => z s - y s - s) 0 t := fun t =>
        (((hdz t).sub (hdy t)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      intro t
      have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
      dsimp [t0] at *
      linarith
    have hy_pos : ∀ t : ℝ, 0 < y t := by
      intro t
      rcases eq_or_lt_of_le (hy0 t) with hzero | hpos
      · exfalso
        have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun s => (hdz s).continuousAt
        let u : ℝ → ℝ := fun s => y s * Real.exp (∫ r in t..s, z r)
        have hu_deriv : ∀ s, HasDerivAt u 0 s := by
          intro s
          have hint_d := intervalIntegral.integral_hasDerivAt_right
            (hz_cont.intervalIntegrable t s)
            (hz_cont.stronglyMeasurableAtFilter volume (nhds s))
            hz_cont.continuousAt
          have hexp_d := (Real.hasDerivAt_exp _).comp s hint_d
          exact ((hdy s).mul hexp_d).congr_deriv (by simp only [Function.comp_apply]; ring)
        have hu_const : ∀ s, u s = u t := fun s =>
          is_const_of_deriv_eq_zero (fun r => (hu_deriv r).differentiableAt)
            (fun r => (hu_deriv r).deriv) s t
        have hy_all_zero : ∀ s, y s = 0 := by
          intro s
          have h1 := hu_const s
          dsimp [u] at h1
          rw [← hzero, zero_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'
        have hbad := hz0 (t0 - 1)
        rw [hzy (t0 - 1), hy_all_zero (t0 - 1)] at hbad
        linarith
      · exact hpos
    let F : ℝ → ℝ := fun t => stdNormalPdf (t - t0) / y t - stdNormalCdf (t - t0)
    have hF_deriv : ∀ t, HasDerivAt F 0 t := by
      intro t
      have hshift : HasDerivAt (fun s => s - t0) 1 t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t t0)).congr_deriv (by ring)
      have hpdf_d := (stdNormalPdf_hasDerivAt (t - t0)).comp t hshift
      have hcdf_d := (stdNormalCdf_hasDerivAt (t - t0)).comp t hshift
      have hdiv_d := hpdf_d.div (hdy t) (hy_pos t).ne'
      refine (hdiv_d.sub hcdf_d).congr_deriv ?_
      simp only [Function.comp_apply]
      have hyt := (hy_pos t).ne'
      rw [hzy t]
      field_simp [hyt]
      ring
    set C := F 0
    have hFC : ∀ t, stdNormalPdf (t - t0) / y t = stdNormalCdf (t - t0) + C := by
      intro t
      have hconst := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
        (fun s => (hF_deriv s).deriv) t 0
      dsimp [F, C] at hconst ⊢
      linarith
    have hC_ge : 0 ≤ C := by
      have hpos_all : ∀ tau : ℝ, 0 < stdNormalCdf tau + C := by
        intro tau
        have := hFC (tau + t0)
        rw [add_sub_cancel_right] at this
        rw [← this]
        exact div_pos (stdNormalPdf_pos tau) (hy_pos (tau + t0))
      have hlim : Tendsto (fun tau => stdNormalCdf tau + C) atBot (nhds C) := by
        simpa using stdNormalCdf_tendsto_atBot.add (tendsto_const_nhds : Tendsto (fun _ => C) atBot (nhds C))
      exact ge_of_tendsto hlim (Eventually.of_forall fun tau => (hpos_all tau).le)
    have hC_le : C ≤ 0 := by
      by_contra hCpos
      push Not at hCpos
      have hy_eq : ∀ tau : ℝ, y (tau + t0) = facetSolY C tau := by
        intro tau
        have h1 := hFC (tau + t0)
        rw [add_sub_cancel_right] at h1
        have hden_pos : 0 < stdNormalCdf tau + C := by linarith [stdNormalCdf_pos tau]
        unfold facetSolY
        rw [eq_div_iff hden_pos.ne']
        have h2 := congrArg (fun v => v * y (tau + t0)) h1
        field_simp [(hy_pos (tau + t0)).ne'] at h2
        linarith
      have hlim_y : Tendsto (facetSolY C) atBot (nhds 0) := by
        have hden : Tendsto (fun tau => stdNormalCdf tau + C) atBot (nhds (0 + C)) :=
          stdNormalCdf_tendsto_atBot.add (tendsto_const_nhds : Tendsto (fun _ => C) atBot (nhds C))
        have hlim := stdNormalPdf_tendsto_atBot.div hden (by linarith : (0 : ℝ) + C ≠ 0)
        rwa [zero_div] at hlim
      obtain ⟨tau1, htau1⟩ := ((hlim_y.eventually (gt_mem_nhds one_pos)).and
        (eventually_le_atBot (-2 : ℝ))).exists
      have hz_neg := hz0 (tau1 + t0)
      rw [hzy (tau1 + t0), add_sub_cancel_right, hy_eq tau1] at hz_neg
      linarith [htau1.1, htau1.2]
    have hC0 : C = 0 := le_antisymm hC_le hC_ge
    refine ⟨t0, fun t => ?_⟩
    have hyt : y t = facetSolY 0 (t - t0) := by
      have h1 := hFC t
      rw [hC0, add_zero] at h1
      have hden : 0 < stdNormalCdf (t - t0) := stdNormalCdf_pos _
      unfold facetSolY
      rw [add_zero, eq_div_iff hden.ne']
      have h2 := congrArg (fun v => v * y t) h1
      field_simp [(hy_pos t).ne'] at h2
      linarith
    refine ⟨hyt, ?_⟩
    rw [hzy t, hyt]; unfold facetSolY facetSolZ; rfl
  · -- Part 6: Parameterized mass-action yz trap, rescaled x=0 curve, G2 and z=0 impossibility
    intro k2 k3 k4 h2 h3 h4
    set k1 := k2 + k3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      unfold odeY odeZ
      refine ⟨?_, ?_⟩
      · field_simp [hy.ne', hz.ne']
        dsimp [k1]; ring
      · intro hyz
        have h1 : 2 * k4 ≤ k3 * (y * z) := by
          have := (div_le_iff₀ h3).mp hyz
          linarith
        have h2' : y * (k2 * x - k3 * z) * z + y * (z * (-k3 * y - k1 * x) + 2 * k4) =
            -k3 * y * z * (x + z) + y * (2 * k4 - k3 * (y * z)) := by
          dsimp [k1]; ring
        rw [h2']
        have hterm1 : 0 < k3 * y * z * (x + z) := by positivity
        nlinarith
    · dsimp only
      intro t
      set sc := Real.sqrt (2 * k4 / k3)
      set ts := Real.sqrt (2 * k3 * k4)
      have hsc_sq : sc ^ 2 = 2 * k4 / k3 := Real.sq_sqrt (by positivity)
      have hts_sq : ts ^ 2 = 2 * k3 * k4 := Real.sq_sqrt (by positivity)
      have hscts : sc * ts = 2 * k4 := by
        dsimp [sc, ts]
        rw [← Real.sqrt_mul (by positivity)]
        have hinner : 2 * k4 / k3 * (2 * k3 * k4) = (2 * k4) ^ 2 := by field_simp [h3.ne']
        rw [hinner, Real.sqrt_sq (by positivity)]
      have hk3sc : k3 * sc = ts := by
        have hsq : (k3 * sc) ^ 2 = ts ^ 2 := by
          rw [mul_pow, hsc_sq, hts_sq]; field_simp [h3.ne']
        have hnn1 : 0 ≤ k3 * sc := by positivity
        have hnn2 : 0 ≤ ts := by positivity
        nlinarith [sq_nonneg (k3 * sc - ts)]
      have hne0 : stdNormalCdf (ts * t) + 0 ≠ 0 := by
        rw [add_zero]; exact (stdNormalCdf_pos _).ne'
      obtain ⟨hdy0, hdz0⟩ := hfacet_deriv 0 (ts * t) hne0
      have hscale : HasDerivAt (fun u => ts * u) ts t :=
        ((hasDerivAt_id t).const_mul ts).congr_deriv (by ring)
      refine ⟨?_, ?_⟩
      · refine ((hdy0.comp t hscale).const_mul sc).congr_deriv ?_
        unfold odeY
        calc sc * (-(facetSolY 0 (ts * t) * facetSolZ 0 (ts * t)) * ts)
            = -(sc * (k3 * sc) * (facetSolY 0 (ts * t) * facetSolZ 0 (ts * t))) := by
                rw [hk3sc]; ring
          _ = sc * facetSolY 0 (ts * t) * (k2 * 0 - k3 * (sc * facetSolZ 0 (ts * t))) := by ring
      · refine ((hdz0.comp t hscale).const_mul sc).congr_deriv ?_
        unfold odeZ
        calc sc * ((-(facetSolY 0 (ts * t) * facetSolZ 0 (ts * t)) + 1) * ts)
            = -(sc * (k3 * sc) * (facetSolY 0 (ts * t) * facetSolZ 0 (ts * t))) + sc * ts := by
                rw [hk3sc]; ring
          _ = sc * facetSolZ 0 (ts * t) * (-k3 * (sc * facetSolY 0 (ts * t)) - k1 * 0) + 2 * k4 := by
                rw [hscts]; ring
    · -- Facet G2 (y = 0): x(t) + z(t) = 2*k4*t + (x(0) + z(0)), hence no complete nonnegative solution
      intro x z hdx hdz
      have hsum : ∀ t, x t + z t = 2 * k4 * t + (x 0 + z 0) := by
        have hd : ∀ t, HasDerivAt (fun s => x s + z s - 2 * k4 * s) 0 t := by
          intro t
          have hlin : HasDerivAt (fun s => 2 * k4 * s) (2 * k4) t :=
            ((hasDerivAt_id t).const_mul (2 * k4)).congr_deriv (by ring)
          refine (((hdx t).add (hdz t)).sub hlin).congr_deriv ?_
          unfold odeX odeZ; ring
        intro t
        have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
          (fun s => (hd s).deriv) t 0
        simp only [mul_zero, sub_zero] at hc
        linarith
      refine ⟨hsum, ?_⟩
      intro hall
      set tStar := -(|x 0 + z 0| + 1) / (2 * k4)
      have hbad := hsum tStar
      have hmul : 2 * k4 * tStar = -(|x 0 + z 0| + 1) := by
        dsimp [tStar]; field_simp [h4.ne']
      rw [hmul] at hbad
      obtain ⟨hxnn, hznn⟩ := hall tStar
      linarith [le_abs_self (x 0 + z 0)]
    · -- Plane z = 0: dz/dt = 2*k4 > 0 prevents any complete nonnegative solution from touching z = 0
      intro x y z hdz hz0 t ht0
      have hderiv_pos : HasDerivAt z (2 * k4) t := by
        have hd := hdz t
        unfold odeZ at hd
        rw [ht0] at hd
        exact hd.congr_deriv (by ring)
      have hslope : Tendsto (fun s => (z s - z t) / (s - t)) (nhdsWithin t {t}ᶜ) (nhds (2 * k4)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv_pos).congr (fun s => slope_def_field z t s)
      have hev : ∀ᶠ s in nhdsWithin t {t}ᶜ, 0 < (z s - z t) / (s - t) :=
        hslope.eventually (lt_mem_nhds (by positivity))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set s := t - δ / 2
      have hs_dist : dist s t < δ := by
        rw [Real.dist_eq]; dsimp [s]
        rw [show t - δ / 2 - t = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
        linarith
      have hs_ne : s ≠ t := by dsimp [s]; linarith
      have hpos_slope : 0 < (z s - z t) / (s - t) := hball hs_dist hs_ne
      have hneg_den : s - t < 0 := by dsimp [s]; linarith
      have hz_neg : z s - z t < 0 := by
        have := (div_pos_iff.mp hpos_slope).resolve_left (fun h => by linarith [h.2])
        exact this.1
      have hznn := hz0 s
      linarith

/-! ### Theorem 5: Comparative Mass-Action Networks and Stoichiometric Rank 3 -/

theorem solution_comparative_networks_and_rank_three :
    StatementComparativeNetworksAndRankThree := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Rank-3 stoichiometry and 0 -> Z reparameterization
    refine ⟨?_, ?_⟩
    · unfold stoichSubmatrix3
      simp [Matrix.det_fin_three]
      norm_num
    · intro k1 k3 k4' x y z; unfold odeZ; ring
  · -- Part 2: Lotka first integral
    intro k1 k2 k3 x y hx hy
    dsimp only
    field_simp [hx.ne', hy.ne']
    ring
  · -- Part 3: Ivanova linear conservation & first integral
    intro k1 k2 k3 x y z hx hy hz
    dsimp only
    refine ⟨by ring, ?_⟩
    field_simp [hx.ne', hy.ne', hz.ne']
    ring
  · -- Part 4: Non-bimolecular modified Lotka vertical Hopf
    intro k1 k2 k3 k4 k5 h2 _
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [h2.ne']; ring)
  · -- Part 5: 9-reaction cyclic bimolecular May-Leonard vertical Hopf
    intro a b gam ha hb hgam
    have hab : a + b ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold mayLeonardX; field_simp [hab]; ring
    · unfold mayLeonardY; field_simp [hab]; ring
    · unfold mayLeonardZ; field_simp [hab]; ring
    · intro lam
      simp [mayLeonardJacobian, Matrix.det_fin_three]
      field_simp [hab]
      ring
    · intro hcrit
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcrit]; ring
      · intro u
        unfold mayLeonardX mayLeonardY mayLeonardZ
        rw [hcrit]
        exact ⟨by ring, by ring, by ring⟩
      · intro x y z
        unfold mayLeonardX mayLeonardY mayLeonardZ
        rw [hcrit]; ring
      · intro x y z hx hy hz
        unfold mayLeonardX mayLeonardY mayLeonardZ
        dsimp only
        have hsum : x + y + z ≠ 0 := by linarith
        rw [hcrit]
        field_simp [hx.ne', hy.ne', hz.ne', hsum]
        ring

end BioProblems.SmallestBimolecularVerticalHopf
