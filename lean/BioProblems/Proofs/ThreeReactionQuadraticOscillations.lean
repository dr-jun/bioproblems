import BioProblems.Statements.ThreeReactionQuadraticOscillations

/-!
# Proofs for Oscillations in Three-Reaction Quadratic Mass-Action Systems

Complete machine-checked Lean 4 proofs for Murad Banaji, Balázs Boros, and Josef Hofbauer (2023),
*Studies in Applied Mathematics* 152(1):249-278, arXiv:2304.02303, including universal
supercriticality (`l_1 < 0`) for all Case 9 and Case 10 networks and formal counterexamples +
corrections for four verbatim published errata.
-/

namespace BioProblems.ThreeReactionQuadraticOscillations

/-! ### Helper lemma: exact real closed form of Kuznetsov's first Lyapunov coefficient -/

private lemma quadFirstLyapunov_closed_form
    (a b fxx fxy fyy gxx gxy gyy w : ℝ) (hb : b ≠ 0) (hw : 0 < w) :
    quadFirstLyapunov a b fxx fxy fyy gxx gxy gyy w =
      -(((fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 - w ^ 2) +
            a * (2 * fxy * b - 2 * fyy * a) + b * (2 * gxy * b - 2 * gyy * a)) *
          (-(a * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 + w ^ 2)) +
             b * (gxx * b ^ 2 - 2 * gxy * a * b + gyy * (a ^ 2 + w ^ 2)))) +
         (w ^ 2 * (2 * fxy * b - 2 * fyy * a) -
            a * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 - w ^ 2)) -
            b * (gxx * b ^ 2 - 2 * gxy * a * b + gyy * (a ^ 2 - w ^ 2))) *
          (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 + w ^ 2)))) /
      (8 * w ^ 3 * b ^ 2) := by
  have hwne : w ≠ 0 := ne_of_gt hw
  have hinv : (2 * Complex.I * (w : ℂ) * (b : ℂ))⁻¹ =
      (((1 / (2 * w * b) : ℝ) : ℂ)) * (-Complex.I) := by
    apply inv_eq_of_mul_eq_one_right
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwne
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hwC, hbC]
    linear_combination -hI2
  unfold quadFirstLyapunov hopfRightEig hopfRightEigConj hopfLeftEigBar quadBilinear
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hinv]
  set s : ℝ := 1 / (2 * w * b)
  set B1 := (fxx : ℂ) * (b : ℂ) * (b : ℂ) +
      (fxy : ℂ) * ((b : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) +
        (Complex.I * (w : ℂ) - (a : ℂ)) * (b : ℂ)) +
      (fyy : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) * (Complex.I * (w : ℂ) - (a : ℂ))
  set B2 := (gxx : ℂ) * (b : ℂ) * (b : ℂ) +
      (gxy : ℂ) * ((b : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) +
        (Complex.I * (w : ℂ) - (a : ℂ)) * (b : ℂ)) +
      (gyy : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) * (Complex.I * (w : ℂ) - (a : ℂ))
  set C1 := (fxx : ℂ) * (b : ℂ) * (b : ℂ) +
      (fxy : ℂ) * ((b : ℂ) * (-Complex.I * (w : ℂ) - (a : ℂ)) +
        (Complex.I * (w : ℂ) - (a : ℂ)) * (b : ℂ)) +
      (fyy : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) * (-Complex.I * (w : ℂ) - (a : ℂ))
  set C2 := (gxx : ℂ) * (b : ℂ) * (b : ℂ) +
      (gxy : ℂ) * ((b : ℂ) * (-Complex.I * (w : ℂ) - (a : ℂ)) +
        (Complex.I * (w : ℂ) - (a : ℂ)) * (b : ℂ)) +
      (gyy : ℂ) * (Complex.I * (w : ℂ) - (a : ℂ)) * (-Complex.I * (w : ℂ) - (a : ℂ))
  set Z20 : ℂ := (-Complex.I) * (Complex.I * (w : ℂ) + (a : ℂ)) * B1 +
      (-Complex.I) * (b : ℂ) * B2
  set Z11 : ℂ := (-Complex.I) * (Complex.I * (w : ℂ) + (a : ℂ)) * C1 +
      (-Complex.I) * (b : ℂ) * C2
  have hdot1 :
      dotProduct (((s : ℂ) * -Complex.I) • ![Complex.I * (w : ℂ) + (a : ℂ), (b : ℂ)]) ![B1, B2] =
      (s : ℂ) * Z20 := by
    simp [dotProduct, Fin.sum_univ_two, Z20]
    ring
  have hdot2 :
      dotProduct (((s : ℂ) * -Complex.I) • ![Complex.I * (w : ℂ) + (a : ℂ), (b : ℂ)]) ![C1, C2] =
      (s : ℂ) * Z11 := by
    simp [dotProduct, Fin.sum_univ_two, Z11]
    ring
  rw [hdot1, hdot2]
  have hmul : ((s : ℂ) * Z20) * ((s : ℂ) * Z11) = ((s ^ 2 : ℝ) : ℂ) * (Z20 * Z11) := by
    push_cast; ring
  rw [hmul, Complex.im_ofReal_mul]
  have hZ20_re : Z20.re = w * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 - w ^ 2) +
      a * (2 * fxy * b - 2 * fyy * a) + b * (2 * gxy * b - 2 * gyy * a)) := by
    dsimp only [Z20, B1, B2]
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_sub]
    ring
  have hZ20_im : Z20.im = w ^ 2 * (2 * fxy * b - 2 * fyy * a) -
      a * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 - w ^ 2)) -
      b * (gxx * b ^ 2 - 2 * gxy * a * b + gyy * (a ^ 2 - w ^ 2)) := by
    dsimp only [Z20, B1, B2]
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_sub]
    ring
  have hZ11_re : Z11.re = w * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 + w ^ 2)) := by
    dsimp only [Z11, C1, C2]
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_sub]
    ring
  have hZ11_im : Z11.im = -(a * (fxx * b ^ 2 - 2 * fxy * a * b + fyy * (a ^ 2 + w ^ 2)) +
      b * (gxx * b ^ 2 - 2 * gxy * a * b + gyy * (a ^ 2 + w ^ 2))) := by
    dsimp only [Z11, C1, C2]
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_sub]
    ring
  rw [Complex.mul_im, hZ20_re, hZ20_im, hZ11_re, hZ11_im]
  dsimp only [s]
  field_simp [hwne, hb]
  ring

/-! ### Theorem 1: Reduced Jacobian Formulas, Dulac Divergence, and Saddle/LVA Obstructions -/

theorem solution_reduced_jacobian_and_saddle_obstructions :
    StatementReducedJacobianAndSaddleObstructions := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Planar Jacobian determinant Eq. (5) and trace Eq. (10)
    intro a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 μ x y hx hy
    unfold planarJacobianAtEq u1 u2 u3 sourceOri
    dsimp only
    constructor
    · simp only [Matrix.det_fin_two_of]
      field_simp [hx, hy]
      ring
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · -- (b) Bendixson-Dulac divergence contribution `(a - 1) * c <= 0`
    intro a c ha0 ha2 hac hnoauto
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · constructor
      · nlinarith
      · constructor <;> intro h <;> omega
    · constructor
      · simp
      · simp
    · have hc0 : c ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnoauto ⟨rfl, hpos⟩
      constructor
      · nlinarith
      · constructor <;> intro h <;> omega
  · -- (c1) 3-species Lemma 9 Case 1 reduced Jacobian determinant
    intro b μ x y z hb hμ hx hy hz
    unfold n3Case1RedJac
    have hdet : (!![μ / x, 0; b * μ / x, -b * μ / y - b * μ / z] : Matrix (Fin 2) (Fin 2) ℝ).det =
        -(μ ^ 2) * b * (1 / (x * y) + 1 / (x * z)) := by
      simp only [Matrix.det_fin_two_of]
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
    have hsum : 0 < 1 / (x * y) + 1 / (x * z) := by positivity
    nlinarith [mul_pos hμ2 hb]
  · -- (c2) 3-species Lemma 9 Case 2 (`n3_saddle.tex`) reduced Jacobian determinant
    intro a b c α β γ m x y z hba hb hc hγ hαβ hm hx hy hz
    unfold n3Case2RedJacMatrix
    dsimp only
    have hdet :
        ((!![(1 : ℝ), -1, a; 0, -1, b] : Matrix (Fin 2) (Fin 3) ℝ) *
          (!![m * (b - a), 0, 0; 0, m * b, 0; 0, 0, m] : Matrix (Fin 3) (Fin 3) ℝ) *
          (!![2, 0, 0; 1, 1, 0; α, β, γ] : Matrix (Fin 3) (Fin 3) ℝ) *
          (!![1 / x, 0, 0; 0, 1 / y, 0; 0, 0, 1 / z] : Matrix (Fin 3) (Fin 3) ℝ) *
          (!![1, 0; 0, 1; 0, -c] : Matrix (Fin 3) (Fin 2) ℝ)).det =
        -(m ^ 2) * (b - a) * b * ((2 - α - β) / (x * y) + c * γ / (x * z)) := by
      rw [Matrix.det_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have hb0 : 0 < b := by linarith
    have h2ab : 0 < 2 - α - β := by linarith
    have hcγ : 0 < c * γ := by nlinarith
    have hsum : 0 < (2 - α - β) / (x * y) + c * γ / (x * z) := by positivity
    have hpref : 0 < m ^ 2 * (b - a) * b := by positivity
    nlinarith
  · -- (c3) 4-species Lemma 10 (`n4_saddle.tex`) reduced Jacobian determinant
    intro m x y z w hm hx hy hz hw
    unfold n4SaddleRedJacMatrix
    dsimp only
    have hdet :
        ((!![(1 : ℝ), -1, 0; 0, -1, 1] : Matrix (Fin 2) (Fin 3) ℝ) *
          (!![m, 0, 0; 0, m, 0; 0, 0, m] : Matrix (Fin 3) (Fin 3) ℝ) *
          (!![(2 : ℝ), 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1] : Matrix (Fin 3) (Fin 4) ℝ) *
          (!![1 / x, 0, 0, 0; 0, 1 / y, 0, 0; 0, 0, 1 / z, 0; 0, 0, 0, 1 / w] :
            Matrix (Fin 4) (Fin 4) ℝ) *
          (!![(1 : ℝ), 0; 0, 1; 0, -1; 0, -1] : Matrix (Fin 4) (Fin 2) ℝ)).det =
        -(m ^ 2) * (2 / (x * y) + 1 / (x * z) + 1 / (x * w)) := by
      rw [Matrix.det_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_four]
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz, ne_of_gt hw]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have hsum : 0 < 2 / (x * y) + 1 / (x * z) + 1 / (x * w) := by positivity
    have hm2 : 0 < m ^ 2 := by positivity
    nlinarith
  · -- (d) Lemma 6 integer classification: planar quadratic `(2,3,2)` with `2X -> 3X` & `u_i > 0`
    intro a2 b2 a3 b3 c2 c3 d2 d3 ha2 hb2 hab2 ha3 hb3 hab3 hac2 hbd2 hac3 hbd3 hori hu1 hu2 hu3
    unfold sourceOriZ at hori
    unfold u1Z at hu1
    unfold u2Z at hu2
    unfold u3Z at hu3
    have hd3_neg : d3 ≤ -1 := by omega
    have hd2_pos : 1 ≤ d2 := by omega
    have hb3_ge1 : 1 ≤ b3 := by omega
    have ha3_0 : a3 = 0 ∧ b3 = 1 := by
      have hcases : (a3 = 0 ∧ b3 = 1) ∨ (a3 = 1 ∧ b3 = 1) ∨ (a3 = 0 ∧ b3 = 2) := by omega
      rcases hcases with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · nlinarith
      · nlinarith
    rcases ha3_0 with ⟨rfl, rfl⟩
    have hd3_eq : d3 = -1 := by omega
    subst hd3_eq
    have hc3_nonneg : 0 ≤ c3 := by omega
    have hc3d2_nonneg : 0 ≤ c3 * d2 := by nlinarith
    have hc2_neg : c2 ≤ -1 := by nlinarith
    have ha2_ge1 : 1 ≤ a2 := by omega
    have ha2b2 : a2 = 1 ∧ b2 = 1 := by
      have hcases : (a2 = 1 ∧ b2 = 0) ∨ (a2 = 2 ∧ b2 = 0) ∨ (a2 = 1 ∧ b2 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · omega
      · omega
      · exact h
    rcases ha2b2 with ⟨rfl, rfl⟩
    have hc2_eq : c2 = -1 := by omega
    subst hc2_eq
    have hc3_eq : c3 = 0 := by nlinarith
    exact ⟨rfl, rfl, rfl, rfl, rfl, hc3_eq, rfl, hd2_pos⟩
  · -- (e) Generalised LVA has `det J = μ^2 * d / (x*y) > 0` and `tr J = μ / x > 0`
    intro d μ x y hd hμ hx hy
    unfold planarJacobianAtEq u1 u2 u3
    dsimp only
    have hdet :
        (!![μ * (2 * 1 * (-1 * -1 - 0 * d) + 1 * -1 * (0 * 0 - 1 * -1) + 0 * 0 * (1 * d - -1 * 0)) / x,
            μ * (0 * 1 * (-1 * -1 - 0 * d) + 1 * -1 * (0 * 0 - 1 * -1) + 1 * 0 * (1 * d - -1 * 0)) / y;
            μ * (2 * 0 * (-1 * -1 - 0 * d) + 1 * d * (0 * 0 - 1 * -1) + 0 * -1 * (1 * d - -1 * 0)) / x,
            μ * (0 * 0 * (-1 * -1 - 0 * d) + 1 * d * (0 * 0 - 1 * -1) + 1 * -1 * (1 * d - -1 * 0)) / y] :
          Matrix (Fin 2) (Fin 2) ℝ).det = μ ^ 2 * d / (x * y) := by
      simp only [Matrix.det_fin_two_of]
      field_simp [ne_of_gt hx, ne_of_gt hy]
      ring
    have htr :
        (!![μ * (2 * 1 * (-1 * -1 - 0 * d) + 1 * -1 * (0 * 0 - 1 * -1) + 0 * 0 * (1 * d - -1 * 0)) / x,
            μ * (0 * 1 * (-1 * -1 - 0 * d) + 1 * -1 * (0 * 0 - 1 * -1) + 1 * 0 * (1 * d - -1 * 0)) / y;
            μ * (2 * 0 * (-1 * -1 - 0 * d) + 1 * d * (0 * 0 - 1 * -1) + 0 * -1 * (1 * d - -1 * 0)) / x,
            μ * (0 * 0 * (-1 * -1 - 0 * d) + 1 * d * (0 * 0 - 1 * -1) + 1 * -1 * (1 * d - -1 * 0)) / y] :
          Matrix (Fin 2) (Fin 2) ℝ).trace = μ / x := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hd0 : 0 < d := by linarith
    refine ⟨hdet, ?_, htr, ?_⟩
    · rw [hdet]; positivity
    · rw [htr]; positivity

/-! ### Theorem 2: Conservation Laws, Centers, and Published Errata 1 & 2 -/

theorem solution_conservation_centers_and_errata_one_two :
    StatementConservationCentersAndErrataOneTwo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Generalised Lotka first integral
    intro c d k1 k2 k3 x y hx hy
    unfold genLotkaXdot genLotkaYdot
    field_simp [hx, hy]
    ring
  · -- (b) 3-species rank-2 zero-diagonal Lotka-Volterra first integral
    intro d1 d2 d3 b12 b13 b21 b23 b31 b32 x1 x2 x3 h12 h13 h23 hd1 hd2 hd3 hx1 hx2 hx3
    have hb21 : b21 = -(d1 * b12) / d2 := by
      field_simp [hd2]; linarith
    have hb13 : b13 = -(d3 * b31) / d1 := by
      field_simp [hd1]; linarith
    have hb32 : b32 = -(d2 * b23) / d3 := by
      field_simp [hd3]; linarith
    constructor
    · rw [hb21, hb13, hb32]
      field_simp [hd1, hd2, hd3]
      ring
    · rw [hb21, hb13, hb32]
      field_simp [hd1, hd2, hd3, hx1, hx2, hx3]
      ring
  · -- (c) Family (eq:two_param_families_right) conservation & first integral
    intro c d k1 k2 k3 x y z hx hy hz
    unfold familyRightXdot familyRightYdot familyRightZdot
    constructor
    · ring
    · field_simp [hx, hy, hz]
      ring
  · -- (d) Published Erratum 1 (`3_rank_two.tex` L183)
    intro c d k1 k2 k3 t hc hd hk1 hk2 hk3 ht
    unfold familyRightPrintedRay familyRightTrueRay
      familyRightXdot familyRightYdot familyRightZdot
    dsimp only
    have hpos_pref : 0 < c * d * k1 * k2 * k3 * t ^ 2 := by positivity
    have hpos_pref2 : 0 < c ^ 2 * d * k1 * k2 * k3 * t ^ 2 := by positivity
    have hct : 0 < c * t := by positivity
    refine ⟨by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring, ?_⟩
    · intro hk1_ne
      have hsub : k1 - 1 ≠ 0 := sub_ne_zero.mpr hk1_ne
      constructor
      · have hmul : c ^ 2 * d * k1 * k2 * k3 * t ^ 2 * (k1 - 1) ≠ 0 :=
          mul_ne_zero (ne_of_gt hpos_pref2) hsub
        intro h0
        apply hmul
        linarith
      · have hmul : c * d * k1 * k2 * k3 * t ^ 2 * (k1 - 1) ≠ 0 :=
          mul_ne_zero (ne_of_gt hpos_pref) hsub
        intro h0
        apply hmul
        linarith
    · have hD : t * k3 * c * d - t * k1 * c + c * (t * k2) = c * t * (k2 + k3 * d - k1) := by ring
      rw [hD]
      constructor
      · intro hlt
        nlinarith
      · intro hlt
        nlinarith
  · -- (e1) Published Erratum 2 (`4_planar.tex` L167): printed Case 7 condition is unsatisfiable
    intro c1 c2 c3 d1 d2 d3 h
    rcases h with ⟨_, hd1, _, _, hsd1, hsd2⟩
    rw [hd1] at hsd1
    unfold sgnZ at hsd1
    simp at hsd1
    exact hsd2 hsd1.symm
  · -- (e2) Corrected Case 7 condition ↔ `c3 = 0 ∧ d1 = 0 ∧ u_i > 0`
    intro c1 c2 c3 d1 d2 d3
    unfold case7Corrected sgnZ u1Z u2Z u3Z
    constructor
    · rintro ⟨rfl, rfl, h1, h2, h3, h4⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
        by_cases hc2 : 0 < c2 <;> by_cases hc2' : c2 < 0 <;>
        by_cases hd3 : 0 < d3 <;> by_cases hd3' : d3 < 0 <;>
        by_cases hc1 : 0 < c1 <;> by_cases hc1' : c1 < 0 <;>
        by_cases hd2 : 0 < d2 <;> by_cases hd2' : d2 < 0 <;>
        simp_all <;> nlinarith
    · rintro ⟨rfl, rfl, hu1, hu2, hu3⟩
      have hc1_ne : c1 ≠ 0 := by intro h; rw [h] at hu2; omega
      have hd2_ne : d2 ≠ 0 := by intro h; rw [h] at hu3; omega
      have hd3_ne : d3 ≠ 0 := by intro h; rw [h] at hu2; omega
      have hc2_ne : c2 ≠ 0 := by intro h; rw [h] at hu1; omega
      rcases lt_or_gt_of_ne hc1_ne with hc1 | hc1 <;>
        rcases lt_or_gt_of_ne hc2_ne with hc2 | hc2 <;>
        rcases lt_or_gt_of_ne hd2_ne with hd2 | hd2 <;>
        rcases lt_or_gt_of_ne hd3_ne with hd3 | hd3 <;>
        try (exfalso; nlinarith)
      · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp [not_lt.mpr (le_of_lt hc1), not_lt.mpr (le_of_lt hd2), hc1, hc2, hd2, hd3]
      · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp [not_lt.mpr (le_of_lt hc2), not_lt.mpr (le_of_lt hd3), hc1, hc2, hd2, hd3]
  · -- (e3) Classical Lotka satisfies corrected Case 7
    unfold case7Corrected sgnZ
    decide

/-! ### Theorem 3: Planar Hopf Classification (Cases 8, 9, 10), Molecularities & Erratum 3 -/

theorem solution_planar_hopf_classification_and_case10_erratum :
    StatementPlanarHopfClassificationAndCase10Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) Case 8 `u_i > 0 ↔ d3/c3 < 1 < d1/c1`
    intro c1 c3 d1 d3 hc1 hc3 hd1 _
    unfold u1 u2 u3
    constructor
    · rintro ⟨hu1, _, hu3⟩
      constructor
      · rw [div_lt_one hc3]; linarith
      · rw [one_lt_div hc1]; linarith
    · rintro ⟨h1, h2⟩
      have h1' : d3 < c3 := (div_lt_one hc3).mp h1
      have h2' : c1 < d1 := (one_lt_div hc1).mp h2
      refine ⟨by linarith, ?_, by linarith⟩
      nlinarith
  · -- (a2) Case 8 minimum molecularity >= 5
    intro c1 c3 d1 d3 hc1 hc3 hd1 hd3 h1 h2
    omega
  · -- (b1) Case 9 trace numerators
    intro c1 c2 c3 d1 d2 d3
    unfold u1 u2 u3
    dsimp only
    constructor <;> ring
  · -- (b2) Case 9 `d1 = 0` integer impossibility
    intro c1 c2 c3 d2 d3 hc2 hc3 hd3 hu1 hu2 hu3 heq
    unfold u1Z at hu1 heq
    unfold u2Z at hu2
    unfold u3Z at hu3 heq
    have hc1_pos : 0 < c1 := by
      have hprod : 0 < c1 * (c2 * d3 - c3 * d2) := by
        rw [heq]
        by_cases hc3_0 : c3 = 0
        · rw [hc3_0] at heq
          have hc1_0 : c1 = 0 := by nlinarith
          rw [hc1_0] at hu2; omega
        · have hc3_p : 0 < c3 := by omega
          nlinarith
      nlinarith
    have hd3_eq : d3 = -1 := by
      have hd3_neg : d3 < 0 := by nlinarith
      omega
    subst hd3_eq
    have hd2_pos : 0 < d2 := by nlinarith
    have hc3_pos : 0 < c3 := by
      by_contra h0
      have hc3_0 : c3 = 0 := by omega
      rw [hc3_0] at heq
      nlinarith
    have hc2_neg : c2 < 0 := by
      have : 0 < c2 * (-1) - c3 * d2 := hu1
      nlinarith
    have hc2_eq : c2 = -1 := by omega
    subst hc2_eq
    nlinarith
  · -- (b3) Case 9 (`c3 > 0`) slope-inequality equivalence
    intro c1 c3 d1 d2 d3 hc1 hc3 hd1
    unfold u1 u2 u3
    have hEq : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) = (c1 * d3 + c3 * d1) / (2 * c1 * c3) := by
      field_simp [ne_of_gt hc1, ne_of_gt hc3]
    constructor
    · rintro ⟨_, _, hu3, htr⟩
      have h1 : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < -d2 := by
        rw [hEq, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c1 * c3)]
        linarith
      have h2 : -d2 < d1 / c1 := by
        rw [lt_div_iff₀ hc1]
        linarith
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h2' : -d2 * c1 < d1 := (lt_div_iff₀ hc1).mp (by linarith)
      have h1' : c1 * d3 + c3 * d1 < -d2 * (2 * c1 * c3) := by
        have : (c1 * d3 + c3 * d1) / (2 * c1 * c3) < -d2 := by linarith
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c1 * c3)).mp this
      have htr : c3 * (c1 * d2 - -1 * d1) < c1 * (-1 * d3 - c3 * d2) := by linarith
      have hu3 : 0 < c1 * d2 - -1 * d1 := by linarith
      have hu1 : 0 < -1 * d3 - c3 * d2 := by
        have : 0 < c1 * (-1 * d3 - c3 * d2) := by nlinarith
        nlinarith
      have hu2 : 0 < c3 * d1 - c1 * d3 := by nlinarith
      exact ⟨hu1, hu2, hu3, htr⟩
  · -- (b4) Exact enumeration of ALL 4 tetramolecular Case 9 Hopf networks
    intro c1 c3 d1 d2 d3 hc1 hc3 hd1 hd2 hd3 hmol1 hmol2 hmol3 hu1 hu2 hu3 htr
    unfold u1Z at hu1 htr
    unfold u2Z at hu2
    unfold u3Z at hu3 htr
    have hc1_eq : c1 = 1 := by omega
    have hd1_eq : d1 = 1 := by omega
    subst hc1_eq; subst hd1_eq
    have hd2_ge0 : 0 ≤ d2 := by omega
    have hd2_le3 : d2 ≤ 3 := by omega
    have hc3_eq : c3 = 0 := by nlinarith
    subst hc3_eq
    have hd3_eq : d3 = -1 := by omega
    refine ⟨rfl, rfl, rfl, hd3_eq, ?_⟩
    omega
  · -- (c1) Case 10 trace numerators
    intro c1 c2 c3 d1 d2 d3
    unfold u1 u2 u3
    dsimp only
    constructor <;> ring
  · -- (c2) Case 10 slope-inequality equivalence
    intro c1 c3 d1 d3 hc1 hc3 hd1 _
    unfold u1 u2 u3
    have hEq : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) = (c1 * d3 + c3 * d1) / (2 * c1 * c3) := by
      field_simp [ne_of_gt hc1, ne_of_gt hc3]
    constructor
    · rintro ⟨_, _, hu3, htr⟩
      have h1 : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < 1 := by
        rw [hEq, div_lt_one (by positivity : (0 : ℝ) < 2 * c1 * c3)]
        linarith
      have h2 : 1 < d1 / c1 := by
        rw [one_lt_div hc1]
        linarith
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h2' : c1 < d1 := (one_lt_div hc1).mp h2
      have h1' : c1 * d3 + c3 * d1 < 2 * c1 * c3 := by
        rw [hEq] at h1
        exact (div_lt_one (by positivity : (0 : ℝ) < 2 * c1 * c3)).mp h1
      have htr : c3 * (c1 * -1 - -1 * d1) < c1 * (-1 * d3 - c3 * -1) := by linarith
      have hu3 : 0 < c1 * -1 - -1 * d1 := by linarith
      have hu1 : 0 < -1 * d3 - c3 * -1 := by
        have : 0 < c1 * (c3 - d3) := by nlinarith
        nlinarith
      have hu2 : 0 < c3 * d1 - c1 * d3 := by nlinarith
      exact ⟨hu1, hu2, hu3, htr⟩
  · -- (c3) Case 10 no hexamolecular network (`mol >= 7`) & exact heptamolecular characterization
    intro c1 c3 d1 d3 hc1 hc3 hd1 hd3 hu1 hu2 hu3 htr
    unfold u1Z at hu1 htr
    unfold u2Z at hu2
    unfold u3Z at hu3 htr
    have hd1_gt : c1 < d1 := by omega
    have hc1d3_nonneg : 0 ≤ c1 * d3 := by nlinarith
    have hd1_lt : d1 < 2 * c1 := by nlinarith
    have hc1_ge2 : 2 ≤ c1 := by omega
    have hd1_ge3 : 3 ≤ d1 := by omega
    refine ⟨by omega, ?_⟩
    intro hle7
    have hc1_eq : c1 = 2 := by omega
    have hd1_eq : d1 = 3 := by omega
    subst hc1_eq; subst hd1_eq
    refine ⟨rfl, rfl, ?_⟩
    omega
  · -- (d) Published Erratum 3 (`case_10.tex` L17)
    intro d k1 k2 k3 x y hd hk3
    unfold case10HeptaYdotPrinted case10HeptaYdotTrue
    have h2dk3 : 0 < 2 * d * k3 := by positivity
    refine ⟨by ring, ?_, by nlinarith, by nlinarith⟩
    intro hEq
    linarith

/-! ### Theorem 4: Universal Supercriticality (`l_1 < 0`) for ALL Case 9 & Case 10 Networks -/

theorem solution_general_supercriticality_case9_and_10 :
    StatementGeneralSupercriticalityCase9And10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Kuznetsov eigenvector normalization
    intro a b c w hb hw hw2
    have hwne : w ≠ 0 := ne_of_gt hw
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwne
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hw2C : (w : ℂ) ^ 2 = -((a : ℂ) ^ 2) - (b : ℂ) * (c : ℂ) := by exact_mod_cast hw2
    constructor
    · ext i
      fin_cases i
      · simp [hopfRightEig, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [hopfRightEig, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -(w : ℂ) ^ 2 * hI2 + hw2C
    · unfold hopfLeftEigBar hopfRightEig
      simp [dotProduct, Fin.sum_univ_two]
      field_simp [Complex.I_ne_zero, hwC, hbC]
      linear_combination -(2 * (w : ℂ)) * hI2
  · -- (b) ALL Case 9 networks with `c3 > 0`
    intro c1 c3 d1 d2 d3 hc1 hc3 hd1 hslope1 hslope2
    dsimp only
    set v1 := u1 (-1) c3 d2 d3
    set v2 := u2 c1 c3 d1 d3
    set v3 := u3 c1 (-1) d1 d2
    set A9 := c1 * v1 - c3 * v3
    set B9 := d1 * v1
    set a := B9 * A9
    set b := -c1 * d1 * v1 ^ 2
    set c := A9 * (2 * d1 * v1 + d2 * v2)
    set w2 := d1 * v1 ^ 2 * v2 * v3 * A9
    set w := Real.sqrt w2
    set r1 := d1 / c1
    set al := r1 + d2
    set be := -2 * d2 - r1 - d3 / c3
    have hEq_slope : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) = (c1 * d3 + c3 * d1) / (2 * c1 * c3) := by
      field_simp [ne_of_gt hc1, ne_of_gt hc3]
    have h2' : -d2 * c1 < d1 := (lt_div_iff₀ hc1).mp hslope2
    have h1' : c1 * d3 + c3 * d1 < -d2 * (2 * c1 * c3) := by
      have : (c1 * d3 + c3 * d1) / (2 * c1 * c3) < -d2 := by linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c1 * c3)).mp this
    have hv3_pos : 0 < v3 := by dsimp only [v3, u3]; linarith
    have hA9_pos : 0 < A9 := by dsimp only [A9, v1, v3, u1, u3]; linarith
    have hv1_pos : 0 < v1 := by
      have : 0 < c1 * v1 := by nlinarith
      nlinarith
    have hv2_pos : 0 < v2 := by dsimp only [v2, u2]; nlinarith
    have hr1_pos : 0 < r1 := by positivity
    have hal_pos : 0 < al := by dsimp only [al, r1]; linarith
    have hbe_pos : 0 < be := by dsimp only [be, r1]; linarith
    have hw2_pos : 0 < w2 := by positivity
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
    have hw_sq : w ^ 2 = w2 := Real.sq_sqrt (le_of_lt hw2_pos)
    have hb_ne : b ≠ 0 := by
      have : b < 0 := by nlinarith [mul_pos (mul_pos hc1 hd1) (sq_pos_of_pos hv1_pos)]
      exact ne_of_lt this
    have hw2_eq : w2 = -a ^ 2 - b * c := by
      dsimp only [w2, a, b, c, A9, B9, v1, v2, v3, u1, u2, u3]
      ring
    have hL1_eq :
        quadFirstLyapunov a b (2 * B9 * c1 * v1) (-B9 * v2) 0
          (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w =
        -(c1 ^ 3 * c3 ^ 3 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
          (2 * al * be ^ 2 + be ^ 3 + r1 * al * (2 * al + 3 * be))) / (2 * w ^ 3) := by
      rw [quadFirstLyapunov_closed_form a b (2 * B9 * c1 * v1) (-B9 * v2) 0
            (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w hb_ne hw_pos]
      have hfactor :
          -(c1 ^ 3 * c3 ^ 3 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
            (2 * al * be ^ 2 + be ^ 3 + r1 * al * (2 * al + 3 * be))) =
          c1 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
            (4 * c1 ^ 2 * c3 ^ 2 * d2 ^ 2 * d3 + 4 * c1 ^ 2 * c3 * d2 * d3 ^ 2 + c1 ^ 2 * d3 ^ 3 +
             3 * c1 * c3 ^ 2 * d1 * d2 * d3 + c1 * c3 * d1 * d3 ^ 2 + c3 ^ 3 * d1 ^ 2 * d2 +
             2 * c3 ^ 2 * d1 ^ 2 * d3) := by
        dsimp only [r1, al, be]
        field_simp [ne_of_gt hc1, ne_of_gt hc3]
        ring
      rw [hfactor]
      have hnum :
          -(((2 * B9 * c1 * v1 * b ^ 2 - 2 * (-B9 * v2) * a * b + 0 * (a ^ 2 - w ^ 2) +
                a * (2 * (-B9 * v2) * b - 2 * 0 * a) + b * (2 * (A9 * d2 * v2) * b - 2 * 0 * a)) *
              (-(a * (2 * B9 * c1 * v1 * b ^ 2 - 2 * (-B9 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)) +
                 b * (2 * A9 * d1 * v1 * b ^ 2 - 2 * (A9 * d2 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)))) +
             (w ^ 2 * (2 * (-B9 * v2) * b - 2 * 0 * a) -
                a * (2 * B9 * c1 * v1 * b ^ 2 - 2 * (-B9 * v2) * a * b + 0 * (a ^ 2 - w ^ 2)) -
                b * (2 * A9 * d1 * v1 * b ^ 2 - 2 * (A9 * d2 * v2) * a * b + 0 * (a ^ 2 - w ^ 2))) *
              (2 * B9 * c1 * v1 * b ^ 2 - 2 * (-B9 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)))) =
          (4 * b ^ 2) * (c1 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
            (4 * c1 ^ 2 * c3 ^ 2 * d2 ^ 2 * d3 + 4 * c1 ^ 2 * c3 * d2 * d3 ^ 2 + c1 ^ 2 * d3 ^ 3 +
             3 * c1 * c3 ^ 2 * d1 * d2 * d3 + c1 * c3 * d1 * d3 ^ 2 + c3 ^ 3 * d1 ^ 2 * d2 +
             2 * c3 ^ 2 * d1 ^ 2 * d3)) := by
        rw [hw_sq]
        dsimp only [w2, a, b, A9, B9, v1, v2, v3, u1, u2, u3]
        ring
      rw [hnum]
      field_simp [ne_of_gt hw_pos, hb_ne]
      ring
    refine ⟨?_, ?_, hw2_pos, by rw [hw_sq, hw2_eq], hL1_eq, ?_⟩
    · unfold case9ScaledF u1 u2 u3; dsimp only; ring
    · unfold case9ScaledG u1 u2 u3; dsimp only; ring
    · rw [hL1_eq]
      have hpos_num :
          0 < c1 ^ 3 * c3 ^ 3 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
            (2 * al * be ^ 2 + be ^ 3 + r1 * al * (2 * al + 3 * be)) := by positivity
      have hpos_den : 0 < 2 * w ^ 3 := by positivity
      rw [div_lt_iff₀ hpos_den]
      linarith
  · -- (c) ALL Case 9 networks with `c3 = 0, d3 = -1`
    intro c1 d1 d2 hc1 hd1 hslope
    dsimp only
    set v3 := c1 * d2 + d1
    set a := c1 * d1
    set b := -c1 * d1
    set c := c1 * (2 * d1 + c1 * d2)
    set w2 := c1 ^ 2 * d1 * v3
    set w := Real.sqrt w2
    have hv3_pos : 0 < v3 := by
      have : -d2 * c1 < d1 := (lt_div_iff₀ hc1).mp hslope
      dsimp only [v3]; linarith
    have hw2_pos : 0 < w2 := by positivity
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
    have hw_sq : w ^ 2 = w2 := Real.sq_sqrt (le_of_lt hw2_pos)
    have hb_ne : b ≠ 0 := by
      have : b < 0 := by nlinarith
      exact ne_of_lt this
    have hw2_eq : w2 = -a ^ 2 - b * c := by
      dsimp only [w2, a, b, c, v3]; ring
    have hL1_eq :
        quadFirstLyapunov a b (2 * d1 * c1 * 1) (-d1 * c1) 0
          (2 * c1 * d1 * 1) (c1 * d2 * c1) 0 w =
        -(c1 ^ 5 * d1 ^ 3 * v3 ^ 2) / (2 * w ^ 3) := by
      rw [quadFirstLyapunov_closed_form a b (2 * d1 * c1 * 1) (-d1 * c1) 0
            (2 * c1 * d1 * 1) (c1 * d2 * c1) 0 w hb_ne hw_pos]
      have hnum :
          -(((2 * d1 * c1 * 1 * b ^ 2 - 2 * (-d1 * c1) * a * b + 0 * (a ^ 2 - w ^ 2) +
                a * (2 * (-d1 * c1) * b - 2 * 0 * a) + b * (2 * (c1 * d2 * c1) * b - 2 * 0 * a)) *
              (-(a * (2 * d1 * c1 * 1 * b ^ 2 - 2 * (-d1 * c1) * a * b + 0 * (a ^ 2 + w ^ 2)) +
                 b * (2 * c1 * d1 * 1 * b ^ 2 - 2 * (c1 * d2 * c1) * a * b + 0 * (a ^ 2 + w ^ 2)))) +
             (w ^ 2 * (2 * (-d1 * c1) * b - 2 * 0 * a) -
                a * (2 * d1 * c1 * 1 * b ^ 2 - 2 * (-d1 * c1) * a * b + 0 * (a ^ 2 - w ^ 2)) -
                b * (2 * c1 * d1 * 1 * b ^ 2 - 2 * (c1 * d2 * c1) * a * b + 0 * (a ^ 2 - w ^ 2))) *
              (2 * d1 * c1 * 1 * b ^ 2 - 2 * (-d1 * c1) * a * b + 0 * (a ^ 2 + w ^ 2)))) =
          -(4 * b ^ 2) * (c1 ^ 5 * d1 ^ 3 * v3 ^ 2) := by
        rw [hw_sq]
        dsimp only [w2, a, b, v3]
        ring
      rw [hnum]
      field_simp [ne_of_gt hw_pos, hb_ne]
      ring
    refine ⟨?_, ?_, hw2_pos, by rw [hw_sq, hw2_eq], hL1_eq, ?_⟩
    · unfold case9ScaledF u1 u2 u3; dsimp only; ring
    · unfold case9ScaledG u1 u2 u3; dsimp only; ring
    · rw [hL1_eq]
      have hpos_num : 0 < c1 ^ 5 * d1 ^ 3 * v3 ^ 2 := by positivity
      have hpos_den : 0 < 2 * w ^ 3 := by positivity
      rw [div_lt_iff₀ hpos_den]
      linarith
  · -- (d) ALL Case 10 networks: exact single-monomial first Lyapunov coefficient `< 0`
    intro c1 c3 d1 d3 hc1 hc3 hd1 _ hslope1 hslope2
    dsimp only
    set v1 := u1 (-1) c3 (-1) d3
    set v2 := u2 c1 c3 d1 d3
    set v3 := u3 c1 (-1) d1 (-1)
    set A10 := c1 * v1 - c3 * v3
    set B10 := v2
    set a := A10 * B10
    set b := -(v2 ^ 2)
    set c := A10 * (2 * d1 * v1 - v2)
    set w2 := 2 * v1 * v2 ^ 2 * v3 * A10
    set w := Real.sqrt w2
    have h2' : c1 < d1 := (one_lt_div hc1).mp hslope2
    have hEq_slope : (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) = (c1 * d3 + c3 * d1) / (2 * c1 * c3) := by
      field_simp [ne_of_gt hc1, ne_of_gt hc3]
    have h1' : c1 * d3 + c3 * d1 < 2 * c1 * c3 := by
      rw [hEq_slope] at hslope1
      exact (div_lt_one (by positivity : (0 : ℝ) < 2 * c1 * c3)).mp hslope1
    have hv3_pos : 0 < v3 := by dsimp only [v3, u3]; linarith
    have hA10_pos : 0 < A10 := by dsimp only [A10, v1, v3, u1, u3]; linarith
    have hv1_pos : 0 < v1 := by
      have : 0 < c1 * v1 := by nlinarith
      nlinarith
    have hv2_pos : 0 < v2 := by dsimp only [v2, u2]; nlinarith
    have hw2_pos : 0 < w2 := by positivity
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
    have hw_sq : w ^ 2 = w2 := Real.sq_sqrt (le_of_lt hw2_pos)
    have hb_ne : b ≠ 0 := by
      have : b < 0 := by nlinarith [sq_pos_of_pos hv2_pos]
      exact ne_of_lt this
    have hw2_eq : w2 = -a ^ 2 - b * c := by
      dsimp only [w2, a, b, c, A10, B10, v1, v2, v3, u1, u2, u3]
      ring
    have hL1_eq :
        quadFirstLyapunov a b (2 * B10 * c1 * v1) (-B10 * v2) 0
          (2 * A10 * d1 * v1) (-A10 * v2) 0 w =
        -(2 * c3 * v1 * v2 ^ 7 * v3 ^ 2 * A10) / w ^ 3 := by
      rw [quadFirstLyapunov_closed_form a b (2 * B10 * c1 * v1) (-B10 * v2) 0
            (2 * A10 * d1 * v1) (-A10 * v2) 0 w hb_ne hw_pos]
      have hnum :
          -(((2 * B10 * c1 * v1 * b ^ 2 - 2 * (-B10 * v2) * a * b + 0 * (a ^ 2 - w ^ 2) +
                a * (2 * (-B10 * v2) * b - 2 * 0 * a) + b * (2 * (-A10 * v2) * b - 2 * 0 * a)) *
              (-(a * (2 * B10 * c1 * v1 * b ^ 2 - 2 * (-B10 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)) +
                 b * (2 * A10 * d1 * v1 * b ^ 2 - 2 * (-A10 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)))) +
             (w ^ 2 * (2 * (-B10 * v2) * b - 2 * 0 * a) -
                a * (2 * B10 * c1 * v1 * b ^ 2 - 2 * (-B10 * v2) * a * b + 0 * (a ^ 2 - w ^ 2)) -
                b * (2 * A10 * d1 * v1 * b ^ 2 - 2 * (-A10 * v2) * a * b + 0 * (a ^ 2 - w ^ 2))) *
              (2 * B10 * c1 * v1 * b ^ 2 - 2 * (-B10 * v2) * a * b + 0 * (a ^ 2 + w ^ 2)))) =
          -(16 * b ^ 2) * (c3 * v1 * v2 ^ 7 * v3 ^ 2 * A10) := by
        rw [hw_sq]
        dsimp only [w2, a, b, A10, B10, v1, v2, v3, u1, u2, u3]
        ring
      rw [hnum]
      field_simp [ne_of_gt hw_pos, hb_ne]
      ring
    refine ⟨?_, ?_, hw2_pos, by rw [hw_sq, hw2_eq], hL1_eq, ?_⟩
    · unfold case10ScaledF u1 u2 u3; dsimp only; ring
    · unfold case10ScaledG u1 u2 u3; dsimp only; ring
    · rw [hL1_eq]
      have hpos_num : 0 < 2 * c3 * v1 * v2 ^ 7 * v3 ^ 2 * A10 := by positivity
      have hpos_den : 0 < w ^ 3 := by positivity
      rw [div_lt_iff₀ hpos_den]
      linarith

/-! ### Theorem 5: Lifted LVA, Published Erratum 4, and Octomolecular Bogdanov-Takens -/

theorem solution_lifted_lva_erratum_four_and_bogdanov_takens :
    StatementLiftedLVAErratumFourAndBogdanovTakens := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) Lifted LVA 3D equilibrium ray
    intro d k1 k2 k3 t hk2 hk3
    unfold liftedLvaXdot liftedLvaYdot liftedLvaZdot
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [ne_of_gt hk2, ne_of_gt hk3] <;> ring
  · -- (a2) Coordinate reduction `(v, w) = (y/x, 1/x)` with time factor `w`
    intro d k1 k2 k3 C x y hx
    unfold liftedLvaXdot liftedLvaYdot liftedLvaVdot liftedLvaWdot
    dsimp only
    constructor <;> field_simp [hx] <;> ring
  · -- (a3) Exact Lyapunov orbital derivative `Vdot = k2 * (k2 - k3) * (v - vb)^2`
    intro d k1 k2 k3 C v w hk2 hk3 hC hv hw
    unfold liftedLvaVdot liftedLvaWdot
    dsimp only
    field_simp [ne_of_gt hk2, ne_of_gt hk3, hC, ne_of_gt hv, ne_of_gt hw]
    ring
  · -- (b1) Published Erratum 4 (`5_n_species.tex` L53): exact iff for positive equilibrium
    intro d k1 k2 k3 C hd hk1 hk2 hk3
    unfold liftedLvaVdot liftedLvaWdot
    constructor
    · rintro ⟨v, w, hv, hw, hvd, hwd⟩
      have hv_eq : v = k1 / k2 := by
        have hfac : -k1 + k2 * v = 0 := by
          rcases mul_eq_zero.mp hwd with h0 | h1
          · exact absurd h0 (ne_of_gt hw)
          · exact h1
        field_simp [ne_of_gt hk2]
        linarith
      have hfac2 : (d * k2 - k1) + (k2 - k3) * v - k3 * C * w = 0 := by
        rcases mul_eq_zero.mp hvd with h0 | h1
        · exact absurd h0 (ne_of_gt hv)
        · exact h1
      rw [hv_eq] at hfac2
      have hCeq : k2 * k3 * C * w = d * k2 ^ 2 - k1 * k3 := by
        have h1 := congrArg (fun z => k2 * z) hfac2
        field_simp [ne_of_gt hk2] at h1
        linarith
      rcases lt_trichotomy C 0 with hCn | rfl | hCp
      · right; left
        refine ⟨hCn, ?_⟩
        have hneg : k2 * k3 * C * w < 0 := by nlinarith [mul_pos (mul_pos hk2 hk3) hw]
        linarith
      · right; right
        refine ⟨rfl, ?_⟩
        linarith
      · left
        refine ⟨hCp, ?_⟩
        have hpos : 0 < k2 * k3 * C * w := by positivity
        linarith
    · rintro (⟨hCp, hgt⟩ | ⟨hCn, hlt⟩ | ⟨rfl, heq⟩)
      · refine ⟨k1 / k2, (d * k2 ^ 2 - k1 * k3) / (k2 * k3 * C), by positivity, ?_, ?_, ?_⟩
        · have hnum : 0 < d * k2 ^ 2 - k1 * k3 := by linarith
          have hden : 0 < k2 * k3 * C := by positivity
          exact div_pos hnum hden
        · field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_gt hCp]; ring
        · field_simp [ne_of_gt hk2]; ring
      · refine ⟨k1 / k2, (d * k2 ^ 2 - k1 * k3) / (k2 * k3 * C), by positivity, ?_, ?_, ?_⟩
        · have hnum : d * k2 ^ 2 - k1 * k3 < 0 := by linarith
          have hden : k2 * k3 * C < 0 := by nlinarith [mul_pos hk2 hk3]
          exact div_pos_of_neg_of_neg hnum hden
        · field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_lt hCn]; ring
        · field_simp [ne_of_gt hk2]; ring
      · refine ⟨k1 / k2, 1, by positivity, by norm_num, ?_, ?_⟩
        · field_simp [ne_of_gt hk2]
          nlinarith
        · field_simp [ne_of_gt hk2]; ring
  · -- (b2) Concrete counterexample witness to `5_n_species.tex` L53
    unfold liftedLvaVdot liftedLvaWdot liftedLvaPredPreyJac
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · simp only [Matrix.det_fin_two_of]; norm_num
    · simp only [Matrix.det_fin_two_of]; norm_num
  · -- (c1) Octomolecular conservation & 5-reaction trimolecular ODE equivalence
    intro k1 k2 k3 x y z
    unfold octoXdot octoYdot octoZdot octoTrimolXdot octoTrimolYdot octoTrimolZdot
    exact ⟨by ring, by ring, by ring, by ring⟩
  · -- (c2) Octomolecular supercritical Bogdanov-Takens bifurcation for all `k2 > 0, C < 0`
    intro k2 C hk2 hC
    dsimp only
    set s6 := Real.sqrt 6
    have hs6_p2 : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs6_p3 : s6 ^ 3 = 6 * s6 := by
      rw [show s6 ^ 3 = s6 ^ 2 * s6 by ring, hs6_p2]
    have hs6_p4 : s6 ^ 4 = 36 := by
      rw [show s6 ^ 4 = (s6 ^ 2) ^ 2 by ring, hs6_p2]; norm_num
    have hs6_gt2 : 2 < s6 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs6_lt3 : s6 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3ps6_pos : 0 < 3 + s6 := by linarith
    have h3ps6_ne : 3 + s6 ≠ 0 := ne_of_gt h3ps6_pos
    have hk2_ne : k2 ≠ 0 := ne_of_gt hk2
    have hs6_ne : s6 ≠ 0 := by linarith
    have hC_ne : C ≠ 0 := ne_of_lt hC
    set k1 := k2 * (3 + s6) / 3
    set k3 := k2 * (-2 * C) / (3 + s6)
    set xb := C * (2 - s6)
    set yb := 3 * k1 / k2 * xb
    have hk1_pos : 0 < k1 := by positivity
    have hk3_pos : 0 < k3 := by
      have h2C : 0 < -2 * C := by linarith
      positivity
    have hxb_pos : 0 < xb := by
      have : 2 - s6 < 0 := by linarith
      nlinarith
    have hyb_pos : 0 < yb := by positivity
    have hj00 : (octoRedJac k1 k2 k3 xb yb) 0 0 = C * k2 * (2 - s6) := by
      unfold octoRedJac
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      dsimp only [k1, k3, xb, yb]
      field_simp [h3ps6_ne, hk2_ne]
      ring_nf
      simp only [hs6_p3, hs6_p2]
      ring
    have hj10 : (octoRedJac k1 k2 k3 xb yb) 1 0 = -C * k2 * s6 := by
      unfold octoRedJac
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [k1, xb, yb]
      field_simp [hk2_ne]
      ring_nf
      simp only [hs6_p2]
      ring
    have hj10_ne : (octoRedJac k1 k2 k3 xb yb) 1 0 ≠ 0 := by
      rw [hj10]
      have : 0 < -C * k2 * s6 := by nlinarith
      exact ne_of_gt this
    have hA_eq :
        btCoeffA (octoRedJac k1 k2 k3 xb yb 0 0) (octoRedJac k1 k2 k3 xb yb 1 0)
          (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 =
        2 * C ^ 2 * k2 ^ 3 * (s6 - 3) / 3 := by
      unfold btCoeffA quadBilinearReal
      rw [hj00, hj10]
      simp [dotProduct, Fin.sum_univ_two]
      dsimp only [k1]
      field_simp [hC_ne, hk2_ne, hs6_ne]
      ring_nf
      simp only [hs6_p4, hs6_p3, hs6_p2]
      ring
    have hB_eq :
        btCoeffB (octoRedJac k1 k2 k3 xb yb 0 0) (octoRedJac k1 k2 k3 xb yb 1 0)
          (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 =
        2 * C * k2 ^ 2 * (s6 - 3) / 3 := by
      unfold btCoeffB quadBilinearReal
      rw [hj00, hj10]
      simp [dotProduct, Fin.sum_univ_two]
      dsimp only [k1]
      field_simp [hC_ne, hk2_ne, hs6_ne]
      ring_nf
      simp only [hs6_p3, hs6_p2]
      ring
    have hA_neg :
        btCoeffA (octoRedJac k1 k2 k3 xb yb 0 0) (octoRedJac k1 k2 k3 xb yb 1 0)
          (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 < 0 := by
      rw [hA_eq]
      have hneg : s6 - 3 < 0 := by linarith
      have hpos : 0 < 2 * C ^ 2 * k2 ^ 3 := by positivity
      nlinarith
    have hB_pos :
        0 < btCoeffB (octoRedJac k1 k2 k3 xb yb 0 0) (octoRedJac k1 k2 k3 xb yb 1 0)
          (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 := by
      rw [hB_eq]
      have hneg : s6 - 3 < 0 := by linarith
      have hk2sq : 0 < k2 ^ 2 := by positivity
      nlinarith [mul_pos_of_neg_of_neg hC hneg]
    refine ⟨hk1_pos, hk3_pos, hxb_pos, hyb_pos, ?_, ?_, ?_, ?_, hj10_ne,
      hA_eq, hB_eq, hA_neg, hB_pos, by nlinarith⟩
    · unfold octoRedXdot
      dsimp only [k1, k3, xb, yb]
      field_simp [h3ps6_ne, hk2_ne]
      ring_nf
      simp only [hs6_p4, hs6_p3, hs6_p2]
      ring
    · unfold octoRedYdot
      dsimp only [k1, xb, yb]
      field_simp [hk2_ne]
      ring
    · unfold octoRedJac
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [k1, k3, xb, yb]
      field_simp [h3ps6_ne, hk2_ne]
      ring_nf
      simp only [hs6_p3, hs6_p2]
      ring
    · unfold octoRedJac
      simp only [Matrix.det_fin_two_of]
      dsimp only [k1, k3, xb, yb]
      field_simp [h3ps6_ne, hk2_ne]
      ring_nf
      simp only [hs6_p4, hs6_p3, hs6_p2]
      ring

end BioProblems.ThreeReactionQuadraticOscillations
