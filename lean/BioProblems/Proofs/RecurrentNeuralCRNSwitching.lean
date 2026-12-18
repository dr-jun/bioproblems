import BioProblems.Statements.RecurrentNeuralCRNSwitching

/-!
# Verified Proofs: Recurrent Neural Chemical Reaction Networks & Learned Bifurcations

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.RecurrentNeuralCRNSwitching` for Dack, Plesa & Ouldridge (2026),
`arXiv:2602.02374`.
-/

namespace BioProblems.Proofs.RecurrentNeuralCRNSwitching

open BioProblems.Statements.RecurrentNeuralCRNSwitching

/-! ### Helper lemmas for chemical activation `sigmaTrue` and sqrt bounds -/

private lemma rad_pos (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    0 < A ^ 2 + 4 * tau * gam := by
  nlinarith [sq_nonneg A]

private lemma sqrt_rad_pos (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    0 < Real.sqrt (A ^ 2 + 4 * tau * gam) :=
  Real.sqrt_pos.mpr (rad_pos gam tau A hgam htau)

private lemma sqrt_rad_sq (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    Real.sqrt (A ^ 2 + 4 * tau * gam) ^ 2 = A ^ 2 + 4 * tau * gam :=
  Real.sq_sqrt (le_of_lt (rad_pos gam tau A hgam htau))

private lemma abs_lt_sqrt_rad (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    |A| < Real.sqrt (A ^ 2 + 4 * tau * gam) := by
  have hpos := sqrt_rad_pos gam tau A hgam htau
  rw [← abs_of_pos hpos, ← sq_lt_sq, sqrt_rad_sq gam tau A hgam htau]
  nlinarith

private lemma sigmaTrue_pos (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    0 < sigmaTrue gam tau A := by
  unfold sigmaTrue
  have h := abs_lt_sqrt_rad gam tau A hgam htau
  have h1 : -A < Real.sqrt (A ^ 2 + 4 * tau * gam) := by linarith [neg_le_abs A]
  exact div_pos (by linarith) (by linarith)

private lemma sigmaTrue_hasDerivAt (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    HasDerivAt (sigmaTrue gam tau) (sigmaTrueDeriv gam tau A) A := by
  have hinner : HasDerivAt (fun u : ℝ => u ^ 2 + 4 * tau * gam) (2 * A) A := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * A) A := by simpa using hasDerivAt_pow 2 A
    simpa using h1.add_const (4 * tau * gam)
  have hne : A ^ 2 + 4 * tau * gam ≠ 0 := ne_of_gt (rad_pos gam tau A hgam htau)
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + 4 * tau * gam))
      ((2 * A) / (2 * Real.sqrt (A ^ 2 + 4 * tau * gam))) A :=
    hinner.sqrt hne
  have hsum := ((hasDerivAt_id A).add hsqrt).div_const (2 * tau)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by
      simp only [Pi.add_apply, id_eq]; unfold sigmaTrue; rfl)).congr_deriv ?_
  unfold sigmaTrueDeriv
  have hsr : Real.sqrt (A ^ 2 + 4 * tau * gam) ≠ 0 := ne_of_gt (sqrt_rad_pos gam tau A hgam htau)
  have ht : tau ≠ 0 := ne_of_gt htau
  field_simp [hsr, ht]

private lemma sigmaTrueDeriv_hasDerivAt (gam tau A : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    HasDerivAt (sigmaTrueDeriv gam tau) (sigmaTrueSecondDeriv gam tau A) A := by
  have hinner : HasDerivAt (fun u : ℝ => u ^ 2 + 4 * tau * gam) (2 * A) A := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * A) A := by simpa using hasDerivAt_pow 2 A
    simpa using h1.add_const (4 * tau * gam)
  have hne : A ^ 2 + 4 * tau * gam ≠ 0 := ne_of_gt (rad_pos gam tau A hgam htau)
  have hsr : Real.sqrt (A ^ 2 + 4 * tau * gam) ≠ 0 := ne_of_gt (sqrt_rad_pos gam tau A hgam htau)
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + 4 * tau * gam))
      ((2 * A) / (2 * Real.sqrt (A ^ 2 + 4 * tau * gam))) A :=
    hinner.sqrt hne
  have hquot := (hasDerivAt_id A).div hsqrt hsr
  have hfull := ((hasDerivAt_const A (1 : ℝ)).add hquot).div_const (2 * tau)
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by
      simp only [Pi.add_apply, Pi.div_apply, id_eq]; unfold sigmaTrueDeriv; rfl)).congr_deriv ?_
  unfold sigmaTrueSecondDeriv
  have hsq := sqrt_rad_sq gam tau A hgam htau
  have ht : tau ≠ 0 := ne_of_gt htau
  simp only [id_eq]
  field_simp [hsr, ht]
  ring_nf
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg A])]
  ring

private lemma sigmaTrue_strictMono (gam tau : ℝ) (hgam : 0 < gam) (htau : 0 < tau) :
    StrictMono (sigmaTrue gam tau) := by
  apply strictMono_of_deriv_pos
  intro A
  rw [(sigmaTrue_hasDerivAt gam tau A hgam htau).deriv]
  unfold sigmaTrueDeriv
  have hsr := sqrt_rad_pos gam tau A hgam htau
  have hlt := abs_lt_sqrt_rad gam tau A hgam htau
  have h1 : -1 < A / Real.sqrt (A ^ 2 + 4 * tau * gam) := by
    rw [lt_div_iff₀ hsr]
    linarith [neg_le_abs A]
  exact div_pos (by linarith) (by linarith)

private lemma sigmaTrue_bounds {gam tau A lo hi : ℝ}
    (htau : 0 < tau) (hlo_nn : 0 ≤ lo) (hhi_nn : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ A ^ 2 + 4 * tau * gam) (hhi : A ^ 2 + 4 * tau * gam ≤ hi ^ 2) :
    (A + lo) / (2 * tau) ≤ sigmaTrue gam tau A ∧ sigmaTrue gam tau A ≤ (A + hi) / (2 * tau) := by
  unfold sigmaTrue
  have h1 : lo ≤ Real.sqrt (A ^ 2 + 4 * tau * gam) := (Real.le_sqrt hlo_nn (by nlinarith)).mpr hlo
  have h2 : Real.sqrt (A ^ 2 + 4 * tau * gam) ≤ hi := Real.sqrt_le_iff.mpr ⟨hhi_nn, hhi⟩
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-! ### Solution 1: Chemical Perceptron Equilibrium, Normal Hyperbolicity & Activation Audit -/

theorem solution_chemical_perceptron_and_activation_audit :
    TargetChemicalPerceptronAndActivationAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro gam tau A hgam htau
    have hsig_pos : 0 < sigmaTrue gam tau A := sigmaTrue_pos gam tau A hgam htau
    have hsig_ne : sigmaTrue gam tau A ≠ 0 := ne_of_gt hsig_pos
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hsq := sqrt_rad_sq gam tau A hgam htau
    have hroot : percRHS A gam tau (sigmaTrue gam tau A) = 0 := by
      unfold percRHS sigmaTrue
      field_simp [htau_ne]
      ring_nf
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg A])]
      ring
    have hfac : ∀ y : ℝ, percRHS A gam tau y =
        -tau * (y - sigmaTrue gam tau A) * (y + gam / (tau * sigmaTrue gam tau A)) := by
      intro y
      have hprod : tau * sigmaTrue gam tau A ^ 2 = gam + A * sigmaTrue gam tau A := by
        unfold percRHS at hroot; linarith
      unfold percRHS
      field_simp [htau_ne, hsig_ne]
      linear_combination (-y) * hprod
    refine ⟨hsig_pos, hroot, hfac, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hfac y]
      have h2pos : 0 < y + gam / (tau * sigmaTrue gam tau A) := by positivity
      constructor
      · intro h
        have h1 : (y - sigmaTrue gam tau A) * (y + gam / (tau * sigmaTrue gam tau A)) = 0 := by
          nlinarith
        have h0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt h2pos)
        linarith
      · intro heq; rw [heq]; ring
    · intro y hy
      rw [hfac y]
      have h2pos : 0 < y + gam / (tau * sigmaTrue gam tau A) := by positivity
      have hprod : 0 < tau * (y + gam / (tau * sigmaTrue gam tau A)) := mul_pos htau h2pos
      have hrew : -tau * (y - sigmaTrue gam tau A) * (y + gam / (tau * sigmaTrue gam tau A)) =
          -(y - sigmaTrue gam tau A) * (tau * (y + gam / (tau * sigmaTrue gam tau A))) := by ring
      rw [hrew]
      constructor
      · intro h; nlinarith
      · intro hlt; nlinarith
    · intro y hy
      rw [hfac y]
      have h2pos : 0 < y + gam / (tau * sigmaTrue gam tau A) := by positivity
      have hprod : 0 < tau * (y + gam / (tau * sigmaTrue gam tau A)) := mul_pos htau h2pos
      have hrew : -tau * (y - sigmaTrue gam tau A) * (y + gam / (tau * sigmaTrue gam tau A)) =
          -(y - sigmaTrue gam tau A) * (tau * (y + gam / (tau * sigmaTrue gam tau A))) := by ring
      rw [hrew]
      constructor
      · intro h; nlinarith
      · intro hgt; nlinarith
    · unfold sigmaTrue
      field_simp [htau_ne]
      ring
    · have h1 : A - 2 * tau * sigmaTrue gam tau A = -Real.sqrt (A ^ 2 + 4 * tau * gam) := by
        unfold sigmaTrue; field_simp [htau_ne]; ring
      rw [h1]
      have hle : 2 * Real.sqrt (tau * gam) ≤ Real.sqrt (A ^ 2 + 4 * tau * gam) := by
        have hnn : 0 ≤ 2 * Real.sqrt (tau * gam) := by positivity
        refine (Real.le_sqrt hnn (by nlinarith)).mpr ?_
        have hsq2 : (2 * Real.sqrt (tau * gam)) ^ 2 = 4 * (tau * gam) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq2]
        nlinarith [sq_nonneg A]
      linarith
  · intro gam tau A hgam htau
    have hsr := sqrt_rad_pos gam tau A hgam htau
    have hlt := abs_lt_sqrt_rad gam tau A hgam htau
    have hsq := sqrt_rad_sq gam tau A hgam htau
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    refine ⟨sigmaTrue_hasDerivAt gam tau A hgam htau,
            sigmaTrueDeriv_hasDerivAt gam tau A hgam htau, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold sigmaTrueDeriv
      have h1 : -1 < A / Real.sqrt (A ^ 2 + 4 * tau * gam) := by
        rw [lt_div_iff₀ hsr]; linarith [neg_le_abs A]
      exact div_pos (by linarith) (by linarith)
    · unfold sigmaTrueDeriv
      have h1 : A / Real.sqrt (A ^ 2 + 4 * tau * gam) < 1 := by
        rw [div_lt_one hsr]; linarith [le_abs_self A]
      have h2 : (1 + A / Real.sqrt (A ^ 2 + 4 * tau * gam)) / (2 * tau) < 2 / (2 * tau) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      have h3 : (2 : ℝ) / (2 * tau) = 1 / tau := by field_simp [htau_ne]
      linarith
    · unfold sigmaTrueSecondDeriv
      exact div_pos (by linarith) (pow_pos hsr 3)
    · unfold sigmaTrue
      have hsym : (-A) ^ 2 + 4 * tau * gam = A ^ 2 + 4 * tau * gam := by ring
      rw [hsym]
      field_simp [htau_ne]
      linear_combination hsq
    · unfold sigmaTrue
      by_cases hA : 0 ≤ A
      · rw [max_eq_left hA]
        have h1 : A < Real.sqrt (A ^ 2 + 4 * tau * gam) := by linarith [le_abs_self A]
        have h2 : A / tau = (2 * A) / (2 * tau) := by field_simp [htau_ne]
        rw [h2]
        exact div_lt_div_of_pos_right (by linarith) (by linarith)
      · push Not at hA
        rw [max_eq_right (le_of_lt hA), zero_div]
        exact sigmaTrue_pos gam tau A hgam htau
    · unfold sigmaTrue
      have hsubadd : Real.sqrt (A ^ 2 + 4 * tau * gam) ≤ |A| + 2 * Real.sqrt (tau * gam) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hsq2 : (|A| + 2 * Real.sqrt (tau * gam)) ^ 2 =
            A ^ 2 + 4 * |A| * Real.sqrt (tau * gam) + 4 * (tau * gam) := by
          have : Real.sqrt (tau * gam) ^ 2 = tau * gam := Real.sq_sqrt (by positivity)
          have : |A| ^ 2 = A ^ 2 := sq_abs A
          nlinarith
        rw [hsq2]
        have : 0 ≤ 4 * |A| * Real.sqrt (tau * gam) := by positivity
        linarith
      have hsq_div : Real.sqrt (tau * gam) / tau = Real.sqrt (gam / tau) := by
        have h1 : (Real.sqrt (tau * gam) / tau) ^ 2 = gam / tau := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [htau_ne]
        rw [← h1, Real.sqrt_sq (by positivity)]
      by_cases hA : 0 ≤ A
      · rw [max_eq_left hA]
        rw [abs_of_nonneg hA] at hsubadd
        have hrhs : A / tau + Real.sqrt (gam / tau) = (2 * A + 2 * Real.sqrt (tau * gam)) / (2 * tau) := by
          rw [← hsq_div]; field_simp [htau_ne]
        rw [hrhs]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      · push Not at hA
        rw [max_eq_right (le_of_lt hA), zero_div, zero_add]
        rw [abs_of_neg hA] at hsubadd
        have hrhs : Real.sqrt (gam / tau) = (2 * Real.sqrt (tau * gam)) / (2 * tau) := by
          rw [← hsq_div]; field_simp [htau_ne]
        rw [hrhs]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · intro gam tau hgam htau
    unfold sigmaTrue
    simp only [max_self, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hsq1 : (Real.sqrt (4 * tau * gam) / (2 * tau)) ^ 2 = gam / tau := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [htau_ne]; ring
    rw [← hsq1, Real.sqrt_sq (by positivity)]
  · intro beta gam mu A sumY hbeta hgam hmu
    refine ⟨by ring, by linarith, by ring, ?_⟩
    rw [show (gam + A * 0 - 0 ^ 2) / mu = gam / mu by ring]
    exact div_pos hgam hmu
  · exact ⟨1, 1, -2, by norm_num, by norm_num, by norm_num⟩
  · intro gam tau A hgam htau
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hsq := sqrt_rad_sq gam tau A hgam htau
    have hsr := sqrt_rad_pos gam tau A hgam htau
    have hlt := abs_lt_sqrt_rad gam tau A hgam htau
    have hres : percRHS A gam tau (sigmaPub gam tau A) =
        -(A * (A - 1) * (A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam)) / (4 * tau)) := by
      unfold percRHS sigmaPub
      rw [← neg_div]
      field_simp [htau_ne]
      ring_nf
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg A])]
      ring
    have hfac_pos : 0 < A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam) := by
      have h1 : A ≤ |A| := le_abs_self A
      nlinarith [sq_nonneg A, abs_nonneg A]
    refine ⟨hres, hfac_pos, ?_, ?_, ?_⟩
    · rw [hres]
      constructor
      · intro h
        have hnum : A * (A - 1) * (A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam)) = 0 := by
          have h0 : A * (A - 1) * (A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam)) / (4 * tau) = 0 := by
            linarith
          exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
        have hprod := (mul_eq_zero.mp hnum).resolve_right (ne_of_gt hfac_pos)
        rcases mul_eq_zero.mp hprod with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      · rintro (rfl | rfl) <;> norm_num
    · unfold sigmaPub
      have h1 : (-A) ^ 2 = A ^ 2 := by ring
      rw [h1]
    · unfold sigmaPub
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · constructor
    · unfold percRHS sigmaPub
      have h1 : ((-1 : ℝ) ^ 2 + 4 * 1 * 1) = 5 := by norm_num
      rw [h1]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [h5]
      ring
    · unfold sigmaPub
      have hlt : Real.sqrt (0 ^ 2 + 4 * 1 * 1) < Real.sqrt ((-1) ^ 2 + 4 * 1 * 1) := by
        apply Real.sqrt_lt_sqrt (by norm_num)
        norm_num
      norm_num at hlt ⊢
      linarith

/-! ### Solution 2: Exact Analysis of All Three Benchmark Target Bifurcation ODEs -/

theorem solution_canonical_bifurcation_systems :
    TargetCanonicalBifurcationSystems := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a1 a2 a3 ha3
    have ha3_ne : a3 ≠ 0 := ne_of_gt ha3
    have hderiv : ∀ x : ℝ, HasDerivAt (transcriticalRHS a1 a2 a3) ((a2 - a1) - 2 * a3 * x) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => (a2 - a1) * u) ((a2 - a1) * 1) x :=
        (hasDerivAt_id x).const_mul (a2 - a1)
      have h2 : HasDerivAt (fun u : ℝ => a3 * u ^ 2) (a3 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul a3
      refine ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by
          simp only [Pi.sub_apply]; unfold transcriticalRHS; ring)).congr_deriv ?_
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro x
      unfold transcriticalRHS
      have hfac : (a2 - a1) * x - a3 * x ^ 2 = x * ((a2 - a1) - a3 * x) := by ring
      rw [hfac, mul_eq_zero]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · right; field_simp [ha3_ne]; linarith
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right; field_simp [ha3_ne]; ring
    · simpa using hderiv 0
    · convert hderiv ((a2 - a1) / a3) using 1
      field_simp [ha3_ne]; ring
  · intro lam x1 x2
    unfold hopfF1 hopfF2; ring
  · intro lam x1 x2 hlam hne
    have hr2_pos : 0 < (x1 - 5) ^ 2 + (x2 - 5) ^ 2 := by
      rcases hne with h1 | h2
      · have : 0 < (x1 - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        nlinarith [sq_nonneg (x2 - 5)]
      · have : 0 < (x2 - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
        nlinarith [sq_nonneg (x1 - 5)]
    have hid : 2 * (x1 - 5) * hopfF1 lam x1 x2 + 2 * (x2 - 5) * hopfF2 lam x1 x2 =
        2 * ((x1 - 5) ^ 2 + (x2 - 5) ^ 2) * (lam - 2 - ((x1 - 5) ^ 2 + (x2 - 5) ^ 2)) := by
      unfold hopfF1 hopfF2; ring
    rw [hid]
    nlinarith
  · intro lam hlam
    refine ⟨?_, ?_⟩
    · intro x1 x2 hcirc
      unfold hopfF1 hopfF2
      have : lam - 2 - (x1 - 5) ^ 2 - (x2 - 5) ^ 2 = 0 := by linarith
      nlinarith
    · constructor
      · intro hpos
        have hpt := hpos (5 - Real.sqrt (lam - 2)) 5 (by
          rw [show (5 - Real.sqrt (lam - 2) - 5) ^ 2 + (5 - 5) ^ 2 = Real.sqrt (lam - 2) ^ 2 by ring,
              Real.sq_sqrt (by linarith)])
        have hlt : Real.sqrt (lam - 2) < 5 := by linarith [hpt.1]
        have hsq : lam - 2 < 25 := by
          have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)).mp hlt
          linarith
        linarith
      · intro hlt27 x1 x2 hcirc
        have h1 : (x1 - 5) ^ 2 < 25 := by nlinarith [sq_nonneg (x2 - 5)]
        have h2 : (x2 - 5) ^ 2 < 25 := by nlinarith [sq_nonneg (x1 - 5)]
        constructor <;> nlinarith
  · intro lam
    have htr : Matrix.trace (homJac lam 5 5) = lam - 18 / 5 := by
      unfold homJac
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have hdet : Matrix.det (homJac lam 5 5) = 31 / 25 - (4 / 5) * lam := by
      unfold homJac
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨by unfold homF1; ring, by unfold homF2; ring, htr, hdet, ?_⟩
    rintro ⟨h1, h2⟩
    rw [hdet, htr]
    constructor <;> linarith
  · have htr2 : Matrix.trace (homJac 2 (217 / 45) (13 / 3)) = 4 / 15 := by
      unfold homJac; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    have hdet2 : Matrix.det (homJac 2 (217 / 45) (13 / 3)) = 59 / 75 := by
      unfold homJac; rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have htr3 : Matrix.trace (homJac 2 (365 / 64) (89 / 16)) = -(127 / 40) := by
      unfold homJac; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    have hdet3 : Matrix.det (homJac 2 (365 / 64) (89 / 16)) = 531 / 800 := by
      unfold homJac; rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    refine ⟨by unfold homF1; norm_num, by unfold homF2; norm_num, htr2, hdet2,
            by rw [htr2, hdet2]; norm_num,
            by unfold homF1; norm_num, by unfold homF2; norm_num, htr3, hdet3,
            by rw [htr3, hdet3]; norm_num⟩

/-! ### Helper lemmas for Solution 3: Trained Toggle RNCRN & Chemical XOR Classifier -/

private lemma toggleRNCRN_hasDerivAt (x lam : ℝ) :
    HasDerivAt (fun u => toggleRNCRN u lam) (toggleRNCRNDeriv x lam) x := by
  have hterm : ∀ (alpha w psi th gam tau : ℝ), 0 < gam → 0 < tau →
      HasDerivAt (fun u : ℝ => alpha * u * sigmaTrue gam tau (w * u + psi * lam + th))
        (alpha * (sigmaTrue gam tau (w * x + psi * lam + th) +
          x * w * sigmaTrueDeriv gam tau (w * x + psi * lam + th))) x := by
    intro alpha w psi th gam tau hgam htau
    have hlin : HasDerivAt (fun u : ℝ => w * u + psi * lam + th) (w * 1) x := by
      have h0 := (((hasDerivAt_id x).const_mul w).add_const (psi * lam)).add_const th
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp)
    have hcomp : HasDerivAt (fun u : ℝ => sigmaTrue gam tau (w * u + psi * lam + th))
        (sigmaTrueDeriv gam tau (w * x + psi * lam + th) * (w * 1)) x := by
      simpa [Function.comp_def] using
        (sigmaTrue_hasDerivAt gam tau (w * x + psi * lam + th) hgam htau).comp x hlin
    have hmul := ((hasDerivAt_id x).const_mul alpha).mul hcomp
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      simp only [Pi.mul_apply, id_eq])).congr_deriv ?_
    simp only [id_eq]; ring
  have ht1 := hterm (54403 / 1000) (137501 / 1000) (-(477661 / 1000)) (-(1513810 / 1000))
    (52618 / 1000) (90515 / 1000) (by norm_num) (by norm_num)
  have ht2 := hterm (188696 / 1000) (-(249394 / 1000)) (-(21494744 / 1000)) (-(220319 / 1000))
    (179420 / 1000) (12931 / 1000) (by norm_num) (by norm_num)
  have ht3 := hterm (112261 / 1000) (-(225249 / 1000)) (-(1876261 / 1000)) (854494 / 1000)
    (130184 / 1000) (1122973 / 1000) (by norm_num) (by norm_num)
  have hfull := (((hasDerivAt_const x (357 / 10 : ℝ)).sub ht1).add ht2).sub ht3
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by
      simp only [Pi.sub_apply, Pi.add_apply]
      unfold toggleRNCRN toggleA1 toggleA2 toggleA3
      ring_nf)).congr_deriv ?_
  unfold toggleRNCRNDeriv toggleA1 toggleA2 toggleA3
  ring_nf

private lemma toggle_lam0_signs :
    0 < toggleRNCRN 1 0 ∧ toggleRNCRN 3 0 < 0 ∧ 0 < toggleRNCRN 6 0 ∧ toggleRNCRN 8 0 < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 1 - 477661 / 1000 * 0 - 1513810 / 1000)
      (lo := 6916 / 5) (hi := 13833 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 1 - 21494744 / 1000 * 0 - 220319 / 1000)
      (lo := 2397 / 5) (hi := 959 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 1 - 1876261 / 1000 * 0 + 854494 / 1000)
      (lo := 9903 / 10) (hi := 4952 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    linarith
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 3 - 477661 / 1000 * 0 - 1513810 / 1000)
      (lo := 11099 / 10) (hi := 1110) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 3 - 21494744 / 1000 * 0 - 220319 / 1000)
      (lo := 4866 / 5) (hi := 9733 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 3 - 1876261 / 1000 * 0 + 854494 / 1000)
      (lo := 7853 / 10) (hi := 3927 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    linarith
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 6 - 477661 / 1000 * 0 - 1513810 / 1000)
      (lo := 3512 / 5) (hi := 1405 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 6 - 21494744 / 1000 * 0 - 220319 / 1000)
      (lo := 17193 / 10) (hi := 8597 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 6 - 1876261 / 1000 * 0 + 854494 / 1000)
      (lo := 912) (hi := 9121 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    linarith
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 8 - 477661 / 1000 * 0 - 1513810 / 1000)
      (lo := 2181 / 5) (hi := 4363 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 8 - 21494744 / 1000 * 0 - 220319 / 1000)
      (lo := 4435 / 2) (hi := 11088 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 8 - 1876261 / 1000 * 0 + 854494 / 1000)
      (lo := 2435 / 2) (hi := 6088 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    linarith

private lemma toggle_lam1_signs : 0 < toggleRNCRN 4 1 ∧ toggleRNCRN 5 1 < 0 := by
  constructor
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 4 - 477661 / 1000 * 1 - 1513810 / 1000)
      (lo := 1448) (hi := 14481 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 4 - 21494744 / 1000 * 1 - 220319 / 1000)
      (lo := 113564 / 5) (hi := 227129 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 4 - 1876261 / 1000 * 1 + 854494 / 1000)
      (lo := 10346 / 5) (hi := 20693 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    linarith
  · unfold toggleRNCRN toggleA1 toggleA2 toggleA3
    have h1 := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
      (A := 137501 / 1000 * 5 - 477661 / 1000 * 1 - 1513810 / 1000)
      (lo := 5245 / 4) (hi := 65563 / 50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    have h2 := (sigmaTrue_bounds (gam := 179420 / 1000) (tau := 12931 / 1000)
      (A := -(249394 / 1000) * 5 - 21494744 / 1000 * 1 - 220319 / 1000)
      (lo := 2296223 / 100) (hi := 574056 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h3 := (sigmaTrue_bounds (gam := 130184 / 1000) (tau := 1122973 / 1000)
      (A := -(225249 / 1000) * 5 - 1876261 / 1000 * 1 + 854494 / 1000)
      (lo := 228007 / 100) (hi := 57002 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    linarith

private lemma neg_input_xsig_deriv_pos {gam tau w B x : ℝ}
    (hgam : 0 < gam) (htau : 0 < tau) (hw : 0 < w) (hB : 0 < B) (hx : 0 ≤ x) :
    let A := -(w * x + B)
    let R := Real.sqrt (A ^ 2 + 4 * tau * gam)
    sigmaTrue gam tau A + x * (-w) * sigmaTrueDeriv gam tau A =
      (R + A) * (R - w * x) / (2 * tau * R) ∧
    0 < sigmaTrue gam tau A + x * (-w) * sigmaTrueDeriv gam tau A := by
  dsimp only
  set A := -(w * x + B)
  set R := Real.sqrt (A ^ 2 + 4 * tau * gam)
  have hRpos : 0 < R := sqrt_rad_pos gam tau A hgam htau
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have htau_ne : tau ≠ 0 := ne_of_gt htau
  have hident : sigmaTrue gam tau A + x * (-w) * sigmaTrueDeriv gam tau A =
      (R + A) * (R - w * x) / (2 * tau * R) := by
    unfold sigmaTrue sigmaTrueDeriv
    field_simp [hRne, htau_ne]
    ring
  have hR_gt_abs : w * x + B < R := by
    have h := abs_lt_sqrt_rad gam tau A hgam htau
    have hAneg : A < 0 := by nlinarith
    rw [abs_of_neg hAneg] at h
    have hnegA : -A = w * x + B := by simp [A]
    linarith
  refine ⟨hident, ?_⟩
  rw [hident]
  have h1 : 0 < R + A := by linarith
  have h2 : 0 < R - w * x := by linarith
  exact div_pos (mul_pos h1 h2) (by positivity)

private lemma toggle_lam1_deriv_neg (x : ℝ) (hx : 0 ≤ x) :
    toggleRNCRNDeriv x 1 < 0 := by
  unfold toggleRNCRNDeriv
  -- Term 2 upper bound: for ALL x ≥ 0, Term 2 < 16/10
  have hA2_neg : toggleA2 x 1 ≤ -(21715063 / 1000) := by
    unfold toggleA2; linarith
  have hs2_deriv_pos : 0 < sigmaTrueDeriv (179420 / 1000) (12931 / 1000) (toggleA2 x 1) := by
    unfold sigmaTrueDeriv
    have hsr := sqrt_rad_pos (179420 / 1000) (12931 / 1000) (toggleA2 x 1) (by norm_num) (by norm_num)
    have hlt := abs_lt_sqrt_rad (179420 / 1000) (12931 / 1000) (toggleA2 x 1) (by norm_num) (by norm_num)
    have h1 : -1 < toggleA2 x 1 / Real.sqrt (toggleA2 x 1 ^ 2 + 4 * (12931 / 1000) * (179420 / 1000)) := by
      rw [lt_div_iff₀ hsr]; linarith [neg_le_abs (toggleA2 x 1)]
    exact div_pos (by linarith) (by norm_num)
  have hs2_ub : sigmaTrue (179420 / 1000) (12931 / 1000) (toggleA2 x 1) < 179420 / 21715063 := by
    have hA2_pos : (0 : ℝ) < -(toggleA2 x 1) := by linarith
    have hR := abs_lt_sqrt_rad (179420 / 1000) (12931 / 1000) (toggleA2 x 1) (by norm_num) (by norm_num)
    have hRgt : -(toggleA2 x 1) <
        Real.sqrt (toggleA2 x 1 ^ 2 + 4 * (12931 / 1000) * (179420 / 1000)) := by
      rw [abs_of_neg (by linarith)] at hR; exact hR
    have hsq := sqrt_rad_sq (179420 / 1000) (12931 / 1000) (toggleA2 x 1) (by norm_num) (by norm_num)
    have hrecip : sigmaTrue (179420 / 1000) (12931 / 1000) (toggleA2 x 1) =
        2 * (179420 / 1000) /
          (-(toggleA2 x 1) + Real.sqrt (toggleA2 x 1 ^ 2 + 4 * (12931 / 1000) * (179420 / 1000))) := by
      unfold sigmaTrue
      have hden_ne : -(toggleA2 x 1) +
          Real.sqrt (toggleA2 x 1 ^ 2 + 4 * (12931 / 1000) * (179420 / 1000)) ≠ 0 := by linarith
      field_simp [hden_ne]
      ring_nf
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg (toggleA2 x 1)])]
      ring
    rw [hrecip]
    have hden_gt : 2 * (21715063 / 1000 : ℝ) <
        -(toggleA2 x 1) + Real.sqrt (toggleA2 x 1 ^ 2 + 4 * (12931 / 1000) * (179420 / 1000)) := by
      linarith
    have hstep := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * (179420 / 1000))
      (by norm_num : (0 : ℝ) < 2 * (21715063 / 1000)) hden_gt
    have hsimp : (2 * (179420 / 1000 : ℝ)) / (2 * (21715063 / 1000)) = 179420 / 21715063 := by
      norm_num
    linarith
  have hterm2_ub :
      (188696 / 1000 : ℝ) *
        (sigmaTrue (179420 / 1000) (12931 / 1000) (toggleA2 x 1) +
          x * (-(249394 / 1000)) * sigmaTrueDeriv (179420 / 1000) (12931 / 1000) (toggleA2 x 1)) <
      16 / 10 := by
    have hneg_prod : x * (-(249394 / 1000)) *
        sigmaTrueDeriv (179420 / 1000) (12931 / 1000) (toggleA2 x 1) ≤ 0 := by nlinarith
    have : (188696 / 1000 : ℝ) * (179420 / 21715063) < 16 / 10 := by norm_num
    nlinarith
  -- Term 3 is always strictly negative (because y3 + x*w3*y3' > 0)
  have hA3_eq : toggleA3 x 1 = -((225249 / 1000) * x + 1021767 / 1000) := by
    unfold toggleA3; ring
  have h3_info := neg_input_xsig_deriv_pos (gam := 130184 / 1000) (tau := 1122973 / 1000)
    (w := 225249 / 1000) (B := 1021767 / 1000) (x := x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  rw [← hA3_eq] at h3_info
  have hterm3_neg : 0 < sigmaTrue (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) +
      x * (-(225249 / 1000)) * sigmaTrueDeriv (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) :=
    h3_info.2
  -- Term 1 is always strictly negative (y1 > 0, y1' > 0, w1 > 0)
  have hs1_pos := sigmaTrue_pos (52618 / 1000) (90515 / 1000) (toggleA1 x 1) (by norm_num) (by norm_num)
  have hs1_deriv_pos : 0 < sigmaTrueDeriv (52618 / 1000) (90515 / 1000) (toggleA1 x 1) := by
    unfold sigmaTrueDeriv
    have hsr := sqrt_rad_pos (52618 / 1000) (90515 / 1000) (toggleA1 x 1) (by norm_num) (by norm_num)
    have hlt := abs_lt_sqrt_rad (52618 / 1000) (90515 / 1000) (toggleA1 x 1) (by norm_num) (by norm_num)
    have h1 : -1 < toggleA1 x 1 / Real.sqrt (toggleA1 x 1 ^ 2 + 4 * (90515 / 1000) * (52618 / 1000)) := by
      rw [lt_div_iff₀ hsr]; linarith [neg_le_abs (toggleA1 x 1)]
    exact div_pos (by linarith) (by norm_num)
  by_cases hx2 : 2 ≤ x
  · -- Case x ≥ 2: Term 1 alone beats Term 2 (< 16/10)
    have hA1_ge : toggleA1 2 1 ≤ toggleA1 x 1 := by unfold toggleA1; linarith
    have hs1_ge : sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 2 1) ≤
        sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 x 1) :=
      (sigmaTrue_strictMono (52618 / 1000) (90515 / 1000) (by norm_num) (by norm_num)).monotone hA1_ge
    have hs1_2_lb : 305 / 10000 ≤ sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 2 1) := by
      unfold toggleA1
      have h := (sigmaTrue_bounds (gam := 52618 / 1000) (tau := 90515 / 1000)
        (A := 137501 / 1000 * 2 - 477661 / 1000 * 1 - 1513810 / 1000)
        (lo := 1722) (hi := 1723) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      linarith
    have hterm1_ub : -(54403 / 1000 : ℝ) *
        (sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 x 1) +
          x * (137501 / 1000) * sigmaTrueDeriv (52618 / 1000) (90515 / 1000) (toggleA1 x 1)) ≤
        -(165 / 100) := by
      nlinarith
    linarith
  · -- Case 0 ≤ x < 2: Term 3 alone beats Term 2 (< 16/10)
    push Not at hx2
    set R3 := Real.sqrt (toggleA3 x 1 ^ 2 + 4 * (1122973 / 1000) * (130184 / 1000))
    have hR3_pos : 0 < R3 :=
      sqrt_rad_pos (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) (by norm_num) (by norm_num)
    have hR3_sq : R3 ^ 2 = toggleA3 x 1 ^ 2 + 4 * (1122973 / 1000) * (130184 / 1000) :=
      sqrt_rad_sq (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) (by norm_num) (by norm_num)
    have hR3_le : R3 ≤ 1700 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hA3_lo : -(1500 : ℝ) ≤ toggleA3 x 1 := by unfold toggleA3; linarith
      have hA3_hi : toggleA3 x 1 ≤ 0 := by unfold toggleA3; linarith
      nlinarith
    have hA3_lt_R : -(toggleA3 x 1) < R3 := by
      have h := abs_lt_sqrt_rad (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) (by norm_num) (by norm_num)
      rw [abs_of_neg (by unfold toggleA3; linarith)] at h
      exact h
    have hsum_lb : (130184 / 1000 : ℝ) * (1021767 / 1000) / 1700 ^ 2 ≤
        sigmaTrue (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) +
          x * (-(225249 / 1000)) * sigmaTrueDeriv (130184 / 1000) (1122973 / 1000) (toggleA3 x 1) := by
      rw [h3_info.1]
      have hprod_eq : (R3 + toggleA3 x 1) * (R3 - toggleA3 x 1) =
          4 * (1122973 / 1000) * (130184 / 1000) := by linarith [hR3_sq]
      have hRpA : 2 * (1122973 / 1000) * (130184 / 1000) / R3 ≤ R3 + toggleA3 x 1 := by
        rw [div_le_iff₀ hR3_pos]
        have h1 : R3 - toggleA3 x 1 ≤ 2 * R3 := by linarith
        have h2 : 0 ≤ R3 + toggleA3 x 1 := by linarith
        nlinarith
      have hRw : (1021767 / 1000 : ℝ) ≤ R3 - (225249 / 1000) * x := by
        unfold toggleA3 at hA3_lt_R; linarith
      have hstep1 :
          (2 * (1122973 / 1000) * (130184 / 1000) / R3) * (1021767 / 1000) /
            (2 * (1122973 / 1000) * R3) ≤
          (R3 + toggleA3 x 1) * (R3 - (225249 / 1000) * x) / (2 * (1122973 / 1000) * R3) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul hRpA hRw (by norm_num) (by linarith)
      have hsimp :
          (2 * (1122973 / 1000) * (130184 / 1000) / R3) * (1021767 / 1000) /
            (2 * (1122973 / 1000) * R3) =
          (130184 / 1000) * (1021767 / 1000) / R3 ^ 2 := by
        have hR3_ne : R3 ≠ 0 := ne_of_gt hR3_pos
        field_simp [hR3_ne]
      have hstep2 : (130184 / 1000 : ℝ) * (1021767 / 1000) / 1700 ^ 2 ≤
          (130184 / 1000) * (1021767 / 1000) / R3 ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR3_pos)
        nlinarith
      dsimp only [R3] at hstep1 hsimp hstep2
      linarith
    have hterm1_neg : -(54403 / 1000 : ℝ) *
        (sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 x 1) +
          x * (137501 / 1000) * sigmaTrueDeriv (52618 / 1000) (90515 / 1000) (toggleA1 x 1)) < 0 := by
      nlinarith
    have h3big : (16 / 10 : ℝ) <
        (112261 / 1000) * ((130184 / 1000) * (1021767 / 1000) / 1700 ^ 2) := by norm_num
    nlinarith

/-! ### Solution 3: Trained Toggle RNCRN & Chemical XOR Separation -/

theorem solution_trained_toggle_and_xor_classification :
    TargetTrainedToggleAndXORClassification := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Piecewise target Eq. (10)
    have hdu : HasDerivAt targetUni (-6) 5 := by
      have h := ((hasDerivAt_const (5 : ℝ) (30 : ℝ)).sub ((hasDerivAt_id (5 : ℝ)).const_mul 6))
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        simp only [Pi.sub_apply, id_eq]; unfold targetUni; ring)).congr_deriv (by ring)
    have hdb : ∀ x : ℝ, HasDerivAt targetBi (-3 * x ^ 2 + 30 * x - 66) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => (-1 : ℝ) * u ^ 3) ((-1 : ℝ) * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (-1 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => (15 : ℝ) * u ^ 2) (15 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (15 : ℝ)
      have h3 : HasDerivAt (fun u : ℝ => (66 : ℝ) * u) (66 * 1) x :=
        (hasDerivAt_id x).const_mul (66 : ℝ)
      have h4 := ((h1.add h2).sub h3).add_const (80 : ℝ)
      refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        simp only [Pi.sub_apply, Pi.add_apply]; unfold targetBi; ring)).congr_deriv (by ring)
    refine ⟨?_, ?_, hdu, ?_, ?_, ?_⟩
    · intro x; unfold targetUni; constructor <;> intro h <;> linarith
    · intro x; unfold targetBi
      constructor
      · intro h
        have h0 : (x - 2) * (x - 5) * (x - 8) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      · rintro (rfl | rfl | rfl) <;> norm_num
    · convert hdb 2 using 1; norm_num
    · convert hdb 5 using 1; norm_num
    · convert hdb 8 using 1; norm_num
  · -- Bistability of trained toggle RNCRN at λ₁ = 0
    have ⟨h1, h3, h6, h8⟩ := toggle_lam0_signs
    have hcont : Continuous (fun u => toggleRNCRN u 0) :=
      continuous_iff_continuousAt.mpr fun u => (toggleRNCRN_hasDerivAt u 0).continuousAt
    have hroot1 : ∃ x1 ∈ Set.Icc (1 : ℝ) 3, toggleRNCRN x1 0 = 0 :=
      intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨le_of_lt h3, le_of_lt h1⟩
    have hroot2 : ∃ x2 ∈ Set.Icc (3 : ℝ) 6, toggleRNCRN x2 0 = 0 :=
      intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨le_of_lt h3, le_of_lt h6⟩
    have hroot3 : ∃ x3 ∈ Set.Icc (6 : ℝ) 8, toggleRNCRN x3 0 = 0 :=
      intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨le_of_lt h8, le_of_lt h6⟩
    rcases hroot1 with ⟨x1, hx1, hz1⟩
    rcases hroot2 with ⟨x2, hx2, hz2⟩
    rcases hroot3 with ⟨x3, hx3, hz3⟩
    have hx1_gt : 1 < x1 := lt_of_le_of_ne hx1.1 (by rintro rfl; linarith)
    have hx1_lt : x1 < 3 := lt_of_le_of_ne hx1.2 (by rintro rfl; linarith)
    have hx2_gt : 3 < x2 := lt_of_le_of_ne hx2.1 (by rintro rfl; linarith)
    have hx2_lt : x2 < 6 := lt_of_le_of_ne hx2.2 (by rintro rfl; linarith)
    have hx3_gt : 6 < x3 := lt_of_le_of_ne hx3.1 (by rintro rfl; linarith)
    have hx3_lt : x3 < 8 := lt_of_le_of_ne hx3.2 (by rintro rfl; linarith)
    exact ⟨h1, h3, h6, h8, ⟨x1, x2, x3, hx1_gt, hx1_lt, hx2_gt, hx2_lt, hx3_gt, hx3_lt, hz1, hz2, hz3⟩⟩
  · -- Global unistability of trained toggle RNCRN on [0, ∞) at λ₁ = 1
    have ⟨h4, h5⟩ := toggle_lam1_signs
    have hcont : Continuous (fun u => toggleRNCRN u 1) :=
      continuous_iff_continuousAt.mpr fun u => (toggleRNCRN_hasDerivAt u 1).continuousAt
    have hanti : StrictAntiOn (fun u => toggleRNCRN u 1) (Set.Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn
      intro x hx
      rw [(toggleRNCRN_hasDerivAt x 1).deriv]
      exact toggle_lam1_deriv_neg x (le_of_lt (by simpa [interior_Ici] using hx))
    have ⟨xstar, hxstar, hzstar⟩ :=
      intermediate_value_Icc' (by norm_num : (4 : ℝ) ≤ 5) hcont.continuousOn
        ⟨le_of_lt h5, le_of_lt h4⟩
    have hxstar_nn : 0 ≤ xstar := by linarith [hxstar.1]
    refine ⟨fun x => toggleRNCRN_hasDerivAt x 1, toggle_lam1_deriv_neg, h4, h5, ?_, ?_⟩
    · refine ⟨xstar, ⟨hxstar_nn, hzstar⟩, ?_⟩
      intro y ⟨hy_nn, hzy⟩
      exact hanti.injOn hy_nn hxstar_nn (hzy.trans hzstar.symm)
    · intro x hx_nn hzx
      have heq : x = xstar := hanti.injOn hx_nn hxstar_nn (hzx.trans hzstar.symm)
      rw [heq]
      exact ⟨lt_of_le_of_ne hxstar.1 (by rintro rfl; linarith),
             lt_of_le_of_ne hxstar.2 (by rintro rfl; linarith)⟩
  · -- Trained 4-perceptron XOR classifier at the 4 quadrant centers
    have hmono := (sigmaTrue_strictMono (1 / 100) 1 (by norm_num) (by norm_num)).monotone
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- rXOR (1/2) (1/2) < 1/100
      unfold rXOR xorZ1 xorZ2 xorZ3 xorZ4
      have hz1 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2726 / 1000 * (1 / 2) - 3025 / 1000 * (1 / 2) + 296 / 1000)
        (lo := 6 / 25) (hi := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz2 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2259 / 1000 * (1 / 2) + 57 / 1000 * (1 / 2) - 2328 / 1000)
        (lo := 59 / 50) (hi := 119 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz3 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := -(51 / 1000) * (1 / 2) - 2511 / 1000 * (1 / 2) + 2582 / 1000)
        (lo := 131 / 100) (hi := 33 / 25) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz4 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 158 / 1000 * (1 / 2) - 156 / 1000 * (1 / 2) + 666 / 1000)
        (lo := 69 / 100) (hi := 7 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have harg : (4528 / 1000) * sigmaTrue (1 / 100) 1 (2726 / 1000 * (1 / 2) - 3025 / 1000 * (1 / 2) + 296 / 1000) -
          (5719 / 1000) * sigmaTrue (1 / 100) 1 (2259 / 1000 * (1 / 2) + 57 / 1000 * (1 / 2) - 2328 / 1000) -
          (5648 / 1000) * sigmaTrue (1 / 100) 1 (-(51 / 1000) * (1 / 2) - 2511 / 1000 * (1 / 2) + 2582 / 1000) +
          (777 / 1000) * sigmaTrue (1 / 100) 1 (158 / 1000 * (1 / 2) - 156 / 1000 * (1 / 2) + 666 / 1000) +
          682 / 1000 ≤ -5 := by linarith
      have hstep := hmono harg
      have h5 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1) (A := -5)
        (lo := 5) (hi := 501 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      linarith
    · -- rXOR (3/2) (3/2) < 1/100
      unfold rXOR xorZ1 xorZ2 xorZ3 xorZ4
      have hz1 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2726 / 1000 * (3 / 2) - 3025 / 1000 * (3 / 2) + 296 / 1000)
        (lo := 1 / 4) (hi := 13 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz2 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2259 / 1000 * (3 / 2) + 57 / 1000 * (3 / 2) - 2328 / 1000)
        (lo := 29 / 25) (hi := 117 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz3 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := -(51 / 1000) * (3 / 2) - 2511 / 1000 * (3 / 2) + 2582 / 1000)
        (lo := 127 / 100) (hi := 32 / 25) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz4 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 158 / 1000 * (3 / 2) - 156 / 1000 * (3 / 2) + 666 / 1000)
        (lo := 69 / 100) (hi := 7 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have harg : (4528 / 1000) * sigmaTrue (1 / 100) 1 (2726 / 1000 * (3 / 2) - 3025 / 1000 * (3 / 2) + 296 / 1000) -
          (5719 / 1000) * sigmaTrue (1 / 100) 1 (2259 / 1000 * (3 / 2) + 57 / 1000 * (3 / 2) - 2328 / 1000) -
          (5648 / 1000) * sigmaTrue (1 / 100) 1 (-(51 / 1000) * (3 / 2) - 2511 / 1000 * (3 / 2) + 2582 / 1000) +
          (777 / 1000) * sigmaTrue (1 / 100) 1 (158 / 1000 * (3 / 2) - 156 / 1000 * (3 / 2) + 666 / 1000) +
          682 / 1000 ≤ -5 := by linarith
      have hstep := hmono harg
      have h5 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1) (A := -5)
        (lo := 5) (hi := 501 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      linarith
    · -- 9/10 < rXOR (1/2) (3/2)
      unfold rXOR xorZ1 xorZ2 xorZ3 xorZ4
      have hz1 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2726 / 1000 * (1 / 2) - 3025 / 1000 * (3 / 2) + 296 / 1000)
        (lo := 72 / 25) (hi := 289 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz2 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2259 / 1000 * (1 / 2) + 57 / 1000 * (3 / 2) - 2328 / 1000)
        (lo := 113 / 100) (hi := 57 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz3 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := -(51 / 1000) * (1 / 2) - 2511 / 1000 * (3 / 2) + 2582 / 1000)
        (lo := 61 / 50) (hi := 123 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz4 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 158 / 1000 * (1 / 2) - 156 / 1000 * (3 / 2) + 666 / 1000)
        (lo := 27 / 50) (hi := 11 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have harg : (9 / 10 : ℝ) ≤
          (4528 / 1000) * sigmaTrue (1 / 100) 1 (2726 / 1000 * (1 / 2) - 3025 / 1000 * (3 / 2) + 296 / 1000) -
          (5719 / 1000) * sigmaTrue (1 / 100) 1 (2259 / 1000 * (1 / 2) + 57 / 1000 * (3 / 2) - 2328 / 1000) -
          (5648 / 1000) * sigmaTrue (1 / 100) 1 (-(51 / 1000) * (1 / 2) - 2511 / 1000 * (3 / 2) + 2582 / 1000) +
          (777 / 1000) * sigmaTrue (1 / 100) 1 (158 / 1000 * (1 / 2) - 156 / 1000 * (3 / 2) + 666 / 1000) +
          682 / 1000 := by linarith
      have hstep := hmono harg
      have h9 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1) (A := 9 / 10)
        (lo := 91 / 100) (hi := 1) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      linarith
    · -- 9/10 < rXOR (3/2) (1/2)
      unfold rXOR xorZ1 xorZ2 xorZ3 xorZ4
      have hz1 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2726 / 1000 * (3 / 2) - 3025 / 1000 * (1 / 2) + 296 / 1000)
        (lo := 287 / 100) (hi := 72 / 25) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz2 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 2259 / 1000 * (3 / 2) + 57 / 1000 * (1 / 2) - 2328 / 1000)
        (lo := 11 / 10) (hi := 111 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz3 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := -(51 / 1000) * (3 / 2) - 2511 / 1000 * (1 / 2) + 2582 / 1000)
        (lo := 63 / 50) (hi := 127 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz4 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1)
        (A := 158 / 1000 * (3 / 2) - 156 / 1000 * (1 / 2) + 666 / 1000)
        (lo := 21 / 25) (hi := 17 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have harg : (9 / 10 : ℝ) ≤
          (4528 / 1000) * sigmaTrue (1 / 100) 1 (2726 / 1000 * (3 / 2) - 3025 / 1000 * (1 / 2) + 296 / 1000) -
          (5719 / 1000) * sigmaTrue (1 / 100) 1 (2259 / 1000 * (3 / 2) + 57 / 1000 * (1 / 2) - 2328 / 1000) -
          (5648 / 1000) * sigmaTrue (1 / 100) 1 (-(51 / 1000) * (3 / 2) - 2511 / 1000 * (1 / 2) + 2582 / 1000) +
          (777 / 1000) * sigmaTrue (1 / 100) 1 (158 / 1000 * (3 / 2) - 156 / 1000 * (1 / 2) + 666 / 1000) +
          682 / 1000 := by linarith
      have hstep := hmono harg
      have h9 := (sigmaTrue_bounds (gam := 1 / 100) (tau := 1) (A := 9 / 10)
        (lo := 91 / 100) (hi := 1) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      linarith

/-! ### Solution 4: Algorithm 1 Padding Geometry & Pulse-Drug Classifier Erratum Audit -/

theorem solution_data_defined_padding_and_pulse_classifier_audit :
    TargetDataDefinedPaddingAndPulseClassifierAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro v1 v2 n1 n2 eta delta kappa k hv hn horth heta hdelta hkappa hk
    have hexp : Real.exp (kappa * delta * k) ^ 2 = Real.exp (2 * kappa * delta * k) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (kappa * delta * k) := Real.exp_pos _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (k * delta * eta) * horth -
        (k * delta * eta * Real.exp (kappa * delta * k)) * hn
    · linear_combination -(k * delta * eta) * horth -
        (k * delta * eta * Real.exp (kappa * delta * k)) * hn
    · nlinarith [mul_pos (mul_pos hk hdelta) (mul_pos heta hexp_pos)]
    · linear_combination eta ^ 2 * hv +
        (eta ^ 2 * Real.exp (kappa * delta * k) ^ 2) * hn -
        (2 * eta ^ 2 * Real.exp (kappa * delta * k)) * horth + eta ^ 2 * hexp
    · linear_combination eta ^ 2 * hv +
        (eta ^ 2 * Real.exp (kappa * delta * k) ^ 2) * hn +
        (2 * eta ^ 2 * Real.exp (kappa * delta * k)) * horth + eta ^ 2 * hexp
  · intro s n1 n2 k hn hk
    have hn1 : -1 ≤ n1 ∧ n1 ≤ 1 := by
      have : n1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg n2]
      exact ⟨by nlinarith, by nlinarith⟩
    have hn2 : -1 ≤ n2 ∧ n2 ≤ 1 := by
      have : n2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg n1]
      exact ⟨by nlinarith, by nlinarith⟩
    have hk_b : -20 ≤ k ∧ k ≤ 20 := abs_le.mp hk
    have hc : -1 ≤ Real.cos s := Real.neg_one_le_cos s
    have hs : -1 ≤ Real.sin s := Real.neg_one_le_sin s
    constructor
    · have : -(1 / 5 : ℝ) ≤ k * (1 / 100) * n1 := by nlinarith
      linarith
    · have : -(1 / 5 : ℝ) ≤ k * (1 / 100) * n2 := by nlinarith
      linarith
  · -- App. C.5 pulse-drug classifier audit: rPulse(0) < 1/50, rPulse(1/4) < 1/50, rPulse(3) > 1
    have hmono := (sigmaTrue_strictMono 1 1 (by norm_num) (by norm_num)).monotone
    refine ⟨?_, ?_, ?_⟩
    · unfold rPulse pulseZ1 pulseZ2 pulseZ3
      have hz1 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(3899 / 1000) * 0 + 10786 / 1000)
        (lo := 219 / 20) (hi := 11) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz2 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(4832 / 1000) * 0 + 11864 / 1000)
        (lo := 12) (hi := 241 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz3 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(5089 / 1000) * 0 + 12527 / 1000)
        (lo := 253 / 20) (hi := 127 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have harg : (5960 / 1000) * sigmaTrue 1 1 (-(3899 / 1000) * 0 + 10786 / 1000) -
          (5255 / 1000) * sigmaTrue 1 1 (-(4832 / 1000) * 0 + 11864 / 1000) -
          (7505 / 1000) * sigmaTrue 1 1 (-(5089 / 1000) * 0 + 12527 / 1000) +
          436 / 1000 ≤ -60 := by linarith
      have hstep := hmono harg
      have h60 := (sigmaTrue_bounds (gam := 1) (tau := 1) (A := -60)
        (lo := 60) (hi := 60035 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      linarith
    · unfold rPulse pulseZ1 pulseZ2 pulseZ3
      have hz1 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(3899 / 1000) * (1 / 4) + 10786 / 1000)
        (lo := 10) (hi := 201 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz2 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(4832 / 1000) * (1 / 4) + 11864 / 1000)
        (lo := 54 / 5) (hi := 217 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz3 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(5089 / 1000) * (1 / 4) + 12527 / 1000)
        (lo := 57 / 5) (hi := 229 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have harg : (5960 / 1000) * sigmaTrue 1 1 (-(3899 / 1000) * (1 / 4) + 10786 / 1000) -
          (5255 / 1000) * sigmaTrue 1 1 (-(4832 / 1000) * (1 / 4) + 11864 / 1000) -
          (7505 / 1000) * sigmaTrue 1 1 (-(5089 / 1000) * (1 / 4) + 12527 / 1000) +
          436 / 1000 ≤ -60 := by linarith
      have hstep := hmono harg
      have h60 := (sigmaTrue_bounds (gam := 1) (tau := 1) (A := -60)
        (lo := 60) (hi := 60035 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      linarith
    · unfold rPulse pulseZ1 pulseZ2 pulseZ3
      have hz1 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(3899 / 1000) * 3 + 10786 / 1000)
        (lo := 439 / 200) (hi := 11 / 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      have hz2 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(4832 / 1000) * 3 + 11864 / 1000)
        (lo := 661 / 200) (hi := 331 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have hz3 := (sigmaTrue_bounds (gam := 1) (tau := 1)
        (A := -(5089 / 1000) * 3 + 12527 / 1000)
        (lo := 339 / 100) (hi := 679 / 200) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      have harg : (0 : ℝ) <
          (5960 / 1000) * sigmaTrue 1 1 (-(3899 / 1000) * 3 + 10786 / 1000) -
          (5255 / 1000) * sigmaTrue 1 1 (-(4832 / 1000) * 3 + 11864 / 1000) -
          (7505 / 1000) * sigmaTrue 1 1 (-(5089 / 1000) * 3 + 12527 / 1000) +
          436 / 1000 := by linarith
      have hstrict := sigmaTrue_strictMono 1 1 (by norm_num) (by norm_num) harg
      have h0 : sigmaTrue 1 1 0 = 1 := by
        unfold sigmaTrue
        have : Real.sqrt (0 ^ 2 + 4 * 1 * 1) = 2 := by
          rw [show (0 : ℝ) ^ 2 + 4 * 1 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; norm_num
      linarith

end BioProblems.Proofs.RecurrentNeuralCRNSwitching
