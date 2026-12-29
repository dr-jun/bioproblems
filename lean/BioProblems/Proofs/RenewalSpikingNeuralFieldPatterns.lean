import BioProblems.Statements.RenewalSpikingNeuralFieldPatterns

/-!
# Formal Proofs for Pattern Formation in a Spiking Neural-Field of Renewal Neurons

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
two verbatim errata in `Pattern_arxiv.tex` (`L629/L369` flipped sign on the double-integral
hazard perturbation term breaking the Poisson/Wilson-Cowan reduction, and `L1365`
`f_1(A) = (2 pi A)^{-n}` power/label error) for Dumont and Tarniceriu (2024, `arXiv:2406.01167`).
-/

namespace BioProblems.RenewalSpikingNeuralFieldPatterns

noncomputable section

/-! ### Suite 1: Asynchronous Renewal Steady-State & Torus Volume Scaling (`Eqs. ss, SFR`) -/

theorem solution_asynchronous_renewal_steady_state_and_hazard_scaling :
    (∀ piVal mu : ℝ, ∀ n : ℕ, 0 < piVal → 0 < mu →
      0 < asyncPoissonRate piVal n mu ∧
      (torusVol piVal n * asyncPoissonRate piVal n mu)⁻¹ = 1 / mu) ∧
    (∀ piVal mu : ℝ, ∀ n : ℕ, 0 < piVal → 0 < mu →
      asyncPoissonRate piVal n mu * (1 / mu) = 1 / torusVol piVal n) := by
  refine ⟨?_, ?_⟩
  · intro piVal mu n hpi hmu
    unfold asyncPoissonRate torusVol
    have hvol : 0 < (2 * piVal) ^ n := pow_pos (by linarith) n
    have hvol0 : (2 * piVal) ^ n ≠ 0 := ne_of_gt hvol
    refine ⟨div_pos hmu hvol, ?_⟩
    rw [mul_div_cancel₀ mu hvol0, one_div]
  · intro piVal mu n hpi hmu
    unfold asyncPoissonRate torusVol
    have hvol0 : (2 * piVal) ^ n ≠ 0 := ne_of_gt (pow_pos (by linarith) n)
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    field_simp [hvol0, hmu0]

/-! ### Suite 2: Exponential Synaptic Filter Laplace Transform Properties (`L608, L633`) -/

theorem solution_synaptic_filter_laplace_properties :
    (∀ tau : ℝ, synFilter tau 0 = 1) ∧
    (∀ tau lam : ℝ, 0 < tau → 0 ≤ lam → 0 < synFilter tau lam ∧ synFilter tau lam ≤ 1) ∧
    (∀ tau lam1 lam2 : ℝ, 0 < tau → 0 ≤ lam1 → lam1 < lam2 →
      synFilter tau lam2 < synFilter tau lam1) := by
  refine ⟨fun tau => by unfold synFilter; simp, ?_, ?_⟩
  · intro tau lam htau hlam
    unfold synFilter
    have hden : 0 < 1 + tau * lam := by nlinarith
    exact ⟨one_div_pos.mpr hden, (div_le_one hden).mpr (by nlinarith)⟩
  · intro tau lam1 lam2 htau hlam1 h12
    unfold synFilter
    have hd1 : 0 < 1 + tau * lam1 := by nlinarith
    exact div_lt_div_of_pos_left (by norm_num) hd1 (by nlinarith)

/-! ### Suite 3: Exact Wilson-Cowan Factorization of the True Poisson Characteristic Equation -/

theorem solution_true_poisson_wilson_cowan_factorization :
    -- With the true minus sign from `L600`, `charTruePoisson` factors EXACTLY into `(lam / (S + lam)) * (1 - Jhat * kappa_lam * Sprime * qTot)`!
    (∀ S lam Jhat tau Sprime qTot : ℝ, S + lam ≠ 0 →
      charTruePoisson S lam Jhat tau Sprime qTot =
        (lam / (S + lam)) * (1 - Jhat * synFilter tau lam * Sprime * qTot)) ∧
    -- Hence `lam = 0` is ALWAYS an exact root (`charTruePoisson S 0 ... = 0`) and for `lam != 0`,
    -- roots satisfy exact Wilson-Cowan dispersion `1 + tau * lam = Jhat * Sprime * qTot`!
    (∀ S Jhat tau Sprime qTot : ℝ, S ≠ 0 →
      charTruePoisson S 0 Jhat tau Sprime qTot = 0) ∧
    (∀ S lam Jhat tau Sprime qTot : ℝ, S + lam ≠ 0 → lam ≠ 0 → 1 + tau * lam ≠ 0 →
      (charTruePoisson S lam Jhat tau Sprime qTot = 0 ↔
        1 + tau * lam = Jhat * Sprime * qTot)) := by
  have hfac : ∀ S lam Jhat tau Sprime qTot : ℝ, S + lam ≠ 0 →
      charTruePoisson S lam Jhat tau Sprime qTot =
        (lam / (S + lam)) * (1 - Jhat * synFilter tau lam * Sprime * qTot) := by
    intro S lam Jhat tau Sprime qTot hSl
    unfold charTruePoisson
    have h1 : 1 - S / (S + lam) = lam / (S + lam) := by
      rw [eq_div_iff hSl, sub_mul, one_mul, div_mul_cancel₀ S hSl]; ring
    calc 1 - Jhat * synFilter tau lam * Sprime * qTot - S / (S + lam) +
          Jhat * synFilter tau lam * Sprime * qTot * (S / (S + lam))
        = (1 - S / (S + lam)) * (1 - Jhat * synFilter tau lam * Sprime * qTot) := by ring
      _ = (lam / (S + lam)) * (1 - Jhat * synFilter tau lam * Sprime * qTot) := by rw [h1]
  refine ⟨hfac, ?_, ?_⟩
  · intro S Jhat tau Sprime qTot hS
    rw [hfac S 0 Jhat tau Sprime qTot (by simpa), zero_div, zero_mul]
  · intro S lam Jhat tau Sprime qTot hSl hlam htl
    rw [hfac S lam Jhat tau Sprime qTot hSl]
    have hfrac : lam / (S + lam) ≠ 0 := div_ne_zero hlam hSl
    rw [mul_eq_zero]
    constructor
    · rintro (h0 | h1)
      · exact absurd h0 hfrac
      · unfold synFilter at h1
        have hmul := congrArg (fun x => (1 + tau * lam) * x) h1
        have hsimpl : (1 + tau * lam) * (1 - Jhat * (1 / (1 + tau * lam)) * Sprime * qTot) =
            (1 + tau * lam) - Jhat * Sprime * qTot := by
          have : Jhat * (1 / (1 + tau * lam)) * Sprime * qTot =
              (Jhat * Sprime * qTot) / (1 + tau * lam) := by ring
          rw [mul_sub, mul_one, this, mul_div_cancel₀ _ htl]
        linarith
    · intro heq
      right; unfold synFilter
      have : Jhat * (1 / (1 + tau * lam)) * Sprime * qTot =
          (Jhat * Sprime * qTot) / (1 + tau * lam) := by ring
      rw [this, ← heq, div_self htl, sub_self]

/-! ### Suite 4: Verbatim Sign Erratum in `L629 / L369` (`charPrinted` vs `charTrue`) -/

theorem solution_verbatim_erratum_l629_characteristic_sign_flip :
    -- Printed `charPrintedPoisson` (`L368-L369, L655-L656`) differs from `charTruePoisson` by `-2 Jhat kappa_lam S' qTot S / (S + lam)`
    (∀ S lam Jhat tau Sprime qTot : ℝ,
      charPrintedPoisson S lam Jhat tau Sprime qTot - charTruePoisson S lam Jhat tau Sprime qTot =
        -2 * Jhat * synFilter tau lam * Sprime * qTot * (S / (S + lam))) ∧
    -- At `lam = 0`, printed `L368-L369` evaluates to `-2 Jhat S' qTot < 0` (non-zero for all positive coupling!),
    -- and predicts unphysical zero-threshold instability even for arbitrarily small positive `Jhat`!
    (∀ S Jhat tau Sprime qTot : ℝ, 0 < S → 0 < Jhat → 0 < Sprime → 0 < qTot →
      charPrintedPoisson S 0 Jhat tau Sprime qTot = -2 * Jhat * Sprime * qTot ∧
      charPrintedPoisson S 0 Jhat tau Sprime qTot < 0) := by
  refine ⟨fun _ _ _ _ _ _ => by unfold charPrintedPoisson charTruePoisson; ring, ?_⟩
  intro S Jhat tau Sprime qTot hS hJ hSp hq
  unfold charPrintedPoisson synFilter
  have hS0 : S ≠ 0 := ne_of_gt hS
  have heq : 1 - Jhat * (1 / (1 + tau * 0)) * Sprime * qTot - S / (S + 0) -
      Jhat * (1 / (1 + tau * 0)) * Sprime * qTot * (S / (S + 0)) = -2 * Jhat * Sprime * qTot := by
    simp only [mul_zero, add_zero, div_one, div_self hS0]
    ring
  have hpos : 0 < 2 * Jhat * Sprime * qTot := by positivity
  exact ⟨heq, by linarith⟩

/-! ### Suite 5: Verbatim Erratum in `L1365` (`f_1(A) = (2 pi A)^{-n}` vs `(A (2 pi)^n)^{-1}`) -/

theorem solution_verbatim_erratum_l1365_asynchronous_exponent :
    -- Exact ratio `f2Correct / f2PrintedL1365 = A^(n - 1)` for `n >= 1`, disagreeing for all `n >= 2` and `A != 1`!
    (∀ piVal A : ℝ, ∀ n : ℕ, 0 < piVal → 0 < A →
      f2PrintedL1365 piVal A (n + 1) = f2Correct piVal A (n + 1) / A ^ n) ∧
    (∀ piVal A : ℝ, ∀ n : ℕ, 0 < piVal → 1 < A → 1 ≤ n →
      f2PrintedL1365 piVal A (n + 1) < f2Correct piVal A (n + 1)) := by
  have hrel : ∀ piVal A : ℝ, ∀ n : ℕ, 0 < piVal → 0 < A →
      f2PrintedL1365 piVal A (n + 1) = f2Correct piVal A (n + 1) / A ^ n := by
    intro piVal A n _ _
    unfold f2PrintedL1365 f2Correct
    rw [mul_inv, mul_pow, inv_pow, inv_pow, mul_inv, pow_succ A n, mul_inv, div_eq_mul_inv]
    ring
  refine ⟨hrel, ?_⟩
  intro piVal A n hpi hA1 hn1
  have hA0 : 0 < A := by linarith
  rw [hrel piVal A n hpi hA0]
  have hfc : 0 < f2Correct piVal A (n + 1) := by
    unfold f2Correct
    exact inv_pos.mpr (mul_pos hA0 (pow_pos (by linarith) (n + 1)))
  have hAn1 : 1 < A ^ n := one_lt_pow₀ hA1 (by omega)
  exact div_lt_self hfc hAn1

end

end BioProblems.RenewalSpikingNeuralFieldPatterns
