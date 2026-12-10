import BioProblems.Statements.PrivateSurvivalLaplace

namespace BioProblems.Proofs.PrivateSurvivalLaplace

open MeasureTheory BioProblems.Statements.PrivateSurvivalLaplace
open scoped BigOperators ENNReal

private lemma l1Dist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1Dist_eq_zero_imp {d : ℕ} {x y : Fin d → ℝ} (h : l1Dist x y = 0) : x = y := by
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin d)), |x i - y i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h
  funext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall i (Finset.mem_univ i)))

private lemma l1Dist_sub_le {d : ℕ} (z x y : Fin d → ℝ) :
    l1Dist z y - l1Dist z x ≤ l1Dist x y := by
  simp only [l1Dist, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have htri : |z i - y i| ≤ |z i - x i| + |x i - y i| := by
    simpa [sub_add_sub_cancel] using abs_add_le (z i - x i) (x i - y i)
  linarith

theorem solution_main : BioProblems.Statements.PrivateSurvivalLaplace.Target := by
  intro D d adj f ε hε hbdd x y hxy s hs
  set Δ : ℝ := sSup (neighborDistances adj f)
  set b : ℝ := Δ / ε
  have h0_mem : (0 : ℝ) ∈ neighborDistances adj f := Set.mem_insert 0 _
  have hxy_mem : l1Dist (f x) (f y) ∈ neighborDistances adj f :=
    Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩
  have hΔ_nonneg : 0 ≤ Δ := le_csSup hbdd h0_mem
  have hdist_le : l1Dist (f x) (f y) ≤ Δ := le_csSup hbdd hxy_mem
  have hone_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
  by_cases hb : b = 0
  · have hΔ0 : Δ = 0 := by
      have : Δ / ε = 0 := hb
      exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hε)
    have hdist0 : l1Dist (f x) (f y) = 0 :=
      le_antisymm (hΔ0 ▸ hdist_le) (l1Dist_nonneg (f x) (f y))
    have hfeq : f x = f y := l1Dist_eq_zero_imp hdist0
    simp only [laplaceRelease, if_pos hb, hfeq]
    calc Measure.dirac (f y) s
        = 1 * Measure.dirac (f y) s := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (f y) s := by
          gcongr
  · have hb_pos : 0 < b := lt_of_le_of_ne (div_nonneg hΔ_nonneg hε.le) (Ne.symm hb)
    have hpoint : ∀ z : Fin d → ℝ,
        laplaceDensity b (f x) z ≤ ENNReal.ofReal (Real.exp ε) * laplaceDensity b (f y) z := by
      intro z
      simp only [laplaceDensity]
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      apply ENNReal.ofReal_le_ofReal
      have htri : l1Dist z (f y) - l1Dist z (f x) ≤ Δ :=
        le_trans (l1Dist_sub_le z (f x) (f y)) hdist_le
      have hdiv : (l1Dist z (f y) - l1Dist z (f x)) / b ≤ ε := by
        rw [div_le_iff₀ hb_pos]
        have hbε : ε * b = Δ := mul_div_cancel₀ Δ (ne_of_gt hε)
        linarith
      have hexp_arg : -l1Dist z (f x) / b ≤ ε + -l1Dist z (f y) / b := by
        have : -l1Dist z (f x) / b - (-l1Dist z (f y) / b) =
            (l1Dist z (f y) - l1Dist z (f x)) / b := by ring
        linarith
      have hexp : Real.exp (-l1Dist z (f x) / b) ≤
          Real.exp ε * Real.exp (-l1Dist z (f y) / b) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_arg
      have hcoeff : 0 ≤ (2 * b)⁻¹ ^ d := by positivity
      have hmul := mul_le_mul_of_nonneg_left hexp hcoeff
      linarith
    simp only [laplaceRelease, if_neg hb]
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    calc ∫⁻ z in s, laplaceDensity b (f x) z
        ≤ ∫⁻ z in s, ENNReal.ofReal (Real.exp ε) * laplaceDensity b (f y) z :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ z in s, laplaceDensity b (f y) z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end BioProblems.Proofs.PrivateSurvivalLaplace
