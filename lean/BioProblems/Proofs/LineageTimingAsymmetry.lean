import BioProblems.Statements.LineageTimingAsymmetry
open BioProblems.Statements.LineageTimingAsymmetry

namespace BioProblems.Proofs.LineageTimingAsymmetry

/- PMC3851994 · Eqs. (1)–(10), Figs. 2, 8–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3851994/ -/
theorem solution_peak (h u v : ℝ) (hh : 0 ≤ h) (hu : 0 < u) (hv : u ≤ v) :
    IsGreatest (Set.range (fun t => ramp h u t - ramp h v t)) (h*(1-u/v)) := by
  have hvp := hu.trans_le hv
  have huv : u/v ≤ 1 := (div_le_one hvp).mpr hv
  constructor
  · exact ⟨u,by simp [ramp,div_self hu.ne',min_eq_left huv,mul_sub]⟩
  · rintro _ ⟨t,rfl⟩
    dsimp only [ramp]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hh
    by_cases ht : t ≤ u
    · rw [min_eq_left ((div_le_one hu).mpr ht),min_eq_left ((div_le_one hvp).mpr (ht.trans hv))]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv)]
    · rw [min_eq_right ((one_le_div hu).mpr (le_of_not_ge ht))]
      exact sub_le_sub_left (le_min (div_le_div_of_nonneg_right (le_of_not_ge ht) hvp.le) huv) _

theorem solution_diagonal (a k b x u v : ℝ) :
    (a*u*x/(k+x)+b*k/(k+x)-x)-(a*v*x/(k+x)+b*k/(k+x)-x) =
    a*(u-v)*x/(k+x) := by ring

end BioProblems.Proofs.LineageTimingAsymmetry
