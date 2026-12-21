import BioProblems.Statements.WhealReservoirFront
open BioProblems.Statements.WhealReservoirFront

namespace BioProblems.Proofs.WhealReservoirFront

/- PMC6961880 · Eq. 1, Methods mast-cell release, quantitative analysis Eqs. 2–5 and S2 Fig · https://pmc.ncbi.nlm.nih.gov/articles/PMC6961880/ -/
theorem solution_peak (D A t : ℝ) (hd : 0 < D) (ha : 0 < A) (ht : 0 < t) :
    radiusSq D A t ≤ 4*D*A/Real.exp 1 := by
  have he := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < A/t/Real.exp 1 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at h
  have h' : Real.log (A/t) ≤ A/t/Real.exp 1 := by linarith
  calc
    _ ≤ 4*D*t*(A/t/Real.exp 1) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by field_simp

theorem solution_attained {D A : ℝ} (ha : 0 < A) :
    radiusSq D A (A/Real.exp 1) = 4*D*A/Real.exp 1 := by
  have h : A/(A/Real.exp 1) = Real.exp 1 := by field_simp
  unfold radiusSq
  rw [h, Real.log_exp]
  ring

theorem solution_release {s t v h : ℝ} (hh : 0 < h) (hs : t = s - h*v) :
    (s-t)/h = v := by
  rw [hs]
  field_simp
  ring

theorem solution_storage_derivative :
    (∀ t : ℝ, HasDerivAt (fun x : ℝ => 1-x) (-1) t) ∧
    (1-(1/2:ℝ))/(1/4) ≠ (1-(1/2:ℝ))/(1/8) := by
  constructor
  · intro t
    simpa using (hasDerivAt_id' t).const_sub 1
  · norm_num

end BioProblems.Proofs.WhealReservoirFront
