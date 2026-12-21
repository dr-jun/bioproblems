import BioProblems.Statements.TumorResponseCalibration
open BioProblems.Statements.TumorResponseCalibration

namespace BioProblems.Proofs.TumorResponseCalibration

/- PMC9469692, Results Modeling the intrinsic tumor growth, displayed TGR equation, Figs 1 and 3 · https://doi.org/10.1002/psp4.12836 -/
theorem solution_direction (r z : ℝ) (hz : 0 ≤ z) :
    response r z = (1+r*z)/(1+z) ∧ (response r z < 0 ↔ 1+r*z < 0) := by
  have e : response r z = (1+r*z)/(1+z) := by unfold response; field_simp; ring
  rw [e]
  refine ⟨rfl, ?_⟩
  rw [div_lt_iff₀ (show (0 : ℝ) < 1+z by positivity), zero_mul]

theorem solution_unique_index (r z y : ℝ) (hz : 0 ≤ z) (hr : r < 1) :
    response r z = y ↔ r < y ∧ z = (1-y)/(y-r) := by
  have p : 0 < 1+z := by linarith
  unfold response
  constructor
  · intro e
    have q : r < y := by rw [← e]; exact lt_add_of_pos_right _ (div_pos (by linarith) p)
    obtain h := (div_eq_iff p.ne').mp (show (1-r)/(1+z) = y-r by linarith)
    exact ⟨q,(eq_div_iff (sub_pos.mpr q).ne').2 (by nlinarith)⟩
  rintro ⟨q,e⟩
  have j := (eq_div_iff (sub_pos.mpr q).ne').mp e
  have k := (div_eq_iff p.ne').2 (show 1-r = (y-r)*(1+z) by nlinarith)
  linarith

theorem solution_equivalence (a b d e f : ℝ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    a*d/e = b*d/f ↔ a*f = b*e := by
  rw [div_eq_div_iff he.ne' hf.ne']
  constructor
  · intro h
    apply mul_right_cancel₀ hd.ne'
    linear_combination h
  intro h
  linear_combination d*h

theorem solution_same_mean :
    (response 0 0 + response 0 ((2*(1/4))^2))/2 < response 0 ((1/4)^2) ∧
    (response 0 0 + response 0 ((2*2)^2))/2 > response 0 (2^2) := by
  norm_num [response]

end BioProblems.Proofs.TumorResponseCalibration
