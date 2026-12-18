import BioProblems.Statements.EndometrialStability

open BioProblems.Statements.EndometrialStability

/- 10.1038/s41598-025-23149-x · Eq. (1), matrix form (3), Theorems 4.3 and 5.4.
   Machine-checked component of TrackBEight §7. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.EndometrialStability
noncomputable section

theorem solution_persistent : core 1 1 1 = (0,0,0) := by norm_num [core]

theorem solution_named_point_fails (eta nu : ℝ) (he : 0 < eta) (hn : 0 < nu) :
    eta*(1/nu) > 0 := by positivity

theorem solution_matrix_sign (mu t : ℝ) (hm : 0 < mu) (ht : 0 < t) :
    mu*t - (-mu*t) > 0 := by nlinarith

theorem solution_positive_root : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ block x = 0 := by
  have hc : Continuous block := by unfold block; fun_prop
  have hl : block 0 < 0 := by norm_num [block]
  have hu : 0 < block 1 := by norm_num [block]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (block 0) (block 1) from ⟨hl.le, hu.le⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (by intro h; rw [← h] at he; linarith),
    lt_of_le_of_ne hx.2 (by intro h; rw [h] at he; linarith), he⟩

theorem solution_weighted_balance (x y c m b g k h l z : ℝ)
    (e : z*g = k) :
    z*(m*x*(1-b*x)-g*x*y+h*y) + (l*c+k*x*y) =
    z*m*x*(1-b*x)+z*h*y+l*c := by rw [← e]; ring

theorem solution_cap (x mu b : ℝ) (hm : 0 < mu) :
    4*b*(mu*x*(1-b*x)) ≤ mu := by
  nlinarith [mul_nonneg hm.le (sq_nonneg (1-2*b*x))]

theorem solution_literal_reading :
    (-3:ℝ)*1-1^2-1*1+5*1 = 0 ∧
    ∃ z : ℝ, 0 < z ∧ z^3 + 239*z^2/40 - 135*z/16 - 127/40 = 0 := by
  refine ⟨by norm_num, ?_⟩
  let f : ℝ → ℝ := fun z => z^3 + 239*z^2/40 - 135*z/16 - 127/40
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f 0 < 0 := by norm_num [f]
  have hu : 0 < f 2 := by norm_num [f]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 2) from ⟨hl.le,hu.le⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (by intro h; rw [← h] at he; linarith), he⟩

end
end BioProblems.Proofs.EndometrialStability
