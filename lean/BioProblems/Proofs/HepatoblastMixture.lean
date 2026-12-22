import BioProblems.Statements.HepatoblastMixture

noncomputable section
namespace BioProblems.Proofs.HepatoblastMixture
open BioProblems.Statements.HepatoblastMixture

theorem solution_identify {b r x : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hr : 0 < r)
    (hx : 0 ≤ x) (hv : x < 1) :
    bile b r = x ↔ b = 2*x/(r*(1-x)+x) := by
  have hd : 0 < 2-b+r*b := add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have he : 0 < r*(1-x)+x := add_pos_of_pos_of_nonneg (mul_pos hr (by linarith)) hx
  unfold bile
  rw [div_eq_iff hd.ne',eq_div_iff he.ne']
  constructor <;> intro g <;> linarith

theorem solution_equal (b : ℝ) : bile b 1 = b/2 := by
  simp [bile]

theorem solution_same_fraction :
    bile (1/5) 1 = bile (1/2) (1/3) ∧ (1:ℝ)/5 ≠ 1/2 := by norm_num [bile]

theorem solution_detection {s b : ℝ} (hs : s ≤ 1) (hb : 0 ≤ b) (h : s*b = 0.107) :
    0.107 ≤ b := by nlinarith

theorem solution_detection_example : (0.535:ℝ)*0.2=0.107 ∧ (0.107:ℝ)*1=0.107 := by norm_num

end BioProblems.Proofs.HepatoblastMixture
