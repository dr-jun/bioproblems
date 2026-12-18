import BioProblems.Statements.NutrientLogisticControl

open BioProblems.Statements.NutrientLogisticControl

/- CH2, nutr, A1–A4, b:logi2, THM:WEAK, wf:sigma, THM:WEAK:2d3d and sig:infty
   https://arxiv.org/src/2202.11007 -/
namespace BioProblems.Proofs.NutrientLogisticControl
noncomputable section

theorem solution_barrier (a b m r : ℝ) (hb : 0 < b) (h : a*m/b < r) :
    netRate a b m r < 0 := by unfold netRate; rw [mul_comm b]; exact sub_neg.mpr ((div_lt_iff₀ hb).mp h)
theorem solution_accumulation (start final budget sink : ℝ)
    (h : final-start ≤ budget-sink) (hf : 0 ≤ final) :
    sink ≤ start+budget := by linarith
theorem solution_flux (x y z : ℝ) : x*(y-z)^2 = x*y^2-2*x*y*z+x*z^2 := by ring
theorem solution_boundary_error (c : ℝ) : -8 + c*0 ≠ 0 := by norm_num
theorem solution_repaired (n m : ℝ) (hm : 0 < m) : m*n=0 ↔ n=0 := by simp [hm.ne']

end
end BioProblems.Proofs.NutrientLogisticControl
