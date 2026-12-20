import BioProblems.Statements.TissueMovingEdge
open BioProblems.Statements.TissueMovingEdge

/- Eqs. (1)–(19), boundary map and numerical projection.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7141575.1/PMC7141575.1.xml -/
namespace BioProblems.Proofs.TissueMovingEdge
noncomputable section

theorem solution_chain (v x b h t z : ℝ) (hh : 0 < h) :
    (t+x*b*z)+transport v x b h*(h*z) = t+v*z := by
  unfold transport
  field_simp
  ring
theorem solution_missing_factor :
    transport 0 0 1 2 ≠ (0-1)/2 ∧ transport 1 1 1 2 = 0 := by norm_num [transport]
theorem solution_normalise (x y : ℝ) (h : 1 < x+y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x/(x+y) ∧ 0 ≤ y/(x+y) ∧ x/(x+y)+y/(x+y) = 1 := by
  have hp : 0 < x+y := by linarith
  exact ⟨by positivity,by positivity,by rw [← add_div,div_self hp.ne']⟩
theorem solution_noise (m s : ℝ) (hs : 0 < s) : ∃ z : ℝ, m+s*z < 0 := by
  refine ⟨(-1-m)/s,?_⟩
  rw [mul_div_cancel₀ _ hs.ne']
  linarith
theorem solution_sum (p q a b d x y z : ℝ) :
    a*(2*p-1)*x + (a*(2*(1-p)*x)+b*(2*q-1)*y) + (b*(2*(1-q)*y)-d*z) =
      a*x+b*y-d*z := by ring
theorem solution_bias (d : ℝ) (h : 0 < d) :
    (max 0 (-d)+max 0 d)/2 > ((-d)+d)/2 := by
  rw [max_eq_left (by linarith : -d ≤ 0),max_eq_right h.le]
  linarith

end
end BioProblems.Proofs.TissueMovingEdge
