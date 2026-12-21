import BioProblems.Statements.CancerHamiltonianBox
open BioProblems.Statements.CancerHamiltonianBox

namespace BioProblems.Proofs.CancerHamiltonianBox

/- arXiv 2609.11197, state and cost equations, mutation matrix, Algorithms 1–2, Hamiltonian verification and numerical examples · https://arxiv.org/abs/2609.11197 -/
theorem solution_difference (g a u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    cost g a u-cost g a v=(u-v)*(g-a/((1+u)*(1+v))) := by
  unfold cost
  field_simp
  ring
theorem solution_endpoint (g a u : ℝ) (hg : 0<g) (ha : a≤g) (hu : 0≤u) :
    cost g a 0≤cost g a u := by
  simp only [cost,mul_zero,zero_div,sub_zero]
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right ha hu,mul_nonneg hg.le (sq_nonneg u)]
theorem solution_counter : (0:ℝ)<1-1/2 ∧ ∀ u : ℝ, 0≤u → cost 1 (1/2) 0≤cost 1 (1/2) u := by
  exact ⟨by norm_num,fun u hu => solution_endpoint _ _ _ (by norm_num) (by norm_num) hu⟩
theorem solution_interior (g v u : ℝ) (_hv : 0≤v) (hu : 0≤u) :
    cost g (g*(1+v)^2) u-cost g (g*(1+v)^2) v=g*(u-v)^2/(1+u) := by
  unfold cost
  field_simp
  ring
theorem solution_column (r t s : ℝ) (hr : 0<r) (ht : 0<t) :
    r*(1-t)+t*r*s=r ↔ s=1 := by
  rw [show r*(1-t)+t*r*s=r+t*r*(s-1) by ring]
  simp [ht.ne',hr.ne',sub_eq_zero]

end BioProblems.Proofs.CancerHamiltonianBox
