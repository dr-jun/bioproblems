import BioProblems.Statements.OxygenBudgetProjection
open BioProblems.Statements.OxygenBudgetProjection

namespace BioProblems.Proofs.OxygenBudgetProjection

/- arXiv:2608.18974 · Problem (P), SistemaControlado, funcionalObjetivo, adjoint_system_ode, VI_PMP_expanded and projection proposition · https://arxiv.org/abs/2608.18974 -/
theorem solution_upper (u M c a k z r : ℝ) (hu : 0 ≤ u) (hm : a ≤ u)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hz : 0 ≤ z) (hr : 0 ≤ r) (h : u=M) :
    r*M*(a-M)-k*c*M*z ≤ 0 := by
  subst M
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hr hu) (sub_nonpos.mpr hm)) (by positivity))

theorem solution_oxygen (u M b A z k p s : ℝ) (hu : 0 ≤ u) (hm : u ≤ M)
    (hb : 0 < b) (ha : 0 ≤ A) (hz : 0 ≤ z) (hk : 0 < k) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    b*(-p*M/b)-A*u*z/(k+z)+(1-s)*p*u ≤ 0 := by
  have he : b*(-p*M/b)= -p*M := by field_simp
  rw [he]
  have hd : 0 ≤ A*u*z/(k+z) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm hp, show 0 ≤ s*p*u by positivity]

theorem solution_projection (x y h g : ℝ) (he : 0 ≤ (x-h+g)*(y-x)) :
    (y-x)^2-2*g*(y-x) ≤ (y-h)^2-(x-h)^2 := by linarith

theorem solution_budget (cost gap g mass cap : ℝ)
    (hc : gap ≤ cost+g*(mass-cap)) (hg : 0 ≤ g) (hm : mass ≤ cap) :
    gap ≤ cost := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr hm)]

theorem solution_mesh (v low high err : ℝ) (h : v ≤ high) (g : high ≤ low+err)
    (e : low ≤ v) : 0 ≤ high-v ∧ high-v ≤ err := by constructor <;> linarith

end BioProblems.Proofs.OxygenBudgetProjection
