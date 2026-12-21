import BioProblems.Statements.CancerRouteFlux
open BioProblems.Statements.CancerRouteFlux

namespace BioProblems.Proofs.CancerRouteFlux

/- arXiv:1808.04073 · Quick guide to equations and assumptions, Results transition paths and flux paragraphs · https://arxiv.org/abs/1808.04073 -/
theorem solution_not_probability : 1 < (Nat.choose 3 2 : ℝ) := by
  norm_num [Nat.choose]
theorem solution_sum (a b c : ℝ) (h : 0<a+b+c) :
    weight a b c + weight b c a + weight c a b = 1 := by
  unfold weight
  rw [show b+c+a=a+b+c by ring,show c+a+b=a+b+c by ring,← add_div,← add_div,div_self h.ne']
theorem solution_order (a b c : ℝ) (h : 0<a+b+c) :
    weight a b c<weight b c a ↔ a<b := by
  unfold weight
  rw [show b+c+a=a+b+c by ring,div_lt_div_iff_of_pos_right h]
theorem solution_rank : (0:ℝ)<22157 ∧ 22157 < (23813:ℝ) ∧ 23813 < (262270:ℝ) ∧
    0<(93693:ℝ) ∧ 93693 < (202450:ℝ) ∧ 202450 < (218300:ℝ) := by norm_num
theorem solution_flux_precision : (8509:ℕ)+719+773=10001 ∧
    (4243:ℕ)+1821+3935=9999 := by norm_num

end BioProblems.Proofs.CancerRouteFlux
