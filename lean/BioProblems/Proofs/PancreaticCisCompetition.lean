import BioProblems.Statements.PancreaticCisCompetition

noncomputable section
namespace BioProblems.Proofs.PancreaticCisCompetition
open BioProblems.Statements.PancreaticCisCompetition

theorem solution_binding_error (x n d k : ℝ) (h : mass x n d k=0) :
    (n+d+k)*x-n*d=x^2 := by unfold mass at h; linarith
theorem solution_unique (x y n d k : ℝ) (hx : mass x n d k=0)
    (hy : mass y n d k=0) (hxn : x ≤ n) (hyd : y ≤ d) (hk : 0 < k) : x=y := by
  have g : 0 < n+d+k-x-y := by linarith
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y)*(n+d+k-x-y)=0 from ?_)).resolve_right g.ne'
  unfold mass at hx hy
  linarith

theorem solution_binding_order (n d j : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hj : 0 ≤ j) :
    binding n d < binding n j ↔ d < j := by
  unfold binding
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have g : 0 < n^2 := by positivity
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith : n^2*d < n^2*j) g.le
  · intro h
    linarith [mul_lt_mul_of_pos_left h g]

theorem solution_tight_limit :
    mass 1 1 1 0=0 ∧ binding 1 1=1/2 ∧ mass (1/2) 1 1 0 ≠ 0 := by
  norm_num [mass,binding]

end BioProblems.Proofs.PancreaticCisCompetition
