import BioProblems.Statements.PortalPathCount
open BioProblems.Statements.PortalPathCount

namespace BioProblems.Proofs.PortalPathCount

/- PMC4489575, Eqs. 12–13, 15–22, 25–29, random walks · https://doi.org/10.1371/journal.pone.0130366 -/
theorem solution_direction (q : ℝ) (h : 0 < q) (h' : q < 1)
    (n m : ℕ) (hm : 0 < m) (hn : m ≤ n) : path q n < path q (n-m) := by
  exact pow_lt_pow_right_of_lt_one₀ h h' (show n-m<n by omega)
theorem solution_counter : ¬path (1/360) 2 > path (1/360) 1 := by norm_num [path]
theorem solution_count (a b q : ℝ) (n m : ℕ) (h : 0 < q) :
    a*path q (n+m) > b*path q n ↔ a*q^m > b := by
  unfold path
  rw [pow_add,mul_comm (q^n),← mul_assoc]
  exact mul_lt_mul_iff_left₀ (pow_pos h n)
theorem solution_wrong_origin (w : ℝ) : w ≠ w+1 ∧ (w+1)-w=1 := by constructor <;> linarith
theorem solution_length (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (h : u ≤ 1) :
    d ≤ d/u ∧ (d=d/u ↔ u=1) := by
  rw [le_div_iff₀ hu,eq_div_iff hu.ne']
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro he
    nlinarith
  · rintro rfl
    ring
theorem solution_derivative_counter :
    -Real.sin (Real.pi/2) ≠ Real.sin (Real.pi/2) := by norm_num [Real.sin_pi_div_two]
theorem solution_geometry :
    Real.sin (Real.pi/2)=1 ∧ Real.sin Real.pi=0 ∧
     HasDerivAt Real.cos (-Real.sin (Real.pi/2)) (Real.pi/2) ∧
     (1:ℝ)/1 < 1/(1/2) := by
  exact ⟨Real.sin_pi_div_two, Real.sin_pi,Real.hasDerivAt_cos _,by norm_num⟩

end BioProblems.Proofs.PortalPathCount
