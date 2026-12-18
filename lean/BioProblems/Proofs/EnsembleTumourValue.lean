import BioProblems.Statements.EnsembleTumourValue

open BioProblems.Statements.EnsembleTumourValue

/- aff_ctrl_sys, pop_conservation, domain_invariance, def_ens_funct, exist_Gamma, grad_rep and def_TTP
   https://arxiv.org/src/2503.08927 -/
namespace BioProblems.Proofs.EnsembleTumourValue
noncomputable section

theorem solution_capacity (r d v k w : ℝ) (hk : 0 < k) (hw : 0 ≤ w) :
 perCell r d v k k w ≤ 0 := by simp [perCell, div_self hk.ne', hw]

theorem solution_transport (a b c d x y v : ℝ) :
 -(a+c*v)*x + (b+d*v)*y + ((a+c*v)*x-(b+d*v)*y) = 0 := by ring

theorem solution_affine (r d v n k w : ℝ) :
 perCell r d v n k w = perCell r d 0 n k w - 2*r*(1-n/k)*d*v := by
 unfold perCell
 ring

theorem solution_primitive (x y p q a : ℝ) :
 (x*p-y*q) - a*(p-q) - q*(x-y) = (x-a)*(p-q) := by ring

theorem solution_value (low high j k e : ℝ) (hl : low ≤ j) (hh : high ≤ k)
 (h₁ : j ≤ high + e) (h₂ : k ≤ low + e) : |low-high| ≤ e := by
 rw [abs_le]
 constructor <;> linarith

theorem solution_touch (m e : ℝ) (he : 0 < e) : m-e < m ∧ ¬(m < m) := by
 constructor <;> linarith

end
end BioProblems.Proofs.EnsembleTumourValue
