import BioProblems.Statements.OxygenTumourThreshold
open BioProblems.Statements.OxygenTumourThreshold

namespace BioProblems.Proofs.OxygenTumourThreshold

/- PMC10703000, Eqs. 2.1–2.2, hypoxia and combination treatment model · https://doi.org/10.3934/mbe.2023783 -/
theorem solution_equilibrium (k a b m : ℝ) (hk : 0 < k) (hb : 0 < b) (hm : 0 < m) :
    a*(1-k/b)-m*saddle k a b m*(k/b)=0 ∧
      -(b*saddle k a b m)*(m*(k/b))= -a*(b-k) := by
  unfold saddle
  constructor <;> field_simp
  ring

theorem solution_turning (k a b m T : ℝ) (hb : 0 < b) :
    -b*(a*(1-k/b)-m*T*(k/b))=k*m*T-a*(b-k) := by field_simp; ring

theorem solution_ratio (v w k b : ℝ) (hb : 0 ≤ b) (h : v ≤ w) :
    0 ≤ (k-b*v)-(k-b*w) := by nlinarith [mul_le_mul_of_nonneg_left h hb]
theorem solution_pulse (k a b m T db : ℝ) (hb : 0 < b) :
    -db*(k/b)-b*(a*(1-k/b)-m*T*(k/b))=k*m*T-a*(b-k)-db*k/b := by
  linear_combination solution_turning k a b m T hb

end BioProblems.Proofs.OxygenTumourThreshold
