import BioProblems.Statements.IncidenceHookSign
open BioProblems.Statements.IncidenceHookSign

namespace BioProblems.Proofs.IncidenceHookSign

/- PMC12676425, Eqs. 1–7, Section 6, Propositions 6.1, 6.4 and 6.5 · https://pubmed.ncbi.nlm.nih.gov/41356066/ -/
theorem solution_threshold (a b m x y : ℝ) (hy : y < 1) :
    coef a b m x y < 0 ↔ (a*(2*x-1)-b)/(1-y) < m := by
  unfold coef
  rw [div_lt_iff₀ (by linarith : 0 < 1-y)]
  constructor <;> intro h <;> linarith

theorem solution_wrong_sign (x y : ℝ) (hy : 0 ≤ y) (hl : y < 1) :
    coef 0 1 (1/4) x y < 0 ∧ (1:ℝ)/4 < (1-0*(2*x-1))/(1-y) := by
  unfold coef
  rw [lt_div_iff₀ (by linarith : 0 < 1-y)]
  constructor <;> linarith

theorem solution_state_shift (a b m x y d e : ℝ) :
    coef (a-d) b m (x+e) y - coef a b m x y = -d*(2*x-1)+2*(a-d)*e ∧
    coef a (b-d) m (x+e) y - coef a b m x y = d+2*a*e := by
  unfold coef
  constructor <;> ring

theorem solution_dip (c w f : ℝ) (hw : 0 < w) :
    c*w+f < 0 ↔ c < -f/w := by
  rw [lt_div_iff₀ hw]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.IncidenceHookSign
