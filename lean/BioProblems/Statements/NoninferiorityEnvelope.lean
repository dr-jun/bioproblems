import Mathlib

namespace BioProblems.Statements.NoninferiorityEnvelope

/- PMC4263690 · §§3.2–3.7 (2)–(9), especially §3.3 following (5) and §3.6 theorem · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263690/ -/
noncomputable def ce (Q : ℝ → ℝ) (z d m s : ℝ) := Q (z + (d-m)/s)

theorem nonvacuous : ∃ p r s t : ℝ, 0 < p ∧ p < r ∧ r < 1 ∧
    r - p = 1/10 ∧ 0 < s ∧ s^2 = (p*(1-p)+r*(1-r))/200 ∧
    s < t ∧ t^2 = (1/2)/200 := by
  refine ⟨1/20,3/20,Real.sqrt (7/8000),1/20,?_⟩
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 7/8000 by norm_num)
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < 7/8000 by norm_num)
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,hp,?_,?_,by norm_num⟩
  · linarith
  · nlinarith

end BioProblems.Statements.NoninferiorityEnvelope
