import Mathlib

namespace BioProblems.Statements.BanditControlReserve

/- 1507.08025 · §§2–4, Controlled Gittins Index Approach and Tables 6–7 · https://arxiv.org/abs/1507.08025 -/
noncomputable def step (p d u v : ℝ) := p+d*(p*u+(1-p)*v)
noncomputable def reserve (t c p q : ℝ) := c*p+(t-c)*q
theorem nonvacuous :
    step (1/2) 1 (2/3) (1/2) = 13/12 ∧ reserve 80 20 (3/10) (3/5)=42 := by
  norm_num [step,reserve]

end BioProblems.Statements.BanditControlReserve
