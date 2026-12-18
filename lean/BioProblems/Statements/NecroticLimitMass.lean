import Mathlib

/- Press, Eq2, (A1)–(A4), (H1)–(H7), Cond1–2, Theo-conv-rate, Conv-n and Conv-c
   https://arxiv.org/src/2210.07014 -/
namespace BioProblems.Statements.NecroticLimitMass
noncomputable section

def growth (c d : ℝ) := 4*c-d
theorem nonvacuous : (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1 ∧ 2 < growth (9/10) 1 := by
 norm_num [growth]

end
end BioProblems.Statements.NecroticLimitMass
