import Mathlib

/- seqn1–seqn6, dich, thm:pos, thm:vanish, thm:periodic, thm:persist
   https://arxiv.org/src/2606.11501 -/
namespace BioProblems.Statements.DiskRobinCycle
noncomputable section

def coeff (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1))
def robin (a r h : ℝ) := a*h/(a+r*h)
theorem nonvacuous : coeff 0 = 1/2 ∧ robin 1 2 (1/2) = 1/4 := by norm_num [coeff,robin]

end
end BioProblems.Statements.DiskRobinCycle
