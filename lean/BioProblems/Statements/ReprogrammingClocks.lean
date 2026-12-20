import Mathlib

/- Methods and Model eq:one, Deterministic Hypothesis and Stochastic Hypothesis.
   https://arxiv.org/src/1409.2205 -/
namespace BioProblems.Statements.ReprogrammingClocks
noncomputable section

def drive (b x r t : ℝ) := b+(x-b)*Real.exp (-r*t)
theorem nonvacuous : drive 1 3 2 0 = 3 ∧ (0:ℝ)<2 := by norm_num [drive]

end
end BioProblems.Statements.ReprogrammingClocks
