import Mathlib

/- (1.1)–(1.9), Theorem 1.1, (2.23), Lemmas 6.2–6.4 and §7
   https://arxiv.org/src/0712.2484 -/
namespace BioProblems.Statements.QuiescenceTransportDecay
noncomputable section

def allowance (C a : ℝ) := C * Real.exp (-a)
theorem nonvacuous : allowance 1 0 = 1 := by simp [allowance]

end
end BioProblems.Statements.QuiescenceTransportDecay
