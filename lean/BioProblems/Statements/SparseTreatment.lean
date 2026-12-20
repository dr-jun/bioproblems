import Mathlib

/- CP, ss1–ss5, F1–F4, A1–A6, gT, varin1–2, u1sparsity–u2sparsity, generalbound1–2 and spatial/full sparsity.
   https://arxiv.org/src/2005.02784 -/
namespace BioProblems.Statements.SparseTreatment
noncomputable section

def zeroTest (k ν G : ℝ) := ∀ r : ℝ, 0 < r → 0 ≤ ν*r^2/2+(k-G)*r
theorem nonvacuous : zeroTest 1 2 1 ∧ ¬zeroTest 1 2 2 := by
  constructor
  · intro r _
    nlinarith [sq_nonneg r]
  · intro h
    specialize h (1/2) (by norm_num)
    norm_num at h

end
end BioProblems.Statements.SparseTreatment
