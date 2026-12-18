import Mathlib

/- ce1–ce5, set, obj, exi, exi-oc, adj, os, thm:os
   https://arxiv.org/src/2410.14114 -/
namespace BioProblems.Statements.SlabInhibitor
noncomputable section

def clip (M x : ℝ) := min M (max 0 x)
def cost (B L x : ℝ) := B*x^2-L*x

theorem nonvacuous : clip 1 (-1) = 0 ∧ clip 1 (1/2) = 1/2 ∧ clip 1 2 = 1 := by
  norm_num [clip]

end
end BioProblems.Statements.SlabInhibitor
