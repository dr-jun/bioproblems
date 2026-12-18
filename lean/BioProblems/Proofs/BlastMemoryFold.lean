import BioProblems.Statements.BlastMemoryFold

open BioProblems.Statements.BlastMemoryFold

/- BEAM equations, foldbif, Appendix B, relapse and immune persistence sections
   https://arxiv.org/src/2608.17955 -/
namespace BioProblems.Proofs.BlastMemoryFold
noncomputable section

theorem solution_physical (H d b : ℝ) (hd : 0 < d) (hh : 0 < H) (hb : 0 < b)
 (h : eqn H d b = 0) : b < H := by
 unfold eqn at h
 nlinarith [mul_pos hd (add_pos hh hb)]

theorem solution_branch (H d b : ℝ) (h : eqn H d b = 0) :
 gap H b = (H+b)*(H-d-2*b) := by
 unfold gap
 unfold eqn at h
 linarith

theorem solution_discriminant (H d b : ℝ) (h : eqn H d b = 0) :
 (2*b-H+d)^2 = H^2-6*H*d+d^2 := by
 unfold eqn at h
 linarith

theorem solution_false_converse : (0:ℝ) < (1/2)^2-6*(1/2)*4+4^2 ∧
 (∀ b : ℝ, 0 < b → 0 < eqn (1/2) 4 b) := by
 constructor
 · norm_num
 · intro b hb
   unfold eqn
   nlinarith [sq_nonneg b]

end
end BioProblems.Proofs.BlastMemoryFold
