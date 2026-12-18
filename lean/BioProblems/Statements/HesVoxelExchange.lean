import Mathlib

namespace BioProblems.Statements.HesVoxelExchange

noncomputable section

/- PMC3565746 · 10.1098/rsif.2012.0988
   §2, Eqs. (2.1)–(2.2), Fig. 2. -/
-- Isolate the bidirectional diffusion jump of a single species in two
-- neighbouring voxels. k is occupancy of the second, n the conserved total.
def mass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k) * (n.choose k : ℝ)
def balanced (n : ℕ) (a b : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ k < n, w k * ((n-k : ℕ) : ℝ) * a = w (k+1) * (k+1 : ℝ) * b

theorem nonvacuous : mass 2 (1/3) 1 = 4/9 ∧ mass 2 (1/3) 2 = 1/9 := by
  norm_num [mass, Nat.choose]

end

end BioProblems.Statements.HesVoxelExchange
