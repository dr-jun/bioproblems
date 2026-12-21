import BioProblems.Statements.PhaseChainGrowth
open BioProblems.Statements.PhaseChainGrowth

namespace BioProblems.Proofs.PhaseChainGrowth

/- PMC10257663, Fig. 1 and Methods Eqs. 1–12, 28-step chain · https://doi.org/10.1038/s41467-023-39122-z -/
theorem solution_phase_sign : growth 1 1 0 2 < 0 ∧ 0 < growth 1 1 0 0 := by
  norm_num [growth]

theorem solution_cycle_threshold (a b c d : ℝ) (ha : 0 < a+c) (hb : 0 < b+d) :
    1 < 2*(a/(a+c))*(b/(b+d)) ↔ 0 < growth a b c d := by
  unfold growth
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_balance (x y a b c d : ℝ) :
    2*b*y-(a+c)*x+(a*x-(b+d)*y) = b*y-c*x-d*y := by ring

theorem solution_chain (n : ℕ) (x d r : ℕ → ℝ) (h : 0 < n)
    (u : ℕ → ℝ) (f : ∀ i, u (i+1) = r i*x i) (g : u 0 = 2*u n) :
    (∑ i ∈ Finset.range n, (u i-(r i+d i)*x i)) =
    r (n-1)*x (n-1) - ∑ i ∈ Finset.range n, d i*x i := by
  have k : u n = r (n-1)*x (n-1) := by
    simpa [Nat.sub_add_cancel h] using f (n-1)
  calc
    _ = ∑ i ∈ Finset.range n, ((u i-u (i+1))-d i*x i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [f]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_range_sub', g, ← k]; ring

end BioProblems.Proofs.PhaseChainGrowth
