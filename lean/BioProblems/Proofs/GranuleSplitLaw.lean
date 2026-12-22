import BioProblems.Statements.GranuleSplitLaw
open BioProblems.Statements.GranuleSplitLaw

namespace BioProblems.Proofs.GranuleSplitLaw

/- PMC7867409 · Fig. 6E, binomial model and Formula A · https://pmc.ncbi.nlm.nih.gov/articles/PMC7867409/ -/
theorem solution_marginal (r : ℝ) : stepMean r (1/2) = 1/2 := by unfold stepMean; ring
theorem solution_conditional (r x : ℝ) (n : ℕ) :
    conditional r x n = 1/2 + r^n*(x-1/2) := by
  induction n with
  | zero => simp [conditional]
  | succ n ih => rw [conditional, ih, pow_succ]; unfold stepMean; ring
theorem solution_correlation (r : ℝ) (n : ℕ) : lagCorr r n = r^n := by
  unfold lagCorr
  rw [solution_conditional]
  ring
theorem solution_pairwise_counterexample :
    lagCorr (1/2) 1 = 1/2 ∧ lagCorr (1/2) 2 = 1/4 ∧ lagCorr (1/2) 2 ≠ 1/2 := by
  norm_num [solution_correlation]
theorem solution_pairwise_iff (r : ℝ) :
    (∀ n : ℕ, 0 < n → lagCorr r n = r) ↔ r = 0 ∨ r = 1 := by
  constructor
  · intro h
    have h2 := h 2 (by decide)
    rw [solution_correlation] at h2
    have hz : r*(r-1)=0 := by nlinarith
    simpa [sub_eq_zero] using mul_eq_zero.mp hz
  · rintro (rfl | rfl) n hn
    · rw [solution_correlation, zero_pow hn.ne']
    · rw [solution_correlation, one_pow]
theorem solution_pgf_mass (r : ℝ) (n : ℕ) :
    (pg r 1 n).1 + (pg r 1 n).2 = 1 := by
  induction n with
  | zero => norm_num [pg]
  | succ n ih =>
    rw [pg]
    dsimp only
    linear_combination ih
theorem solution_independent_pgf (z : ℝ) (n : ℕ) :
    (pg 0 z n).1 + (pg 0 z n).2 = ((1+z)/2)^(n+1) := by
  induction n with
  | zero => simp only [pg]; ring
  | succ n ih =>
    rw [pg, pow_succ _ (n+1), ← ih]
    dsimp only
    ring
theorem solution_boundaries (k : ℕ) : (5*k < 2*90 ∨ 5*k > 3*90) ↔ k ≤ 35 ∨ 55 ≤ k := by omega

theorem solution_inverse_bracket :
    5*tailNumerator 27447458 1000000000 < 2^37*1000000000^36 ∧
    2^37*1000000000^36 < 5*tailNumerator 27447459 1000000000 := by decide +kernel
theorem solution_published_grid_check :
    2^37*200^36 < 5*tailNumerator 7 200 ∧
    20569*(2^37*25^36) < 100000*tailNumerator 1 25 ∧
    100000*tailNumerator 1 25 < 20570*(2^37*25^36) := by decide +kernel

end BioProblems.Proofs.GranuleSplitLaw
