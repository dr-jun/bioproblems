import BioProblems.Statements.MammaryBudNeutralDrift
open BioProblems.Statements.MammaryBudNeutralDrift

namespace BioProblems.Proofs.MammaryBudNeutralDrift

/- PMC6097610 · Long-term equipotency due to MaSC mixing, Figs. 1, 4–5 and Extended Data Figs. 2c, 6, 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6097610/ -/
theorem solution_extinction (q z : ℝ) :
    offspring q z = z ↔ z = 1 ∨ (1-q)*z = q := by
  rw [← sub_eq_zero, show offspring q z - z = (z-1)*((1-q)*z-q) by unfold offspring; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem solution_critical (q z : ℝ) (hq : 1/2 ≤ q) (h : q ≤ 1) (hz : z ≤ 1)
    (hf : offspring q z = z) : z = 1 := by
  rcases (solution_extinction q z).mp hf with rfl|H
  · rfl
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]

/-- Exchangeable sampling at any depth of a finite tree with a positive output. -/
theorem solution_equal_contribution {ι : Type} [Fintype ι] (p : ι → ℝ) (i : ι)
    (hs : ∀ j, p j = p i) (hm : ∑ j, p j = 1) :
    p i = 1 / (Fintype.card ι : ℝ) := by
  have h : (Fintype.card ι : ℝ) * p i = 1 := by
    simpa [hs, nsmul_eq_mul] using hm
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by intro h0; simp [h0] at h
  exact (eq_div_iff hc).mpr (by rw [mul_comm]; exact h)

theorem solution_mixing {ι : Type} [Fintype ι] (w a b : ι → ℝ)
    (h : ∀ j, (a j+b j)/2 = w j) :
    ((∑ j, a j) + (∑ j, b j))/2 = ∑ j, w j := by
  simp_rw [← h]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

theorem solution_survivor_size (p n m : ℝ) (hp : 0 < p) (hn : 0 < n)
    (h : p*m = 1/n) : m = 1/(p*n) := by
  field_simp at h ⊢
  nlinarith

theorem solution_inductive_mass (p : ℕ → ℝ) (n : ℝ) (h0 : p 0 = 1/n)
    (h : ∀ k, p (k+1) = p k) (j : ℕ) : p j = 1/n := by
  induction j with
  | zero => exact h0
  | succ k ih => exact (h k).trans ih

end BioProblems.Proofs.MammaryBudNeutralDrift
