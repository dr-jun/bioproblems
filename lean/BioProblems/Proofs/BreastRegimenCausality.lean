import BioProblems.Statements.BreastRegimenCausality
open BioProblems.Statements.BreastRegimenCausality

namespace BioProblems.Proofs.BreastRegimenCausality

/- PMC12102339, equations (2)–(3), (9)–(16), Figs. 5–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12102339/ -/
theorem solution_pre_delivery (c β lag : ℝ) (h : lag < 0) :
    printed c β lag = c ∧ causal c β lag = 0 := by simp [printed,causal,h]
theorem solution_post_delivery (c β lag : ℝ) (h : 0 ≤ lag) :
    printed c β lag = causal c β lag := by simp [printed,causal,not_lt.mpr h]
theorem solution_delivery (c β : ℝ) : causal c β 0 = c := by simp [causal]
theorem solution_printed_peak {ι : Type} [Fintype ι] (c β τ : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ β i) (t : ℝ) :
    ∑ i, printed (c i) (β i) (t-τ i) ≤ ∑ i, c i := by
  apply Finset.sum_le_sum
  intro i _
  unfold printed
  apply mul_le_of_le_one_right (hc i)
  rw [Real.exp_le_one_iff]
  split
  · simp
  · rename_i h
    rw [mul_one]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb i)) (le_of_not_gt h)
theorem solution_before_first {ι : Type} [Fintype ι] (c β τ : ι → ℝ)
    (t : ℝ) (h : ∀ i, t ≤ τ i) :
    ∑ i, printed (c i) (β i) (t-τ i) = ∑ i, c i := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (h i).eq_or_lt with he|hl
  · simp [printed,he]
  · exact (solution_pre_delivery _ _ _ (sub_neg.mpr hl)).1
theorem solution_objective (r peak : ℝ) (h : r+peak ≤ 2) (hp : 1 ≤ peak) :
    r ≤ 1 ∧ (r=1 → peak=1) := by
  exact ⟨by linarith, fun he => by linarith⟩
theorem solution_compensation :
    (11:ℝ)/10 + 4/5 < 2 ∧ (1:ℝ) < 11/10 := by norm_num

theorem solution_two_pulse_peak (q : ℝ) (h : 0 < q) (h' : q < 1) :
    max (1:ℝ) (q+1) < 2 ∧ max (1:ℝ) (q+1) = q+1 := by
  rw [max_eq_right (by linarith : 1 ≤ q+1)]
  exact ⟨by linarith, rfl⟩

end BioProblems.Proofs.BreastRegimenCausality
