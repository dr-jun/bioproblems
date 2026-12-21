import BioProblems.Statements.LiverInhibitorGates
open BioProblems.Statements.LiverInhibitorGates

namespace BioProblems.Proofs.LiverInhibitorGates

/- PMC5080650 · Methods and results, Figs. 4–5, Supplementary PSP4-5-544-s006 panels a,b gates 1–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5080650/ -/
theorem solution_inverse (g k x t : ℝ) (hk : 0 < k) (hx : 0 ≤ x)
    (ht : t < g*(1+k)) :
    gain g k x ≤ t ↔ x ≤ t*k/(g*(1+k)-t) := by
  unfold gain
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem solution_range (g k x : ℝ) (hg : 0 ≤ g) (hk : 0 < k) (hx : 0 ≤ x) (h : x ≤ 1) :
    0 ≤ gain g k x ∧ gain g k x ≤ g := by
  unfold gain
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hg hk.le) (sub_nonneg.mpr h)]

theorem solution_gate (a b c t : ℝ) :
    gate a b c ≤ t ↔ (a ≤ t ∨ b ≤ t) ∧ c ≤ t := by
  simp only [gate, max_le_iff, min_le_iff]

theorem solution_ensemble {ι : Type} [Fintype ι] (a b : ι → ℝ) (q : ℝ)
    (h : ∀ i, a i ≤ q * b i) : (∑ i, a i) ≤ q * ∑ i, b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem solution_noncommutation :
    (gate 0 1 0 + gate 1 0 0)/2 < gate (1/2) (1/2) 0 := by
  norm_num [gate, min_def, max_def]

end BioProblems.Proofs.LiverInhibitorGates
