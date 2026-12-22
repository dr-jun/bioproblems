import BioProblems.Statements.EmbryoSignalSharing
open BioProblems.Statements.EmbryoSignalSharing

namespace BioProblems.Proofs.EmbryoSignalSharing

/- PMC7971879 · Eqs. (1)–(9), S1 Text Eqs. (7)–(12), Table S2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7971879/ -/
theorem solution_send {ι : Type} [Fintype ι] (w : ι → ι → ℝ) (s : ι → ℝ)
    (h : ∀ j, ∑ i, w i j = 1) :
    (∑ i, ∑ j, w i j*s j) = ∑ j, s j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h, one_mul]

theorem solution_isolates {ι : Type} [Fintype ι] (w : ι → ι → ℝ) (s : ι → ℝ)
    (d : ι → ℝ) (h : ∀ j, ∑ i, w i j = d j) :
    (∑ i, ∑ j, (w i j/d j)*s j) = ∑ j, if d j = 0 then 0 else s j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_div, h]
  by_cases hd : d j = 0 <;> simp [hd]

theorem solution_gate (k x y : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gate k x < gate k y ↔ x < y := by
  unfold gate
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ hk).mp
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hk]

theorem solution_no_uniformity (f : ℝ) (hf : 0 < f) :
    f/2 + (f+f) + f/2 = 3*f ∧ f/2 < f+f := by constructor <;> linarith

theorem solution_half (x k : ℝ) (hx : 0 < x) (hk : 0 < k) :
    gate k x = 1/2 ↔ x=k := by
  unfold gate
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.EmbryoSignalSharing
