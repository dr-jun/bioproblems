import BioProblems.Statements.EstrogenBalanceGeometry
open BioProblems.Statements.EstrogenBalanceGeometry

namespace BioProblems.Proofs.EstrogenBalanceGeometry

/- PMC3573949 · Equilibrium constants and Eqs. 1–24, Figs. 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3573949/ -/
theorem solution_readout {v d₁ d₂ k r p : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hr : v-d₁*r=0) (hp : k*r-d₂*p=0) : p = level v d₁ d₂ k := by
  unfold level
  rw [sub_eq_zero.mp hr]
  field_simp
  linear_combination -hp

theorem solution_positive_form {ι κ : Type} [Fintype ι] [Fintype κ] (w t : ι → ℝ)
    (c l : κ → ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ j, 0 ≤ c j)
    (h : ∃ i, t i ≠ 0) :
    0 < (∑ i, w i*(t i)^2) + ∑ j, c j*(l j)^2 := by
  obtain ⟨i,hi⟩ := h
  refine add_pos_of_pos_of_nonneg (Finset.sum_pos' ?_ ?_) ?_
  · intro j _
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hc j) (sq_nonneg _)

theorem solution_crossing (loss activation : ℝ) :
    0 < activation-loss ↔ loss < activation := sub_pos

theorem solution_peak_test {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h : f a < f b) (g : f c < f b) : ¬Monotone f ∧ ¬Antitone f :=
  ⟨fun m => g.not_ge (m hbc.le),fun m => h.not_ge (m hab.le)⟩

theorem solution_bound {e i d : ℝ} (he : 0 < e) (hi : 0 ≤ i) (hd : 0 ≤ d)
    (hi1 : e^2*i ≤ 1) (hd1 : e^2*d ≤ 1) :
    e^2*i*(1+i)*d ≤ (1+1/e^2)/e^2 := by
  have hp : i ≤ 1/e^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ = i*(1+i)*(e^2*d) := by ring
    _ ≤ 1/e^2*(1+1/e^2)*1 := by gcongr
    _ = _ := by ring

end BioProblems.Proofs.EstrogenBalanceGeometry
