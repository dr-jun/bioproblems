import BioProblems.Statements.RegimenPeakOrdering

open BioProblems.Statements.RegimenPeakOrdering

/- Sections 2–3, logitmodel, bayesian_hierarchical, dose-regimen toxicity model and final selection
   https://arxiv.org/src/2011.11480 -/
namespace BioProblems.Proofs.RegimenPeakOrdering
noncomputable section

theorem solution_first (z a b : ℝ) : hit z a b ↔ z ≤ a ∨ (a < z ∧ z ≤ b) := by
  unfold hit
  rw [le_max_iff]
  grind
theorem solution_logistic (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    score x ≤ score y ↔ x ≤ y := by
  unfold score
  rw [div_le_div_iff₀ (by linarith : 0<1+x) (by linarith : 0<1+y)]
  constructor <;> intro h <;> nlinarith
theorem solution_ties (x y t : ℝ) :
    loss x t ≤ loss y t ↔ (x-y)*(x+y-2*t) ≤ 0 := by
  unfold loss
  constructor <;> intro h <;> nlinarith
theorem solution_panel {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (t : ℝ) :
    ∃ i, ∀ j, (p i-p j)*(p i+p j-2*t) ≤ 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => loss (p j) t) Finset.univ_nonempty
  exact ⟨i,fun j => (solution_ties _ _ _).mp (hi j (Finset.mem_univ j))⟩
theorem solution_margin (x y a b t e : ℝ) (h : |x-a| ≤ e) (k : |y-b| ≤ e)
    (g : |a-t| + 2*e < |b-t|) : |x-t| < |y-t| := by
  have h₁ := abs_sub_le x a t
  have h₂ := abs_sub_le b y t
  rw [abs_sub_comm b y] at h₂
  linarith
theorem solution_crossing : (score 1 + score 9)/2 < score 4 ∧
    (score (1/100) + score (9/100))/2 > score (4/100) := by norm_num [score]

end
end BioProblems.Proofs.RegimenPeakOrdering
