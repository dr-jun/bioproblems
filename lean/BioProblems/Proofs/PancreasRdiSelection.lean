import BioProblems.Statements.PancreasRdiSelection
open BioProblems.Statements.PancreasRdiSelection

namespace BioProblems.Proofs.PancreasRdiSelection

/- PMC9372206 · Treatment regimen, Baseline characteristics and grouping, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9372206/ -/
theorem solution_threshold (x t r : ℝ) (ht : 0 < t) (hr : 0 < r) :
    0.684 ≤ rdi x t r ↔ 171*t*r ≤ 250*x := by
  unfold rdi
  rw [le_div_iff₀ hr, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

theorem solution_updates (x t y u r : ℝ) (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) :
    rdi (x+y) (t+u) r = (t*rdi x t r+u*rdi y u r)/(t+u) ∧
    (rdi x t r ≤ rdi (x+y) (t+u) r ↔ x*u ≤ y*t) := by
  unfold rdi
  constructor
  · field_simp
  · rw [div_le_div_iff_of_pos_right hr, div_le_div_iff₀ ht (by positivity)]
    constructor <;> intro h <;> linarith

theorem solution_flip : rdi 520 31 (520/21) < 0.684 ∧ 0.684 ≤ rdi 520 30 (520/21) := by
  norm_num [rdi]

end BioProblems.Proofs.PancreasRdiSelection
