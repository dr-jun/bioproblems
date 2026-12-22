import BioProblems.Statements.CiprofolGrid
open BioProblems.Statements.CiprofolGrid

namespace BioProblems.Proofs.CiprofolGrid

/- PMC13330203 · Dose allocation, Statistical analysis, Fig. 2 and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13330203/ -/
theorem solution_trial : scan 16 trial = (7,231) ∧ trial.length = 32 := by decide

theorem solution_grid (k : ℤ) :
    ¬ (3965 * 560 ≤ (2*k+7)*10000 ∧ (2*k+7)*10000 ≤ 3975*560) := by omega

theorem solution_any_seven (a b c d e f g : ℤ) :
    let s := 2*a+1+(2*b+1)+(2*c+1)+(2*d+1)+(2*e+1)+(2*f+1)+(2*g+1)
    ¬ (3965*560 ≤ s*10000 ∧ s*10000 ≤ 3975*560) := by
  dsimp
  omega

theorem solution_value : (231:ℚ)/(80*7) = 33/80 ∧ (33:ℚ)/80 ≠ 397/1000 := by norm_num

theorem solution_logit (a b d t : ℝ) (h : 0 < b) :
    a + b * (40*d - 16) = t ↔ d = (16+(t-a)/b)/40 := by
  rw [eq_div_iff (by norm_num : (40:ℝ) ≠ 0), ← sub_eq_iff_eq_add', eq_div_iff h.ne']
  constructor <;> intro h1 <;> linarith

end BioProblems.Proofs.CiprofolGrid
