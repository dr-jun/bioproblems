import BioProblems.Statements.BorneolPermeationSwitch
open BioProblems.Statements.BorneolPermeationSwitch

namespace BioProblems.Proofs.BorneolPermeationSwitch

/- PMC5000745, Table 1, Eqs 1–5, Figs 7–10 · https://doi.org/10.3390/ijms17081349 -/
theorem solution_sample (x y s : ℝ) :
    amount y (s+x)-amount x s=10*y-9*x := by unfold amount;ring
theorem solution_inverse (x s q : ℝ) :
    amount x s=q ↔ x=(q-s)/10 := by unfold amount;constructor <;> intro h <;> linarith
theorem solution_interpolation (x : ℝ) :
    7005+(16125-7005)*(x-54)/19=9571 ↔ x=54+19*(9571-7005)/9120 := by
  constructor <;> intro h <;> linarith
theorem solution_sign (x y c : ℝ) (hc : 0<c) (hy : 0<y) :
    1 < (x/c)/(y/c) ↔ y<x := by
  rw [lt_div_iff₀ (by positivity),one_mul,div_lt_div_iff_of_pos_right hc]

theorem solution_printed_counter :
    (0.054:ℝ)<0.09 ∧ (0.8737:ℝ)<0.9571 := by norm_num
theorem solution_observed_threshold (x j : ℝ)
    (h : (x=0.09 ∧ j=0.8737) ∨ (x=0.31 ∧ j=0.7464) ∨
         (x=0.54 ∧ j=0.7005) ∨ (x=0.73 ∧ j=1.6125) ∨ (x=1.02 ∧ j=1.7064)) :
    0.9571<j ↔ 0.54<x := by
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num

end BioProblems.Proofs.BorneolPermeationSwitch
