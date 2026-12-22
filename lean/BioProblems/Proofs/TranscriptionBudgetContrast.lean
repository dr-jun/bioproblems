import BioProblems.Statements.TranscriptionBudgetContrast
open BioProblems.Statements.TranscriptionBudgetContrast

namespace BioProblems.Proofs.TranscriptionBudgetContrast

/- PMC13713664 · Methods Eqs. (1)–(8), TCI, BCI, CAP, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13713664/ -/
theorem solution_transfer (p q e f k u v : ℝ) (h : u < v) :
    mix u (cost e p k) (cost f q k) < mix v (cost e p k) (cost f q k) ↔
    46*(e-f) < 2.17*k*(q-p) := by
  have eq : mix v (cost e p k) (cost f q k) - mix u (cost e p k) (cost f q k) =
      (v-u)*(2.17*k*(q-p) - 46*(e-f)) := by unfold mix cost; ring
  rw [← sub_pos, eq, mul_pos_iff_of_pos_left (sub_pos.mpr h), sub_pos]

theorem solution_equal_totals :
    (1:ℝ)+3 = 3+1 ∧ (1:ℝ)+2 = 1+2 ∧
    ((1:ℝ)*1+3*2) ≠ (3*1+1*2) := by norm_num

theorem solution_normalization (t z D : ℝ) (ht : 0 < t) (hz : 0 < z) (hd : 0 < D) :
    t*z/(t*z) = 1 ∧ (t*z/D)/(t*z) = 1/D := by
  constructor <;> field_simp

theorem solution_equalization (p q x y : ℝ) :
    (x+y)/2*p+(x+y)/2*q - (x*p+y*q) = (x-y)*(q-p)/2 := by ring

theorem solution_inverse_total (a b t z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hz : 0 < z) :
    (t*z/b)/(t*z) < (t*z/a)/(t*z) ↔ a < b := by
  rw [(solution_normalization t z b ht hz hb).2, (solution_normalization t z a ht hz ha).2,
    one_div_lt_one_div hb ha]

end BioProblems.Proofs.TranscriptionBudgetContrast
