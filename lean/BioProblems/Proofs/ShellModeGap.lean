import BioProblems.Statements.ShellModeGap
open BioProblems.Statements.ShellModeGap

namespace BioProblems.Proofs.ShellModeGap

/- 2111.12820 · Isotropic state on a sphere, qₙ and stability inequality, Discussion · https://arxiv.org/src/2111.12820 -/
theorem solution_minimum (R l : ℝ) (n : ℕ) (h : 2 ≤ n) :
    modeGap R l 2 ≤ modeGap R l n := by
  have he : (2:ℝ) ≤ n := by exact_mod_cast h
  norm_num [modeGap]
  nlinarith
theorem solution_weak (R l : ℝ) (hr : 0 < R) (hl : 0 < l) :
    (∀ n : ℕ, 2 ≤ n → 0 ≤ modeGap R l n) ↔ 1/2 ≤ l/R := by
  rw [show (∀ n : ℕ, 2 ≤ n → 0 ≤ modeGap R l n) ↔ 0 ≤ modeGap R l 2 from
    ⟨fun h => h 2 le_rfl,fun h n g => h.trans (solution_minimum _ _ n g)⟩]
  unfold modeGap
  rw [sub_nonneg,div_le_iff₀ (by positivity),le_div_iff₀ hr]
  norm_num
  constructor <;> intro h <;> nlinarith
theorem solution_strict (R l : ℝ) (hr : 0 < R) (hl : 0 < l) :
    (∀ n : ℕ, 2 ≤ n → 0 < modeGap R l n) ↔ 1/2 < l/R := by
  rw [show (∀ n : ℕ, 2 ≤ n → 0 < modeGap R l n) ↔ 0 < modeGap R l 2 from
    ⟨fun h => h 2 le_rfl,fun h n g => lt_of_lt_of_le h (solution_minimum _ _ n g)⟩]
  unfold modeGap
  rw [sub_pos,div_lt_iff₀ (by positivity),lt_div_iff₀ hr]
  norm_num
  constructor <;> intro h <;> nlinarith
theorem solution_boundary : (∀ n : ℕ, 2 ≤ n → 0 ≤ modeGap 2 1 n) ∧
    ¬(1/2 : ℝ) < 1/2 ∧ modeGap 2 1 2=0 := by
  rw [solution_weak 2 1 (by norm_num) (by norm_num)]
  norm_num [modeGap]

end BioProblems.Proofs.ShellModeGap
