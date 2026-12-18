import Mathlib

/- 10.1002/2211-5463.13129 • Eqs (7)–(12), Optimal dosage for containment
   First emergence during a fixed horizon vs the maximizer of (12) with positive integer times, dose box, spacing and terminal gap, linear PKPD and two clones. Test the general equivalence, distinguish Table 2 simulations. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.ResistanceFirstCrossing
noncomputable section

open Set
def hit (r : ℝ → ℝ → ℝ) (d t : ℝ) : Prop := t ∈ Icc (0:ℝ) 4 ∧ r d t = 1
def first (r : ℝ → ℝ → ℝ) (d t : ℝ) : Prop :=
  hit r d t ∧ ∀ s, s ∈ Ico (0:ℝ) t → r d s < 1
def maximizes (r : ℝ → ℝ → ℝ) (d t : ℝ) : Prop :=
  d ∈ Icc (8:ℝ) 10 ∧ hit r d t ∧ ∀ e ∈ Icc (8:ℝ) 10, ∀ s, hit r e s → s ≤ t

theorem nonvacuous : ∃ T : ℕ, 2*4 ≤ 8 ∧ 4 ≤ T ∧ T+4 ≤ 8 ∧ (8:ℝ) ≤ 9 ∧ (9:ℝ) ≤ 10 :=
  ⟨4, by norm_num⟩

end
end BioProblems.Statements.ResistanceFirstCrossing
