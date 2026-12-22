import BioProblems.Statements.SomaticOrderBounds

noncomputable section
namespace BioProblems.Proofs.SomaticOrderBounds
open BioProblems.Statements.SomaticOrderBounds

theorem solution_sharp_bounds {p q r : ℝ} (h : coupling p q r) :
    max (1-q) p ≤ weakOrder q r ∧ weakOrder q r ≤ min 1 (1-q+p) := by
  unfold coupling at h
  unfold weakOrder
  rw [max_le_iff,le_min_iff]
  constructor <;> constructor <;> linarith

theorem solution_lower {p q : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : 0 ≤ q) (hv : q ≤ 1) :
    coupling p q (max 0 (p+q-1)) ∧ weakOrder q (max 0 (p+q-1)) = max (1-q) p := by
  unfold coupling weakOrder
  rcases le_total 0 (p+q-1) with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : 1-q ≤ p)]
    exact ⟨⟨h,by linarith,by linarith,le_rfl⟩,by ring⟩
  · rw [max_eq_left h,max_eq_left (by linarith : p ≤ 1-q)]
    exact ⟨⟨le_rfl,hp,hq,h⟩,by ring⟩

theorem solution_upper {p q : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : 0 ≤ q) (hv : q ≤ 1) :
    coupling p q (min p q) ∧ weakOrder q (min p q) = min 1 (1-q+p) := by
  unfold coupling weakOrder
  rcases le_total p q with h|h
  · rw [min_eq_left h,min_eq_right (by linarith : 1-q+p ≤ 1)]
    exact ⟨⟨hp,le_rfl,h,by linarith⟩,rfl⟩
  · rw [min_eq_right h,min_eq_left (by linarith : 1 ≤ 1-q+p)]
    exact ⟨⟨hq,h,le_rfl,by linarith⟩,by ring⟩

theorem solution_independence (p q : ℝ) : weakOrder q (p*q)=1-(1-p)*q := by
  unfold weakOrder
  ring

theorem solution_same_marginals :
    coupling (1/2) (1/2) 0 ∧ coupling (1/2) (1/2) (1/2) ∧
    weakOrder (1/2) 0 = 1/2 ∧ weakOrder (1/2) (1/2) = 1 := by
  norm_num [coupling,weakOrder]

/-- A two-point distribution supported inside the stated 0.01 to 1 grid. -/
def gridMass (u z : ℝ) := if z = 0 then u else if z = 0.99 then 1-u else 0

theorem solution_printed_index :
    gridMass (3/4) 1 = 0 ∧ gridMass (3/4) 0 + gridMass (3/4) 0.99 = 1 := by
  norm_num [gridMass]

theorem solution_correct_sum (u : ℝ) :
    gridMass u 0 + gridMass u 0.99 = 1 ∧ gridMass u (-0.99) = 0 := by
  norm_num [gridMass]

theorem solution_likelihood_not_mass :
    (max (1/4:ℝ) (1/4)) / max (1/2) (max (1/4) (1/4)) = 1/2 ∧
    ((1/4:ℝ)+1/4) / (1/2+1/4+1/4) = 1/2 ∧
    max (1/5:ℝ) (3/10) / max (1/2) (max (1/5) (3/10)) ≠
      (1/5+3/10)/(1/2+1/5+3/10) := by norm_num

end BioProblems.Proofs.SomaticOrderBounds
