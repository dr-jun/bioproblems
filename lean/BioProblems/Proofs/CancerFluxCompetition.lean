import BioProblems.Statements.CancerFluxCompetition

noncomputable section
namespace BioProblems.Proofs.CancerFluxCompetition
open BioProblems.Statements.CancerFluxCompetition

theorem solution_growth_weight {a b x u y v : ℝ} (h : a < b)
    (ha : objective a u v ≤ objective a x y)
    (hb : objective b x y ≤ objective b u v) :
    x ≤ u := by
  unfold objective at *
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

theorem solution_feasible_enlargement {S T : Set (ℝ × ℝ)} (h : S ⊆ T)
    (a : ℝ) {x y : ℝ × ℝ} (hx : x ∈ S)
    (hy : ∀ u ∈ T, objective a u.1 u.2 ≤ objective a y.1 y.2) :
    objective a x.1 x.2 ≤ objective a y.1 y.2 := hy x (h hx)

theorem solution_selection_gap :
    objective 2 1 0 < objective 2 0 3 ∧ (0:ℝ) < 1 ∧
    objective 3 1 0 = objective 3 0 3 := by norm_num [objective]

theorem solution_switch {x u : ℝ} (h : u < x) (a y v : ℝ) :
    objective a u v ≤ objective a x y ↔ (v-y)/(x-u) ≤ a := by
  unfold objective
  rw [div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro he <;> linarith

end BioProblems.Proofs.CancerFluxCompetition
