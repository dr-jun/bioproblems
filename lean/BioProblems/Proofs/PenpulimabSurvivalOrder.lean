import BioProblems.Statements.PenpulimabSurvivalOrder
open BioProblems.Statements.PenpulimabSurvivalOrder

namespace BioProblems.Proofs.PenpulimabSurvivalOrder

/- PMC11883829 · Model structure, Tables 1–3, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11883829/ -/
theorem solution_state (p o : ℝ) :
    0 ≤ survival o-survival p ↔ o ≤ p := by
  rw [sub_nonneg]
  unfold survival
  rw [Real.exp_le_exp, neg_le_neg_iff]

theorem solution_power_counter :
    (681 : ℕ)^100 > 252^100 * 100^21 ∧ (681 : ℕ)^100 < 252^100 * 120^21 := by
  norm_num

theorem solution_projection (o p : ℝ) (ho : 0 ≤ o) (hu : o ≤ 1) (hp : 0 ≤ p) :
    0 ≤ min p o ∧ 0 ≤ o-min p o ∧ 0 ≤ 1-o ∧
    min p o+(o-min p o)+(1-o) = 1 ∧ (p ≤ o → min p o = p) := by
  exact ⟨le_min hp ho,sub_nonneg.mpr (min_le_right _ _),sub_nonneg.mpr hu,by ring,min_eq_left⟩

theorem solution_budget (q c : ℝ) (hq : 0.42 ≤ q) (hc : c ≤ 3717.73) :
    12264.11 ≤ net q c := by unfold net; linarith

theorem solution_price (n x : ℝ) (hn : 0 ≤ n) (hx : x ≤ 1008)
    (h : 504*n < net 0.43 3717.72) : 0 < net 0.43 (3717.72+(x-504)*n) := by
  unfold net at *
  nlinarith

theorem solution_feasible_lower (q c : ℝ) (hc : c ≤ 3717.73)
    (hq : 0.42 ≤ q) (δ : ℝ) (hd : δ ≤ 0.32) :
    0 < net (q-δ) c := by unfold net; linarith

end BioProblems.Proofs.PenpulimabSurvivalOrder
