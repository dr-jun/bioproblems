import BioProblems.Statements.PoseidonPerspective
open BioProblems.Statements.PoseidonPerspective

namespace BioProblems.Proofs.PoseidonPerspective

/- PMC11194367 · Methods ICER, Results, Supplement eTables 2–4 (DataSheet1.PDF SHA256 b282ae0db88ec1d1aa19bdcfdef144ff046043798837be85b9e1927d8e87a39b) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11194367/ -/
theorem solution_decision (c q w : ℝ) (h : 0 < q) :
    c/q < w ↔ wins c q w := div_lt_iff₀ h

theorem solution_zero (c w : ℝ) : wins c 0 w ↔ c < 0 := by simp [wins]

theorem solution_bridge (a b p q w : ℝ) :
    wins a p w ∧ ¬ wins b q w → wins (a-b) (p-q) w := by
  unfold wins; rintro ⟨ha,hb⟩; push Not at hb; linarith

theorem solution_squamous (c q : ℝ) (hc : 38745 ≤ c) (hq : q ≤ 0.005) :
    ¬ wins c q 100000 := by unfold wins; linarith

theorem solution_signed (c q : ℝ) (hc : c ≤ -1) (hq : 0 ≤ q) : wins c q 100000 := by
  unfold wins; linarith

theorem solution_social_bound (c q : ℝ) (hc : c ≤ 8041.5) (hq : 0.085 ≤ q) :
    wins c q 100000 := by unfold wins; linarith

theorem solution_rounding_counter :
    (82501 : ℝ) ≠ 100000 ∧ (82501 : ℝ) > 50000 ∧ (82501 : ℝ) < 150000 ∧
    (367501-360732 : ℝ) = 6769 ∧ (68973-69579 : ℝ) = -606 ∧
    wins 7108 0.09 100000 ∧ ¬ wins 100000 1 100000 := by norm_num [wins]

theorem solution_repair (r : ℝ) (lo : 50000 < r) (hi : r < 150000) :
    |r-100000| < 50000 ∧ (r < 100000 ↔ wins r 1 100000) := by
  rw [abs_lt]; simp only [wins,mul_one]; exact ⟨⟨by linarith,by linarith⟩,trivial⟩

end BioProblems.Proofs.PoseidonPerspective
