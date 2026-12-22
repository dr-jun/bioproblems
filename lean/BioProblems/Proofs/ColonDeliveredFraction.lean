import BioProblems.Statements.ColonDeliveredFraction
open BioProblems.Statements.ColonDeliveredFraction

namespace BioProblems.Proofs.ColonDeliveredFraction

/- PMC9628061 · Methods, Study procedures, Overall survival with dose intensity, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9628061/ -/
theorem solution_boundary (bolus infusion : ℝ) :
    0.8 < combined bolus infusion ↔ 28 < 5*bolus + 30*infusion := by
  unfold combined; constructor <;> intro h <;> linarith

theorem solution_fibre (b i x y : ℝ) :
    combined b i = combined x y ↔ b-x = 6*(y-i) := by
  unfold combined; constructor <;> intro h <;> linarith

theorem solution_delay (z t u : ℝ) (hz : 0 < z) (ht : 0 < t) (hu : t < u) :
    z/u < z/t := by
  rw [div_lt_div_iff₀ (ht.trans hu) ht]
  exact mul_lt_mul_of_pos_left hu hz

theorem solution_survival_bounds (p a b u v : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    p*a - (1-p)*b - p ≤ (p*a + (1-p)*u) - ((1-p)*b + p*v) ∧
    (p*a + (1-p)*u) - ((1-p)*b + p*v) ≤ p*a - (1-p)*b + 1-p := by
  constructor <;> nlinarith

theorem solution_signs (p a b : ℝ) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    p*a - (1-p)*b - p < 0 ∧ 0 < p*a - (1-p)*b + 1-p := by
  constructor <;> nlinarith

end BioProblems.Proofs.ColonDeliveredFraction
