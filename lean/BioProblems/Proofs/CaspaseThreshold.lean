import BioProblems.Statements.CaspaseThreshold
open BioProblems.Statements.CaspaseThreshold

namespace BioProblems.Proofs.CaspaseThreshold

/- PMC4461398, EQ1–2, Fig 1D, Methods m1–m2 · https://doi.org/10.15252/msb.20145584 -/
theorem solution_boundary (k t lag θ : ℝ) (h : 0<k) (hθ : 0<θ) :
    θ ≤ peak k t lag ↔ lag+θ/(2*k) ≤ t := by
  unfold peak
  rw [← div_le_iff₀' (by positivity : 0 < 2*k), le_max_iff]
  have hp : 0 < θ/(2*k) := by positivity
  rw [or_iff_left (not_le.mpr hp)]
  constructor <;> intro a <;> linarith

theorem solution_loss (x y θ : ℝ) (h : x ≤ y) :
    max (x-θ) 0 + max (θ-y) 0 = 0 ↔ x ≤ θ ∧ θ ≤ y := by
  simp only [max_def]
  split_ifs <;> constructor <;> intro p <;> first | linarith | constructor <;> linarith

theorem solution_kink (x θ : ℝ) : max (x-θ) 0 - max (θ-x) 0 = x-θ := by
  simp only [max_def]
  split_ifs <;> linarith

end BioProblems.Proofs.CaspaseThreshold
