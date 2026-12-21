import Mathlib

namespace BioProblems.Statements.ChemotaxisCone

/- arXiv:1904.00088, CI1, CR1, BPRW3, CIapprox, CRapprox, Methods right boundary · https://arxiv.org/abs/1904.00088 -/
def Admissible (b m : ℝ) : Prop :=
  ∀ c k : ℝ, -1 ≤ c → m ≤ k → 0 ≤ b*c+k

theorem nonvacuous : Admissible (1/4) (1/2) ∧
    (3/5 : ℝ)^2+(4/5 : ℝ)^2=1 := by
  exact ⟨fun c k h j => by linarith, by norm_num⟩

end BioProblems.Statements.ChemotaxisCone
