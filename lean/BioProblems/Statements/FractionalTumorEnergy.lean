import Mathlib

/- prima–cauchy, hpz, Wellposedness, cost, defUad, compat, Goodnc.
   https://arxiv.org/src/1907.10452 -/
namespace BioProblems.Statements.FractionalTumorEnergy
noncomputable section

def VI (a b u r k : ℝ) : Prop :=
  ∀ v : ℝ, a ≤ v → v ≤ b → 0 ≤ (r+k*u)*(v-u)

theorem nonvacuous : VI 1 1 1 3 0 ∧ VI (-1) 1 0 0 1 := by
  unfold VI
  constructor <;> intros <;> linarith

end
end BioProblems.Statements.FractionalTumorEnergy
