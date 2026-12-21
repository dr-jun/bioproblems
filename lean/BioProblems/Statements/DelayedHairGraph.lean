import Mathlib
-- Earlier statement retained in BioProblems.Statements.HairCycleCoupledOscillators

namespace BioProblems.Statements.DelayedHairGraph

/- PMC4222602, Eqs. 2–3 and 12, Limitations, sparse delayed extension in registered question · https://doi.org/10.1371/journal.pcbi.1003914 -/
open Set
def LiftsLoop (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 1 = f 0 + 2*Real.pi

theorem nonvacuous : LiftsLoop (fun x => x*2*Real.pi) := by
  exact ⟨by fun_prop, by norm_num⟩

end BioProblems.Statements.DelayedHairGraph
