import Mathlib

namespace BioProblems.Statements.GestationExposureIntervals

/- PMC8807508 · Eqs. (1)–(9), Tables 4–6 and Fig. 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8807508/ -/
def window (a b : ℕ) : Prop := 72*(2*b+1) < 100*(2*a-1) ∧ 100*(2*a+1) < 128*(2*b-1)
instance (a b : ℕ) : Decidable (window a b) := by unfold window; infer_instance
theorem nonvacuous : window 5629 6535 := by decide

end BioProblems.Statements.GestationExposureIntervals
