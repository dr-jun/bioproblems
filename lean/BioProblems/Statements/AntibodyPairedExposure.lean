import Mathlib

namespace BioProblems.Statements.AntibodyPairedExposure

/- PMC11755617 · Tables 1 and 4, Fig. 3 and appendix · https://pmc.ncbi.nlm.nih.gov/articles/PMC11755617/ -/
def pairs : List (ℕ × ℕ) :=
  [(666,860),(584,670),(637,490),(667,660),(1052,570),(706,678),(748,890),
   (690,530),(590,400),(824,600),(275,220),(330,90),(406,400)]
noncomputable def loss (a b c z : ℝ) := c-2*z*b+z^2*a

theorem nonvacuous : pairs.length = 13 ∧ (pairs.map Prod.fst).Nodup := by decide

end BioProblems.Statements.AntibodyPairedExposure
