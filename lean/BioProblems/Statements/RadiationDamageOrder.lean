import Mathlib

namespace BioProblems.Statements.RadiationDamageOrder

/- PMC4711806 · Fig. 1, RD and TLK models, Eqs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4711806/ -/
noncomputable def loss (x y l m a b c : ℝ) :=
  l*x+m*y+a*x^2+b*y^2+2*c*x*y
theorem nonvacuous : loss 1 2 1 2 1 2 3=26 := by norm_num [loss]

end BioProblems.Statements.RadiationDamageOrder
