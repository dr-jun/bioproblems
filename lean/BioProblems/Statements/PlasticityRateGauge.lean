import Mathlib

namespace BioProblems.Statements.PlasticityRateGauge

/- PMC11269952 · Methods, Eqs. 1–20 and subsequent multi-population models · https://pmc.ncbi.nlm.nih.gov/articles/PMC11269952/ -/
noncomputable def change (m g v u w : ℝ) := m*(1-m)*(g-v)-m*u+(1-m)*w
theorem nonvacuous : change (1/2) 1 1 1 1 = 0 := by norm_num [change]

end BioProblems.Statements.PlasticityRateGauge
