import Mathlib

namespace BioProblems.Statements.MeristemDimerAsymmetry

/- PMC6127332, Table/model equations for WUS–HAM and CLV3, Methods diffusion, Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6127332/ -/
noncomputable def signal (k q r w h : ℝ) := k*w/(1+k*w+q*r*h*w)
theorem nonvacuous : signal 1 1 1 1 1=1/3 := by norm_num [signal]

end BioProblems.Statements.MeristemDimerAsymmetry
