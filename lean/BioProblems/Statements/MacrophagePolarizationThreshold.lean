import Mathlib

/- Model, thm2.1 through thm2.1_e, tre0, sec:sec3_2, Fig_bif1–2 and tab:table1
   https://arxiv.org/src/2603.02757 -/
namespace BioProblems.Statements.MacrophagePolarizationThreshold
noncomputable section

def tumourRate (a k s m : ℝ) := a*(1+s*m) - k*m
def boundary (m : ℝ) := 431*(m+560)/(110000*m)
theorem nonvacuous : 0 < boundary (2/5) := by norm_num [boundary]

end
end BioProblems.Statements.MacrophagePolarizationThreshold
