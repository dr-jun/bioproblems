import Mathlib

namespace BioProblems.Statements.WntPatternBand

/- PMC5327728, Fig 2A–D and reaction diffusion model · https://doi.org/10.15252/msb.20167386 -/
def dispersion (D H k s : ℝ) := D-H*s+k*s^2
theorem nonvacuous : dispersion 1 4 1 2 < 0 := by norm_num [dispersion]

end BioProblems.Statements.WntPatternBand
