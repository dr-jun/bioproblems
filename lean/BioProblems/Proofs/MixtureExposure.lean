import BioProblems.Statements.MixtureExposure
open BioProblems.Statements.MixtureExposure

namespace BioProblems.Proofs.MixtureExposure

/- PMC9292662, Equations 8–17, especially 15 · https://doi.org/10.1002/sim.8457 -/
theorem solution_truncation (u v p q w : ℝ) (hp : 0<p) (hq : 0<q) (hw : 0<w) :
    (u+w*v)/denomMix p q w =
    (p/denomMix p q w)*(u/p)+(w*q/denomMix p q w)*(v/q) := by
  unfold denomMix
  field_simp
theorem solution_denominator :
    (1/8:ℝ)/denomMix (2/3) (3/4) 1 < (1/8:ℝ)/denomMix (1/2) (3/4) 1 := by
  norm_num [denomMix]

end BioProblems.Proofs.MixtureExposure
