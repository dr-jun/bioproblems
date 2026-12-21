import BioProblems.Statements.PhenotypeVarianceBalance
open BioProblems.Statements.PhenotypeVarianceBalance

namespace BioProblems.Proofs.PhenotypeVarianceBalance

/- PMC11885588, population balance derivation and E, H, M subpopulation integrals · https://doi.org/10.1038/s41540-025-00502-4 -/
theorem solution_identity (p x y : ℝ) :
    p*(x-(p*x+(1-p)*y))^2+(1-p)*(y-(p*x+(1-p)*y))^2=variance p x y := by
  unfold variance
  ring
theorem solution_normalize (m h dm dh : ℝ) (hh : h ≠ 0) :
    (dm*h-m*dh)/h^2 = (dm-m/h*dh)/h := by field_simp
theorem solution_confounding (r s a b p z : ℝ) :
    p*(1-p)*(r+z-s)-(a+(1-p)*z)*p+b*(1-p) =
      p*(1-p)*(r-s)-a*p+b*(1-p) := by ring
theorem solution_jump_variance (x z m : ℝ) :
    (x-m)^2-(z-m)^2=(x-z)^2+2*(z-m)*(x-z) := by ring

end BioProblems.Proofs.PhenotypeVarianceBalance
