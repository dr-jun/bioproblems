import BioProblems.Statements.SirolimusCovariateMap
open BioProblems.Statements.SirolimusCovariateMap

namespace BioProblems.Proofs.SirolimusCovariateMap

/- PMC7388097, Eq. (5), Table 3 and Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7388097/ -/
theorem solution_response (x y u a b v : ℝ) :
    logEffect (x+a) (y+b) (u+v)-logEffect x y u=logEffect a b v := by
  unfold logEffect
  ring

theorem solution_equal (x y u t : ℝ) :
    logEffect (x+25*t) (y+16*t) u=logEffect x y u := by unfold logEffect; ring

theorem solution_direction (x y u a b : ℝ) :
    logEffect x y u < logEffect (x+a) (y+b) u ↔ 16*a<25*b := by
  unfold logEffect
  constructor <;> intro h <;> linarith

theorem solution_covariance (x y : ℝ) :
    logEffect x y 0 ^ 2=64*x^2/625+y^2/4-8*x*y/25 := by unfold logEffect; ring

theorem solution_latent (x y u a b : ℝ) :
    logEffect (x+a) (y+b) (u+8*a/25-b/2)=logEffect x y u := by unfold logEffect; ring

end BioProblems.Proofs.SirolimusCovariateMap
