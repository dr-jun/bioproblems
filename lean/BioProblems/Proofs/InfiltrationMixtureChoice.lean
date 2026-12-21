import BioProblems.Statements.InfiltrationMixtureChoice
open BioProblems.Statements.InfiltrationMixtureChoice

namespace BioProblems.Proofs.InfiltrationMixtureChoice

/- Methods, lymphocyte classification and spatial statistics, XML formula images 1–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4305416.1/PMC4305416.1.xml -/

theorem solution_sign (a b d e n : ℝ) :
    bic b e n < bic a d n ↔ (e-d)*n < 2*(b-a) := by
  unfold bic
  constructor <;> intro h <;> linarith

theorem solution_convention (a b d e n : ℝ) :
    bic b e n < bic a d n ↔ 2*a-d*n < 2*b-e*n := by
  unfold bic
  constructor <;> intro h <;> linarith

theorem solution_penalty (a d n : ℝ) (hn : 0 < n) :
    bic a d n < bic a (d+3) n := by unfold bic; linarith

theorem solution_spatial_loss :
    radius 5 0 = radius (-5) 0 ∧ radius 3 4 = radius 5 0 ∧
    radius (3-5) 4 = 20 ∧ radius (3-(-5)) 4 = 80 := by norm_num [radius]

end BioProblems.Proofs.InfiltrationMixtureChoice
