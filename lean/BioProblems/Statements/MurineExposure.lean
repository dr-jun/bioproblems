import Mathlib

/- TrackBNine · 3CLM0, Eqs. 1–5, 10–17, Fig. 5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10552906.1/PMC10552906.1.xml -/
namespace BioProblems.Statements.MurineExposure
noncomputable section

def logistic (K z : ℝ) := K*z/(1+z)
def rate (r a b D H : ℝ) := r-a*H-b*D*H
def objective (u v : ℝ) := u^2+v^2

theorem nonvacuous : logistic 2 1 = 1 ∧ rate 1 1 1 1 1 = -1 := by
  norm_num [logistic,rate]

end
end BioProblems.Statements.MurineExposure
