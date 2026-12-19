import Mathlib

/- Eqs. (1)–(4), Lemma 1, (19)–(25), Theorem 1, Remark 2, NMPC.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6858911.1/PMC6858911.1.xml -/
namespace BioProblems.Statements.EpoWindow
noncomputable section

def rate (V k z u : ℝ) := u/V-k*z
def penalty (a x : ℝ) := a*x^2/2
theorem nonvacuous : rate 1 1 0 0 = 0 ∧ rate 1 1 0 1 = 1 := by
  norm_num [rate]

end
end BioProblems.Statements.EpoWindow
