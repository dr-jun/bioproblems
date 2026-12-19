import Mathlib

/- Fig. 2, Eqs. (1)–(9), fitted rates and response profile
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4709389.1/PMC4709389.1.xml -/
namespace BioProblems.Statements.GastricExchangeDelay
noncomputable section

def exchange (k l X Y : ℝ) : ℝ := -k*X+l*Y
def raw (k l X Y : ℝ) : ℝ := exchange k l X Y + (k*X-k*Y)
def corrected (k l X Y : ℝ) : ℝ := exchange k l X Y + (k*X-l*Y)
theorem nonvacuous : raw 2 1 1 1 = -1 ∧ corrected 2 1 1 1 = 0 := by
  norm_num [raw,corrected,exchange]

end
end BioProblems.Statements.GastricExchangeDelay
