import Mathlib

/- Eqs. (1)–(3), Table 1, linear stability through Eq. (11)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10912232.1/PMC10912232.1.xml -/
namespace BioProblems.Statements.StemDelayBalance
noncomputable section

def ds (x y q : ℝ) := -x+q*y
def dd (x y d q : ℝ) := 2*x-(d+q)*y
def switchRate (q h : ℝ) := q/2*(1+h)

theorem nonvacuous : (73:ℝ)/2 ∈ Set.Icc (73/2:ℝ) (219/2) ∧
    (73:ℝ)/2 < 73 ∧ (0:ℝ) < 1 ∧ (1:ℝ) < 1/(3/10) := by norm_num

end
end BioProblems.Statements.StemDelayBalance
