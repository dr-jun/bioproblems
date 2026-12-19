import Mathlib

/- Euler–Lotka Eq. (1), M0–M3, barcode Eqs. (2) and (3), lineage experiments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12469175.1/PMC12469175.1.xml -/
namespace BioProblems.Statements.PersisterLineageTiming
noncomputable section

def mass (p a b : ℝ) := (1-p)*a+p*b
def entropyTwo (p : ℝ) := -p*Real.log p-(1-p)*Real.log (1-p)

theorem nonvacuous :
    0.9125+0.05+(0.0375:ℝ)=1 ∧ 0.35+0.1+(0.55:ℝ)=1 := by norm_num

end
end BioProblems.Statements.PersisterLineageTiming
