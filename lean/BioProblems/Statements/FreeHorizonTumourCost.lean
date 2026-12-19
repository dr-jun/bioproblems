import Mathlib

/- OCProblem, Assumptions A1–A4 and regularityU, time derivative theorem, FONC:u and FONC:tau
   https://arxiv.org/src/1608.00488 -/
namespace BioProblems.Statements.FreeHorizonTumourCost
noncomputable section

def clipDose (x : ℝ) := max 0 (min 1 x)
def window (G : ℝ → ℝ) (r t : ℝ) := G t-G (t-r)

theorem nonvacuous : clipDose (-1)=0 ∧ clipDose (1/3)=1/3 ∧ clipDose 2=1 := by
  norm_num [clipDose]

end
end BioProblems.Statements.FreeHorizonTumourCost
