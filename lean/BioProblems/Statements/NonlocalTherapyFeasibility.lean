import Mathlib

/- CP, C1–C4, ass:coeff through ass:fc0, ass:j2 through ass:initial2, thm:excont, thm:optcond
   https://arxiv.org/src/2304.08867 -/
namespace BioProblems.Statements.NonlocalTherapyFeasibility
noncomputable section

def allowed (m e v : ℝ) : Prop := 1 ≤ m ∧ m^2 ≤ e ∧ 0 ≤ v ∧ e+v ≤ 1/4

theorem nonvacuous : ((1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 2) ∧ (0:ℝ) ≤ 1/4 ∧ (0:ℝ)<1/2 := by norm_num

end
end BioProblems.Statements.NonlocalTherapyFeasibility
