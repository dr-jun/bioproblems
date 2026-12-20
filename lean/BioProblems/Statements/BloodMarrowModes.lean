import Mathlib

/- Equations 1–3 and STAR Methods, explicit solutions and sensitivity equations for models 1–3.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10690559.1/PMC10690559.1.xml -/
namespace BioProblems.Statements.BloodMarrowModes
noncomputable section

def observed (w dw B b k : ℝ) := dw + b*w = k*B
def calibration (b a p m : ℝ) : Prop :=
  b>0 ∧ 0<a ∧ a≤1 ∧ p>0 ∧ m>0 ∧ 33*p≤b*m

theorem nonvacuous : calibration 2 (1/2) (2/33) 1 ∧
    calibration 3 (2/3) (1/22) (1/2) := by norm_num [calibration]

end
end BioProblems.Statements.BloodMarrowModes
