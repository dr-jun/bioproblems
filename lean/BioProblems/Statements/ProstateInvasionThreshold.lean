import Mathlib

namespace BioProblems.Statements.ProstateInvasionThreshold

noncomputable section

/- PMC7723267 Eqs. 1–7 and Fig. 1. x=T+, y=TP, z=T−.
At z=0 and x,y positive, clearing denominators gives the two balances. -/
def cap (l : ℝ) := 10000-9900*l
def face (l x y : ℝ) : Prop :=
  x+7/10*y=(3/2-l)*y ∧ 2/5*x+y=cap l
def invader (x y : ℝ) := 1-(x/2+2*y)/10000
def poly (l : ℝ) := -495*l^2 + 2476*l - 1080
def viablePoly (l : ℝ) := 990*l^2 - 2422*l + 612
def plusRate (l x y z : ℝ) := x*(1-(x+7/10*y+4/5*z)/((3/2-l)*y))

-- On the invariant x=0 face, do not evaluate the singular quotient.
def faceField (l r s y z : ℝ) : ℝ × ℝ × ℝ :=
  (0, r*y*(1-(y+3/5*z)/cap l), s*z*(1-(2*y+z)/10000))

theorem nonvacuous : face (2/5) (60400/29) (151000/29) ∧
    60400/29 + (151000:ℝ)/29 < 9000 ∧ invader (60400/29) (151000/29) < 0 := by
  norm_num [face,cap,invader]

end

end BioProblems.Statements.ProstateInvasionThreshold
