import Mathlib

namespace BioProblems.Statements.MarrowFeedbackThreshold

noncomputable section

/- Adimy, Crauste & Ruan, arXiv:0904.2501, steadystate and "Numerical
Illustrations". r=7, d=δ+G, b=β₀, z=2 exp(-γ τ)-1.
For M=m>0, Q=μm/G and E=signal a k K m. -/
def signal (a k K m : ℝ) := a/(k*(1+K*m^7))
def balance (d a k K b z m : ℝ) : Prop :=
  d = z*b*signal a k K m/(1+signal a k K m)
def excess (d a k b z : ℝ) := a*b*z-d*(a+k)
def gain (g t : ℝ) := 2*Real.exp (-(g*t))-1

theorem nonvacuous :
    balance 1 2 1 1 2 (gain 1 0) 1 ∧ signal 2 1 1 1 = 1 := by
  norm_num [balance,gain,signal]

end

end BioProblems.Statements.MarrowFeedbackThreshold
