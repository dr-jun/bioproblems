import Mathlib

/- controlled_system, cost_functional, cond_control, OCP, fig:model_control and Conclusions
   https://arxiv.org/src/2603.03901 -/
namespace BioProblems.Statements.RadiationRecoveryRatio
noncomputable section

def gap (k lam mu : ℝ) : ℝ := mu - k*lam
def ratioRate (k lam mu g u z hpow : ℝ) :=
  gap k lam mu * u*z - k*g*hpow

theorem nonvacuous :
    0 < (1:ℝ)/5 ∧ 0 < (25:ℝ)/1000 ∧ (25:ℝ)/1000 < 189/1000 ∧
    gap (1/5) (25/1000) (189/1000) = 23/125 ∧
    (1:ℝ)/5 * (77/2000) < (23/125)*(7/10) := by norm_num [gap]

end
end BioProblems.Statements.RadiationRecoveryRatio
