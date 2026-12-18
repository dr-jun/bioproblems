import Mathlib

/- system:onedelay, incond, existence, trivialss, pmn, cqp, criticaldelay2
   https://arxiv.org/src/1505.02030 -/
namespace BioProblems.Statements.AntigenDelaySwitch
noncomputable section

def freq (a b c z : ℝ) := (z+b)^2 + a^2*z - c^2

def wave (a b c w u v : ℝ) : Prop :=
  c*u = w^2+b ∧ c*v = a*w ∧ u^2+v^2 = 1

theorem nonvacuous : wave 4 2 5 1 (3/5) (4/5) := by norm_num [wave]

end
end BioProblems.Statements.AntigenDelaySwitch
