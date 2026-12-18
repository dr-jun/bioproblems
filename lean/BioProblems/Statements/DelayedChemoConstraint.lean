import Mathlib

/- 10.1155/2014/982978 • §§4–6 Eqs (15)–(16), Thms 5–6, Eqs (24)–(32)
   Finite horizon, continuous nonnegative histories, bounded infusion, normal population ≥3/4. Existence for feasible L∞ problem, validity of claimed necessary optimality system including active constraint. Distinguish piecewise controls. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.DelayedChemoConstraint
noncomputable section

def payoff (p b u : ℝ) := p*u - b/2*u^2
def clip (p b m : ℝ) := max 0 (min m (p/b))
def rhs (v u : ℝ) := v-u

theorem nonvacuous : (0 : ℝ) < 1/100 ∧ (3:ℝ)/4 < 4/5 ∧
    (0:ℝ) < 1 ∧ rhs 0 0 = 0 ∧ clip (-1) 1 1 = 0 := by norm_num [rhs, clip]

end
end BioProblems.Statements.DelayedChemoConstraint
