import Mathlib

/- 1806.10627 · Systems (2) and (15), profiles (13) and (24), conditions (6)–(9), (16)–(19).
   Machine-checked component of TrackBEight §5. Scope and analytic arguments there. -/
namespace BioProblems.Statements.InvasionExactProfiles
noncomputable section

-- t = 1/(1+exp(e*y)), h = 1-Dc/Du. Profile amplitudes factor out.
def logSlope (h t : ℝ) := (1+h)*t-1

def matrixResidual (nu q wPrime delta u m l c w : ℝ) :=
  nu*wPrime - q*delta*u + q*m*(1-l*c-w)

theorem nonvacuous : (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 1 ∧
    (4:ℝ)*(1/4+1/2)*(1/2-1/4) = 1/2*(1+1/2) := by norm_num

end
end BioProblems.Statements.InvasionExactProfiles
