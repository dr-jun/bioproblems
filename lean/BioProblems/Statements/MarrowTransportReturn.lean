import Mathlib

/- Approximations 3–4, prop:steady, prop:steady3, prop:bound, prop:Zero and eq:lambda
   https://arxiv.org/src/0909.0637 -/
namespace BioProblems.Statements.MarrowTransportReturn
noncomputable section

def transport (a b r c p f m : ℝ) :=
 -f+a*m+p*f+(-b*c-r*(1-c))*m+(b-a)*c*m
theorem nonvacuous : transport 1 1 2 (1/2) 1 1 1 < 0 := by norm_num [transport]

end
end BioProblems.Statements.MarrowTransportReturn
