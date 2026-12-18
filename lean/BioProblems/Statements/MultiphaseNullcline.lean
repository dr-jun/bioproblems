import Mathlib

/- Eqs. (1.3)–(1.6), Theorem 3.1, Condition and Lemma 4.1, Eq. (4.2)
   https://arxiv.org/src/1801.05389 -/
namespace BioProblems.Statements.MultiphaseNullcline
noncomputable section

def immune (x z : ℝ) := 5*x*z/(x+1)-x*z-z
theorem nonvacuous : (5:ℝ) > 1+1*1 ∧ ((5:ℝ)-1*1-1)^2 ≥ 4*1*1*1 ∧
    (1:ℝ)/2*(1-1/2-1/2)=0 := by norm_num

end
end BioProblems.Statements.MultiphaseNullcline
