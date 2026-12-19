import Mathlib

/- Asymptotic analysis, H4, H3, H2 and H2-tilde, thm_pricnipal, thm_secondary, conclusions
   https://arxiv.org/src/2301.05473 -/
namespace BioProblems.Statements.PhenotypeLimitSupport
noncomputable section

def fitness (r d m R L : ℝ) := r-d*R-m*L
def cubic (m x : ℝ) := x^3+3*x^2+(3-m/2)*x+1+m/2

theorem nonvacuous : fitness 5 1 4 1 1 = 0 ∧ cubic 4 (-3) = 0 := by
  norm_num [fitness,cubic]

end
end BioProblems.Statements.PhenotypeLimitSupport
