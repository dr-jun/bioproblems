import Mathlib

/- Models and methods, Supplement df0ftsuppl, avgratessuppl, (A), thm:linearcase and thm:uniformcase.
   https://arxiv.org/src/2412.16391 -/
namespace BioProblems.Statements.PlasticityControl
noncomputable section

def drift (a b m n x : ℝ) := (a-b)*x*(1-x)-m*x+n*(1-x)
def growth (a b x : ℝ) := b+(a-b)*x
def poly (a b m n r : ℝ) := (r-a+m)*(r-b+n)-m*n
def net (a k c : ℝ) := a-k*c/(1+c)
theorem nonvacuous : drift 3 1 2 1 (1/2) = 0 ∧
    poly 3 1 2 1 (growth 3 1 (1/2)) = 0 := by norm_num [drift,poly,growth]

end
end BioProblems.Statements.PlasticityControl
