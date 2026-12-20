import Mathlib

/- Methods, equations (1)–(5), figures 2 and 6, barrier and MFPT sections.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3731225.1/PMC3731225.1.xml -/
namespace BioProblems.Statements.StemLandscapeClock
noncomputable section

def drift (k x a b : ℝ) := -k*x+a+b
def covariance (j v D : ℝ) := 2*j*v+2*D
theorem nonvacuous : drift 1 2 1 1 = 0 ∧ covariance (-1) 1 1 = 0 := by norm_num [drift,covariance]

end
end BioProblems.Statements.StemLandscapeClock
