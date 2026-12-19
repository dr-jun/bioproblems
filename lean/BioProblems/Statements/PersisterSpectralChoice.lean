import Mathlib

/- Results, Methods: long-run growth, Supplementary Note 1, eq:cphicurve
   https://arxiv.org/src/2611.00295 -/
namespace BioProblems.Statements.PersisterSpectralChoice
noncomputable section

def margin (a b m n d u v f : ℝ) :=
  (d*f-a)*(n-b-v*f)-b*(m+u*f)
def relativeEffect (c k : ℝ) := (1+c)/(k+c)

theorem nonvacuous : 0 < margin 0.04 0.0001 0.00004 0.0004 0.079 0 0 1 := by
  norm_num [margin]

end
end BioProblems.Statements.PersisterSpectralChoice
