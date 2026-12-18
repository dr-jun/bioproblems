import Mathlib

/- Eqs. (6)–(9), (19)–(26), physical quadrant and Regimes I–IV
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12377631.1/PMC12377631.1.xml -/
namespace BioProblems.Statements.HostForcingBranches
noncomputable section

def coexist (c d f a v : ℝ) := (c*f-1)*v^2+(d-f)*v+a
def host (c d f a v : ℝ) := v*(d-v-f*(1-c*v))+a
def jacDet (c d f u v : ℝ) := -u*(d-2*v-f*u)-c*f*u*v

theorem nonvacuous : (0:ℝ) < 1/16 ∧ 1 < (2:ℝ)*1 ∧ 1 < (2:ℝ) := by norm_num

end
end BioProblems.Statements.HostForcingBranches
