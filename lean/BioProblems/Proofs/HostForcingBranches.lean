import BioProblems.Statements.HostForcingBranches

open BioProblems.Statements.HostForcingBranches

/- Eqs. (6)–(9), (19)–(26), physical quadrant and Regimes I–IV
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12377631.1/PMC12377631.1.xml -/
namespace BioProblems.Proofs.HostForcingBranches
noncomputable section

theorem solution_host_equation (c d f a v : ℝ) : host c d f a v = coexist c d f a v := by
  unfold host coexist
  ring

theorem solution_regime_three :
    (1:ℝ)-2*1 < 0 ∧ (0:ℝ) < 1/12 ∧ (1:ℝ)/12 < 1/4 ∧ (0:ℝ) < 1-2*(1/4) ∧
    host 2 1 2 (1/16) (1/12) = 0 ∧ host 2 1 2 (1/16) (1/4) = 0 ∧
    0 < jacDet 2 1 2 (1-2*(1/12)) (1/12) ∧ jacDet 2 1 2 (1-2*(1/4)) (1/4) < 0 := by
  norm_num [host,jacDet]

theorem solution_slope (c d f v : ℝ) :
    jacDet c d f (1-c*v) v = -(1-c*v)*(2*(c*f-1)*v+d-f) := by
  unfold jacDet
  ring

theorem solution_discriminant {c d f a v : ℝ} (h : coexist c d f a v = 0) :
    (f-d)^2-4*(c*f-1)*a = (2*(c*f-1)*v+d-f)^2 := by
  unfold coexist at h
  linear_combination -4*(c*f-1)*h

theorem solution_collision (c d f v : ℝ) (hv : c*v = 1) (a : ℝ) :
    c^2*coexist c d f a v = c*d-1+c^2*a := by
  unfold coexist
  linear_combination ((c*f-1)*(c*v+1)+c*(d-f))*hv

theorem solution_axis_slope : HasDerivAt (fun u : ℝ => u-u^2) (-1) 1 ∧ (-1:ℝ) ≠ 1 := by
  constructor
  · simpa [show (1:ℝ)-2 = -1 by norm_num] using! (hasDerivAt_id' (1:ℝ)).sub ((hasDerivAt_id' (1:ℝ)).pow 2)
  · norm_num

end
end BioProblems.Proofs.HostForcingBranches
