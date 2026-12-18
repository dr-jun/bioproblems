import BioProblems.Statements.DystrophinBranch

open BioProblems.Statements.DystrophinBranch

/- Eqs. (1)–(9), stability and bifurcation sections
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11561087.1/PMC11561087.1.xml -/
namespace BioProblems.Proofs.DystrophinBranch
noncomputable section

theorem solution_no_interior {k l D T : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hd : 0 ≤ D) (ht : 0 < T) : -k*T-l*D < 0 := by
  nlinarith [mul_pos hk ht, mul_nonneg hl.le hd]

theorem solution_correct_det {k l r K f T : ℝ} (hK : 0 < K)
    (he : (r*l-K*f*k)*T = K*r*l) : det k l r K f T = r*l := by
  unfold det
  field_simp
  linarith

theorem solution_spurious_zero :
    (-1:ℝ)*(-1)+1*1 = 2 ∧
    ((1:ℝ)*1-1*(-1)*1)*(1/2)=1*1*1 ∧
    printed 1 1 1 1 (-1) (1/2) = 0 ∧ det 1 1 1 1 (-1) (1/2) = 1 := by
  norm_num [printed,det]

theorem solution_positive_case : det 1 2 1 1 1 2 = 2 ∧ printed 1 2 1 1 1 2 = 6 ∧
    (2+2:ℝ)^2-4*det 1 2 1 1 1 2 > 0 ∧ (2+2:ℝ)^2-4*printed 1 2 1 1 1 2 < 0 := by
  norm_num [det,printed]

theorem solution_zero_trace : (1:ℝ)*1-1*2*1 = -1 ∧
    -(1:ℝ)-1*(-1)/1 = 0 ∧ det 1 1 1 1 2 (-1) = 1 := by norm_num [det]

end
end BioProblems.Proofs.DystrophinBranch
