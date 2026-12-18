import BioProblems.Statements.MacrophagePolarizationThreshold

open BioProblems.Statements.MacrophagePolarizationThreshold

/- Model, thm2.1 through thm2.1_e, tre0, sec:sec3_2, Fig_bif1–2 and tab:table1
   https://arxiv.org/src/2603.02757 -/
namespace BioProblems.Proofs.MacrophagePolarizationThreshold
noncomputable section

theorem solution_threshold (a k s m : ℝ) (hm : 0 < m) :
    tumourRate a k s m < 0 ↔ a*(1+s*m)/m < k := by
  rw [div_lt_iff₀ hm]; unfold tumourRate; exact sub_neg
theorem solution_shift (m n : ℝ) (hm : 0 < m) (h : m < n) : boundary n < boundary m := by
  unfold boundary
  rw [div_lt_div_iff₀ (by linarith : 0 < 110000*n) (by positivity)]
  nlinarith
theorem solution_sign (r k D : ℝ) (hd : 0 < D) :
    0 < D*(r-k) ↔ k < r := by
  exact (mul_pos_iff_of_pos_left hd).trans sub_pos
theorem solution_transfer (m k g u v d x y z : ℝ) :
    (m*k-(d+u)*x)+(m*g+v*z-d*y)+(u*x-(v+d)*z) =
      m*(k+g)-d*(x+y+z) := by ring
theorem solution_fold_drop (M d v h k : ℝ) (hm : 0 < M) (hd : 0 < d)
    (hv : 0 < v) (hh : 0 < h) (hk : 0 < k) : 0 < M/d*(v+k*h) := by positivity

end
end BioProblems.Proofs.MacrophagePolarizationThreshold
