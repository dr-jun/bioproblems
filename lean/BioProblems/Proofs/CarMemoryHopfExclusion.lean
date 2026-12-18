import BioProblems.Statements.CarMemoryHopfExclusion

open BioProblems.Statements.CarMemoryHopfExclusion

/- sys2, nondimpars, thmstb, equz, lemmaB, thmhop, paramuphopf and thmbt
   https://arxiv.org/src/2410.08034 -/
namespace BioProblems.Proofs.CarMemoryHopfExclusion
noncomputable section

theorem solution_gap (a b e h f w : ℝ) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (hh : 0 < h) (hf : f ≤ 0) (hw : 0 < w) :
    0 < cubicGap a b e h f w := by
  have hn : 0 ≤ -f := neg_nonneg.mpr hf
  rw [show cubicGap a b e h f w = e*h*(a+ -f)+(a+b)*(a+b+ -f)*(-f)+e*w by unfold cubicGap; ring]
  positivity
theorem solution_no_pair (a b c y : ℝ) (h : c < a*b) (hr : c=a*y^2)
    (hi : b=y^2) : False := by rw [hi,hr] at h; exact (lt_irrefl _ h)
theorem solution_region (z : ℝ) :
    20*z-2*(1+z)-9*z*(1+z) = -9*(z-1/3)*(z-2/3) := by ring
theorem solution_slope (z x c : ℝ) (hz : 0 < z) (hx : 0 < x) (hc : 1 ≤ c) :
    z*((1-z)/(c+x+z)-1) < 0 := by
  apply mul_neg_of_pos_of_neg hz
  exact sub_neg.mpr ((div_lt_one (by linarith : 0 < c+x+z)).mpr (by linarith))

end
end BioProblems.Proofs.CarMemoryHopfExclusion
