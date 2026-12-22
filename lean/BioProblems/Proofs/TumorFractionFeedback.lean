import BioProblems.Statements.TumorFractionFeedback
open BioProblems.Statements.TumorFractionFeedback

namespace BioProblems.Proofs.TumorFractionFeedback

/- PMC12392621 · Eqs. (1)–(2), Figs. 3–4, Methods, mathematical modeling · https://pmc.ncbi.nlm.nih.gov/articles/PMC12392621/ -/
theorem solution_total (r q x y u v : ℝ) : r*x-u+v+(q*y+u-v)=r*x+q*y := by ring
theorem solution_fraction (r q w a b : ℝ) :
    r*w-a*w+b*(1-w)-w*(r*w+q*(1-w))=(r-q)*w*(1-w)-a*w+b*(1-w) := by ring
theorem solution_factor (r q w a b h : ℝ) (hw : 0 < w) (g : w < 1) (hh : 0 ≤ h) :
    w*(1-w)*driving a b (r-q) w h=(r-q)*w*(1-w)-a*w+b*(1-w)/(1+h) := by
  have hg := sub_pos.mpr g
  unfold driving
  field_simp
theorem solution_decreasing (a b d x y u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (xy : x < y) (hy : y < 1) (hu : 0 ≤ u) (uv : u ≤ v) :
    driving a b d y v < driving a b d x u := by
  have g := sub_pos.mpr hy
  have l : 1-y < 1-x := by linarith
  have p : a/(1-x) < a/(1-y) := div_lt_div_of_pos_left ha g l
  have zz : x*(1+u) < y*(1+v) := by nlinarith [mul_le_mul_of_nonneg_left uv hx.le, mul_nonneg (sub_nonneg.mpr xy.le) (hu.trans uv)]
  have q := div_lt_div_of_pos_left hb (show 0 < x*(1+u) by positivity) zz
  unfold driving
  linarith
theorem solution_inhibition (a b d x u : ℝ) (hb : 0 < b) (hx : 0 < x) (hu : 0 < u) :
    driving a b d x u < driving a b d x 0 := by
  unfold driving
  have j : x*(1+0) < x*(1+u) := by nlinarith
  exact add_lt_add_right (div_lt_div_of_pos_left hb (by positivity) j) _
theorem solution_boundary_error : (1:ℝ)/(1+1+0*1*1)-1/(1+1*1*0) < 0 := by norm_num
theorem solution_repaired (a b x h u v : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ a*x/(1+u+v)-b*0/(1+h) := by
  simp only [mul_zero,zero_div,sub_zero]
  positivity

end BioProblems.Proofs.TumorFractionFeedback
