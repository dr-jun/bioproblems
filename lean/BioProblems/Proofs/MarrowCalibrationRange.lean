import BioProblems.Statements.MarrowCalibrationRange
open BioProblems.Statements.MarrowCalibrationRange

namespace BioProblems.Proofs.MarrowCalibrationRange

/- PMC8770570 · Fig. 3, Supplementary Fig. 13, calibration and depth correction (1)–(6) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8770570/ -/
theorem solution_inverse (K a b C : ℝ) (hk : 0<K) (h : a<b) (hc : 0≤C) :
    calcium K a b ((K*a+C*b)/(K+C))=C := by
  have hb : 0<b-(K*a+C*b)/(K+C) := by
    rw [sub_pos,div_lt_iff₀ (by positivity : 0<K+C)]
    nlinarith
  unfold calcium
  rw [div_eq_iff hb.ne']
  field_simp
  ring
theorem solution_order (K a b x y : ℝ) (hk : 0<K) (h : a<b) (hx : x<y) (hy : y<b) :
    calcium K a b x < calcium K a b y := by
  unfold calcium
  rw [div_lt_div_iff₀ (sub_pos.mpr (hx.trans hy)) (sub_pos.mpr hy)]
  nlinarith [mul_pos hk (mul_pos (sub_pos.mpr h) (sub_pos.mpr hx))]
theorem solution_channel (A B G H x : ℝ) (hg : 0<G) (hh : 0<H) (hx : 0<x)
    (h : A*H < B*G) :
    (((A+x*B)/(G+x*H)-A/G)/(B/H-(A+x*B)/(G+x*H)))*(G/H)=x := by
  have hn : 0 < B/H-(A+x*B)/(G+x*H) := by
    rw [sub_pos,div_lt_div_iff₀ (by positivity : 0<G+x*H) hh]
    linarith
  rw [← eq_div_iff (by positivity : G/H ≠ 0),div_eq_iff hn.ne']
  field_simp
  ring
theorem solution_red_counter :
    (((3:ℝ)/2-1)/(2-3/2))*2=2 ∧ (((3:ℝ)/2-1)/(2-3/2))*1=1 := by norm_num
theorem solution_reference (K u v : ℝ) (hK : 0 < K) (hu : 0 < u) (hv : 0 < v) :
    (u/(K+u))/(v/(K+v))*(1/K+1/u)/(1/K+1/v) = 1 := by
  field_simp
  ring

end BioProblems.Proofs.MarrowCalibrationRange
