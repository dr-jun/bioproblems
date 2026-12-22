import BioProblems.Statements.LumenPumpBoundary

namespace BioProblems.Proofs.LumenPumpBoundary
open BioProblems.Statements.LumenPumpBoundary

theorem solution_smooth (o c z s : ℝ) (ho : 0 < o) (hs : 0 ≤ s)
    (hd : s^2=4*(1-z^2)*c+z^2*o^2) (hz : 1-z^2 ≠ 0) :
    (o-s)/(1-z^2) = volumeGap o c/(o+s) := by
  unfold volumeGap
  rw [div_eq_div_iff hz (by linarith)]
  linarith

theorem solution_unit (o c : ℝ) :
    volumeGap o c/(o+o)=volumeGap o c/(2*o) := by rw [two_mul]

theorem solution_finite (o c s : ℝ) (ho : 0 < o) (hs : 0 ≤ s) :
    0 < volumeGap o c/(o+s) ↔ 4*c < o^2 := by
  rw [lt_div_iff₀ (by linarith : 0 < o+s),zero_mul,volumeGap,sub_pos]

theorem solution_no_endpoint (o c s X w : ℝ) (hx : 0 < X) (hc : 4*c=o^2) :
    w*(volumeGap o c/(o+s)) ≠ X := by
  rw [volumeGap,hc,sub_self,zero_div,mul_zero]
  exact hx.ne

theorem solution_residue (o c s X w : ℝ) (ho : 0 < o) (hs : 0 ≤ s)
    (hw : w*(volumeGap o c/(o+s))=X) : w*volumeGap o c=X*(o+s) := by
  rw [← mul_div_assoc,div_eq_iff (by linarith : o+s ≠ 0)] at hw
  exact hw

theorem solution_no_return (f : ℝ → ℝ) (h : ConvexOn ℝ Set.univ f)
    (h0 : f 0 < 0) (u v : ℝ) (hu : 0 < u) (hv : u < v) (he : 0 ≤ f u) :
    0 < f v := by
  have hp : 0 < v := hu.trans hv
  have lt : u/v < 1 := (div_lt_one hp).mpr hv
  have q := h.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ v) (sub_nonneg.mpr lt.le)
    (div_pos hu hp).le (sub_add_cancel 1 (u/v))
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ u hp.ne'] at q
  by_contra! hn
  exact (not_lt_of_ge (he.trans q)) (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr lt) h0)
    (mul_nonpos_of_nonneg_of_nonpos (div_pos hu hp).le hn))

end BioProblems.Proofs.LumenPumpBoundary
