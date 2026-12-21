import BioProblems.Statements.HeleShawSpeed
open BioProblems.Statements.HeleShawSpeed

namespace BioProblems.Proofs.HeleShawSpeed

/- general_all, invivo_v0, bifurcation_fcnal, E, rem:F1, mainthm
   https://arxiv.org/src/2404.16353 -/

/-- a=√λ, b=√(λ+l²), d=√(1+l²). -/
theorem solution_flux_obstruction (a l b d : ℝ) (ha : 0 < a) (hl : 0 < l)
    (hb : a < b) (hd : 1 < d) (h1 : b^2 = a^2 + l^2) (h2 : d^2 = 1 + l^2) :
    0 < uptake a (b+d) ∧ uptake a (b+d) < required a l := by
  have hp : 0 < b+d := by linarith
  have hp₁ : 0 < a+1 := by linarith
  have hu : a*(b-a) < l^2 := by nlinarith [mul_pos (show 0 < b by linarith) (sub_pos.mpr hb)]
  have hv : d-1 < l^2 := by nlinarith [mul_pos (show 0 < d by linarith) (sub_pos.mpr hd)]
  have hw : (a+1)*l^2 < (b+d)*l^2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  unfold uptake required
  constructor
  · exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  · field_simp
    linarith [mul_lt_mul_of_pos_left hv ha]

theorem solution_dispersion (a b d l : ℝ) (h : 0 < a+1) (g : 0 < b+d) :
    dispersion a b d l * ((a+1)*(b+d)) = (d-1)*(a-l)-(l+1)*(b-a) := by
  unfold dispersion
  field_simp
  ring

theorem solution_darcy (v p k : ℝ) (ht : p = -v) (hv : 0 < v) (hk : k ≠ 0) :
    v < -p*(1+k^2) := by
  rw [ht, neg_neg]
  nlinarith [mul_pos hv (sq_pos_of_ne_zero hk)]

/-- Elimination of both second-order mean transmission coefficients. -/
theorem solution_transmission (a h A I O : ℝ) (ha : 0 < a) (hh : 0 < h)
    (hA : h*A = -a) (hI : I-O = a/4)
    (hO : a*I+O = -(a^2-1)*A/2-a*(a-1)/4) :
    I/a+A/2+a/(4*(a+1)) = uptake a h := by
  unfold uptake
  have hp : 0 < a+1 := by positivity
  field_simp
  linear_combination 8*h*hI + 8*h*hO + 4*(a+1)*hA

end BioProblems.Proofs.HeleShawSpeed
