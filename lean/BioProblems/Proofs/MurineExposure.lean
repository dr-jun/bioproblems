import BioProblems.Statements.MurineExposure

open BioProblems.Statements.MurineExposure

/- TrackBNine · 3CLM0, Eqs. 1–5, 10–17, Fig. 5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10552906.1/PMC10552906.1.xml -/
namespace BioProblems.Proofs.MurineExposure
noncomputable section

theorem solution_no_extinction (K v E : ℝ) (hK : 0 < K) (hv : 0 < v) (hh : v < K) :
    0 < logistic K (v/(K-v)*Real.exp E) ∧ logistic K (v/(K-v)*Real.exp E) < K := by
  have h : 0 < v/(K-v)*Real.exp E := by
    exact mul_pos (div_pos hv (sub_pos.mpr hh)) (Real.exp_pos E)
  unfold logistic
  constructor
  · exact div_pos (mul_pos hK h) (by linarith)
  · apply (div_lt_iff₀ (by linarith : 0 < 1+v/(K-v)*Real.exp E)).mpr
    linarith

theorem solution_flow (K z g : ℝ) (hz : 0 ≤ z) :
    K*(g*z)/(1+z)^2 = g*logistic K z*(1-z/(1+z)) := by
  unfold logistic
  field_simp
  ring

theorem solution_logit (K v : ℝ) (h : v < K) (hp : 0 < K) :
    logistic K (v/(K-v)) = v := by
  have ht : K-v ≠ 0 := (sub_pos.mpr h).ne'
  have eq : 1+v/(K-v) = K/(K-v) := by field_simp; ring
  unfold logistic
  rw [eq]
  field_simp

theorem solution_slope (K z : ℝ) (hK : 0 ≤ K) (hz : 0 ≤ z) :
    K*z/(1+z)^2 ≤ K/4 := by
  apply (div_le_iff₀ (by positivity : 0 < (1+z)^2)).mpr
  nlinarith [mul_nonneg hK (sq_nonneg (1-z))]

theorem solution_integral (r a b d h D H t : ℝ) :
    rate r a b (D*Real.exp (-d*t)) (H*Real.exp (-h*t)) =
    r-a*H*Real.exp (-h*t)-b*D*H*Real.exp (-(d+h)*t) := by
  rw [show -(d+h)*t = -d*t + -h*t by ring,Real.exp_add]
  unfold rate
  ring

theorem solution_injection (H x D y l : ℝ) (hy : 0 < y) (hx : 0 < x) (hl : 0 < l) :
    H + y * Real.exp (-l*(D+x)) < H + y * Real.exp (-l*D) := by
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ hy
  rw [Real.exp_lt_exp]
  nlinarith

theorem solution_bic (p n L M : ℝ) (hL : 0 < L) (h : L < M) :
    p * Real.log n - 2*Real.log M < p * Real.log n - 2*Real.log L := by
  linarith [Real.log_lt_log hL h]

theorem solution_cost_reversal :
    (1:ℝ)+0 < 3/5+3/5 ∧ objective (3/5) (3/5) < objective 1 0 := by
  norm_num [objective]

theorem solution_mesh (K T h L r err : ℝ)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (he : err ≤ L*h) (hr : r ≤ K*err/4) :
    T*r ≤ T*K*L*h/4 := by
  nlinarith [mul_le_mul_of_nonneg_left hr hT,
    mul_le_mul_of_nonneg_left he (mul_nonneg hT hK)]

end
end BioProblems.Proofs.MurineExposure
