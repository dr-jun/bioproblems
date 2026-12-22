import BioProblems.Statements.TumorSignalBalance
open BioProblems.Statements.TumorSignalBalance

namespace BioProblems.Proofs.TumorSignalBalance

/- PMC3930754 · Eqs. 1–6, Fig. 3 and tissue model · https://pmc.ncbi.nlm.nih.gov/articles/PMC3930754/ -/
theorem solution_signal_difference (A d q x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    direct A d q x - direct A d q y = (y-x)*(A/(x*y)+d) := by
  unfold direct
  field_simp
  ring

theorem solution_suppression (A d q x y : ℝ) (ha : 0 ≤ A) (hd : 0 < d)
    (hx : 0 < x) (hxy : x < y) : direct A d q y < direct A d q x := by
  have hy : 0 < y := by linarith
  apply sub_pos.mp
  rw [solution_signal_difference _ _ _ _ _ hx hy]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

theorem solution_promotion (A d q x y : ℝ) (ha : 0 ≤ A) (hd : 0 < d)
    (hx : 0 < x) (hxy : x < y) :
    direct A d q (1/x) < direct A d q (1/y) := by
  exact solution_suppression _ _ _ _ _ ha hd (one_div_pos.mpr (lt_trans hx hxy))
    (one_div_lt_one_div_of_lt hx hxy)

theorem solution_sign (A d q x : ℝ) (hx : 0 < x) :
    0 < direct A d q x ↔ d*x^2+q*x < A := by
  unfold direct
  rw [sub_pos,lt_sub_iff_add_lt,lt_div_iff₀ hx]
  constructor <;> intro h <;> nlinarith

theorem solution_exchange (D p q b r k : ℝ) (h : 0 < p+q) :
    k*(D/(p+q)-b)*p + k*(D/(p+q)-r)*q + k*(b*p+r*q-D) = 0 := by
  field_simp
  ring

theorem solution_binding (k b r : ℝ) :
    binding k b r = binding k r b := by unfold binding; ring

theorem solution_receptor (b r a k : ℝ) (hp : 0 < a+k*b) :
    a*(r-b)-k*b*b=0 ↔ b = a*r/(a+k*b) := by
  rw [eq_div_iff hp.ne']
  constructor <;> intro h <;> nlinarith

theorem solution_exponent_order (A d q x y g : ℝ) (ha : 0 ≤ A) (hd : 0 < d)
    (hx : 0 < x) (hxy : x < y) (hg : 0 < g) :
    direct A d q (y^g) < direct A d q (x^g) ∧
    direct A d q (x^(-g)) < direct A d q (y^(-g)) := by
  have h0 := Real.rpow_pos_of_pos hx g
  have hu := Real.rpow_lt_rpow hx.le hxy hg
  constructor
  · exact solution_suppression _ _ _ _ _ ha hd h0 hu
  · rw [Real.rpow_neg hx.le,Real.rpow_neg (lt_trans hx hxy).le]
    simpa only [one_div] using solution_promotion _ _ q _ _ ha hd h0 hu

theorem solution_zero_exponent (A d q x y : ℝ) :
    direct A d q (x^(0:ℝ)) = direct A d q (y^(0:ℝ)) := by simp

end BioProblems.Proofs.TumorSignalBalance
