import BioProblems.Statements.StemMatrixContact

namespace BioProblems.Proofs.StemMatrixContact

/- PMC5834609 · Atomic force microscopy characterization, Eqs. (1)–(2) and tissue integration results · https://pmc.ncbi.nlm.nih.gov/articles/PMC5834609/ -/
open BioProblems.Statements.StemMatrixContact

theorem solution_depth (x y : ℝ) (hx : 0 ≤ x) (hy : y < 1) (h : x < y) :
    depth x (logterm x) < depth y (logterm y) := by
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have a : 1 ≤ (1+x)/(1-x) := (le_div_iff₀ hx').mpr (by linarith)
  have b : (1+x)/(1-x) < (1+y)/(1-y) :=
    (div_lt_div_iff₀ hx' hy').mpr (by nlinarith)
  have l : logterm x < logterm y :=
    div_lt_div_of_pos_right (Real.log_lt_log (by linarith) b) (by norm_num)
  have k : 0 ≤ logterm x := div_nonneg (Real.log_nonneg a) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.le k)
    (mul_lt_mul_of_pos_left l (by linarith : 0 < y))

theorem solution_derivative (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt logterm (1/(1-x^2)) x := by
  have h : 0 < 1-x := by linarith
  have a := (((((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1)
    h.ne').log (show (1+x)/(1-x) ≠ 0 by positivity)).div_const 2)
  convert a using 1 <;> try rfl
  simp only [Pi.div_apply]
  rw [show 1-x^2=(1-x)*(1+x) by ring]
  field_simp
  ring

theorem solution_slope (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (fun z => bracket z (logterm z))
      (2*x*(logterm x+x/(1-x^2))) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_add 1).mul
    (solution_derivative x hx hu)).sub (hasDerivAt_id' x)
  convert h using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,mul_one,Pi.pow_apply]
  have a : 0 < 1-x^2 := by nlinarith
  field_simp
  ring

theorem solution_inverse (r e v x l : ℝ) (hr : 0 < r)
    (hv : 0 < 1-v^2) (hb : 0 < bracket x l) :
    force r e v x l * (1-v^2)/(r^2*bracket x l) = e := by
  unfold force
  field_simp

theorem solution_same_load (r e v u x l : ℝ) (hv : 0 < 1-v^2) (hu : 0 < 1-u^2) :
    force r (e*(1-u^2)/(1-v^2)) u x l = force r e v x l := by
  unfold force
  field_simp

theorem solution_zero (r e v : ℝ) : force r e v 0 (logterm 0)=0 := by
  simp [force,bracket,logterm]

end BioProblems.Proofs.StemMatrixContact
