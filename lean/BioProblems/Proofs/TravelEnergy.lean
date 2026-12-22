import BioProblems.Statements.TravelEnergy
open BioProblems.Statements.TravelEnergy

namespace BioProblems.Proofs.TravelEnergy

/- 1910.10425 · nq_nu, end-con, main_thm (i)–(ii), finite-time estimates and contraction · https://arxiv.org/src/1910.10425 -/
theorem solution_wave (n m b q s : ℝ) (hs : s ≠ 0) (h : s^2+q*s=b) :
    (n-m)*(n-b)/s+s*(n-m)+n*(q+(m-n)/s)-m*q=0 := by
  rw [← h]
  field_simp
  ring

theorem solution_reflection (nt nqxx nqx qt nx : ℝ)
    (h : nt-nqx=nqxx) (k : qt-nx=0) :
    nt-nqx=nqxx ∧ -qt-(-nx)=0 := by constructor <;> linarith

theorem solution_reflection_counter : (1:ℝ)-(-1) ≠ 0 ∧ -(1:ℝ)-(-1)=0 := by norm_num

theorem solution_window (δ e l h : ℝ) (hh : 0 < h) (hd : h < δ) (he : 0 < e)
    (hl : e/h < l) (hu : l < h) : e/δ < l ∧ l < δ := by
  exact ⟨(div_lt_div_of_pos_left he hh hd).trans hl,hu.trans hd⟩

theorem solution_shift_bound (q e E : ℝ) (hq : q^2/2 ≤ e)
    (he : e ≤ E) : q^2 ≤ 2*E := by linarith

theorem solution_kernel (M N B r : ℝ) (hm : 0 ≤ M)
    (hr : B*(2*r^2+4*r) ≤ 1/2) (h : M ≤ N+B*(2*r^2+4*r)*M) : M ≤ 2*N := by
  linarith [mul_le_mul_of_nonneg_right hr hm]

theorem solution_mesh (M : ℕ → ℝ) (h : ∀ i, M (i+1) ≤ 2*M i) :
    ∀ i, M i ≤ 2^i*M 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    linarith [h i]

theorem solution_interpolation (M a b : ℝ) :
    2*M*a*b ≤ b^2/2+2*M^2*a^2 := by nlinarith [sq_nonneg (b-2*M*a)]

theorem solution_energy (e u v b F M : ℝ)
    (he : e + 2*b^2 ≤ 2*F*b+2*v*b)
    (hf : F^2 ≤ M*u+b^2/4) :
    e+b^2/4 ≤ 2*M*u+2*v^2 := by
  nlinarith [sq_nonneg (2*F-b),sq_nonneg (2*v-b),sq_nonneg b]

theorem solution_barrier (r q : ℝ) : -(q^2/4) ≤ r^2+q*r := by
  nlinarith [sq_nonneg (2*r+q)]

theorem solution_positive (n L a b : ℝ) (hn : 0 < n)
    (h : L-a-b ≤ Real.log n) : 0 < Real.exp (L-a-b) ∧ Real.exp (L-a-b) ≤ n := by
  exact ⟨Real.exp_pos _, (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hn)⟩

theorem solution_compatible_overrun (d ε E F C : ℝ)
    (h : ε^2*d ≤ F+C*E+1) (hf : 0 ≤ F) :
    max 0 (ε^2*d-C*E-1) ≤ F := by
  apply max_le hf
  linarith

open MeasureTheory
theorem solution_ac_bound (E : ℝ → ℝ) (K T : ℝ) (hT : 0 ≤ T)
    (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv E t ≤ K*E t) :
    E T ≤ E 0 * Real.exp (K*T) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(K*t))
  have hg : AbsolutelyContinuousOnInterval g 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold g
    fun_prop
  have hneg : 0 ≤ ∫ t in (0:ℝ)..T, -(deriv E t*g t+E t*deriv g t) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hT
    filter_upwards [hd] with t ht
    have hder : deriv g t = g t * (-K) := by
      have hh := (((hasDerivAt_id' t).const_mul K).neg.exp).deriv
      simpa [g] using hh
    change 0 ≤ -(deriv E t*g t+E t*deriv g t)
    rw [hder]
    have hp : 0 < g t := Real.exp_pos _
    linarith [mul_le_mul_of_nonneg_right ht hp.le]
  rw [intervalIntegral.integral_neg, hE.integral_deriv_mul_eq_sub hg] at hneg
  have hx : E T*g T ≤ E 0*g 0 := by linarith
  simp only [g, mul_zero, Real.exp_zero, div_one, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact (div_le_iff₀ (Real.exp_pos _)).mp hx

end BioProblems.Proofs.TravelEnergy
