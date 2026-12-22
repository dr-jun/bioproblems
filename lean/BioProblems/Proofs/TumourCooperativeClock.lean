import BioProblems.Statements.TumourCooperativeClock

noncomputable section
namespace BioProblems.Proofs.TumourCooperativeClock
open BioProblems.Statements.TumourCooperativeClock

theorem solution_budget (r d h v y n : ℝ) (hv : 0<v) (hy : 0<y) :
    (r-d)*n+y*v*((h-r/y)*n/v-h*n/v) = -d*n := by
  field_simp; ring

theorem solution_switch (r b d x : ℝ) (hr : d<r) (hb : 0<b) (hx : 0≤x) :
    d<growth r b x ↔ b*d/(r-d)<x := by
  rw [growth,lt_div_iff₀ (by positivity),div_lt_iff₀ (sub_pos.mpr hr)]
  constructor <;> intro h <;> linarith

theorem solution_no_growth (r b d x : ℝ) (hr : r≤d) (hd : 0<d) (hb : 0<b)
    (hx : 0≤x) : growth r b x < d := by
  rw [growth,div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr hx,mul_pos hd hb]

theorem solution_clock (n v y r d h : ℝ) (hn : 0<n) (hv : 0<v) :
    ((r-d)*n)/(n/v) = v*(r-d) ∧ ((h-r/y)*n/v)/(n/v)=h-r/y := by
  constructor <;> field_simp

theorem solution_peak (u z h p : ℝ) (hh : 0<h) (hp : 0<p) (hz : 0<z)
    (he : u=cleavage h p z) : -h*p/(z+p)^2*u < 0 := by
  rw [he]
  unfold cleavage
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by nlinarith) (by positivity)) (by positivity)

theorem solution_critical_mass (n L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L)
    (h : MonotoneOn f (Set.Icc 0 L)) :
    (∀ t ∈ Set.Icc 0 L, 0 < n-f t) ↔ f L<n := by
  constructor
  · intro e; exact sub_pos.mp (e L (Set.right_mem_Icc.mpr hL))
  · intro e t ht; exact sub_pos.mpr ((h ht (Set.right_mem_Icc.mpr hL) ht.2).trans_lt e)

theorem solution_first_activation (n L : ℝ) (f : ℝ → ℝ) (hL : 0 < L)
    (h : ContinuousOn f (Set.Icc 0 L)) (h0 : f 0<n) (h1 : n≤f L) :
    ∃ t ∈ Set.Icc 0 L, f t=n :=
  intermediate_value_Icc hL.le h ⟨h0.le,h1⟩

theorem solution_depletion (h p z θ : ℝ) (hz : 0<z) (hp : 0<p) :
    (1+p/z)*(-cleavage h p z) = -h ∧
    (θ+1+p/z)*(-cleavage h p z) = -h-θ*cleavage h p z := by
  unfold cleavage
  constructor <;> field_simp; ring

theorem solution_allee (x a k : ℝ) :
    (k-x)*(x-a)=((k-a)/2)^2-(x-(k+a)/2)^2 := by ring

theorem solution_allee_unique (x a k : ℝ) :
    (k-x)*(x-a)=((k-a)/2)^2 ↔ x=(k+a)/2 := by
  rw [solution_allee]
  constructor
  · intro h
    have h0 : (x-(k+a)/2)^2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h; rw [h]; ring

theorem solution_extinction_budget (w n d : ℝ → ℝ) (x : ℝ) (a : ℝ)
    (hw : HasDerivAt w a x) (hn : HasDerivAt n (-a-d x) x) :
    HasDerivAt (fun v => w v+n v) (-d x) x := by
  convert hw.add hn using 1 <;> first | rfl | ring

end BioProblems.Proofs.TumourCooperativeClock
