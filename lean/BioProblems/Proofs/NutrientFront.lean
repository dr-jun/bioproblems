import BioProblems.Statements.NutrientFront
open BioProblems.Statements.NutrientFront

namespace BioProblems.Proofs.NutrientFront

/- arXiv:2210.01359 · TW and radial evolution theorems, F1–F4, Remarks 5.2–5.3, Corollary Radial · https://arxiv.org/src/2210.01359 -/
theorem solution_radial (p q u v n : ℝ) :
    (u-n)*(p+q)-(p-n)*(u+v) = (p-n)*(q-v)-(p-u)*(n+q) := by ring

theorem solution_factor (p q u v n s y L M : ℝ)
    (hi : L*((n^2-1)*(p-n))=(s*y)^2*(p-u))
    (he : M*((n^2-1)*(q+n))=y^2*(q-v)) :
    (s*y)^2*((u-n)*(p+q)-(p-n)*(u+v)) =
      (p-n)*(n+q)*(n^2-1)*margin s L M := by
  unfold margin
  linear_combination (n+q)*hi - (p-n)*s^2*he

theorem solution_low (s L M : ℝ) (hs : s^2 ≤ 1) (hm : 0 < M)
    (he : M < 1/2) (hi : 1/2 < L) : margin s L M < 0 := by
  unfold margin
  linarith [mul_le_mul_of_nonneg_right hs hm.le]

theorem solution_growth (s a b c d : ℝ) (hi : b < a) (he : c < d) :
    margin s a c < margin s b d := by
  unfold margin
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr he.le)]

theorem solution_barrier (z t : ℝ) (hz : 0 < z) (hl : z < 2) (ht : 0 < t)
    (hu : t < 2) : t*(1-z)+z > 0 := by
  nlinarith [mul_pos ht (sub_pos.mpr hl),mul_pos hz (sub_pos.mpr hu)]

theorem solution_threshold (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictMonoOn f (Set.Ioi 0))
    (hn : f a < 0) (hp : 0 < f b) : ∃! r, split f r := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hab.le hc (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨hn.le,hp.le⟩)
  have h : 0 < r := ha.trans_le hr.1
  refine ⟨r,⟨h,he,?_,?_⟩,?_⟩
  · intro x hx hxr
    exact (hm hx h hxr).trans_eq he
  · intro x hx
    exact he.symm.trans_lt (hm h (h.trans hx) hx)
  · intro y hy
    exact hm.injOn hy.1 h (hy.2.1.trans he.symm)

theorem solution_order (f g : ℝ → ℝ) (a b : ℝ) (hf : split f a) (hg : split g b)
    (h : ∀ x, 0 < x → g x < f x) : a < b := by
  have pos := (hg.2.1.symm.trans_lt (h b hg.1))
  rcases lt_trichotomy a b with hab|hab|hab
  · exact hab
  · rw [← hab, hf.2.1] at pos
    exact (lt_irrefl _ pos).elim
  · exact (not_lt.mpr pos.le (hf.2.2.1 b hg.1 hab)).elim

theorem solution_stable_branch (a b c d : ℝ) (hb : 0 < b) (ha : b < a)
    (hc : c < d) (hd : d ≤ 1) : -(a*(1-c)) < -(b*(1-d)) := by
  nlinarith [mul_pos hb (sub_pos.mpr hc),mul_pos (sub_pos.mpr ha) (sub_pos.mpr (hc.trans_le hd))]

theorem solution_plane (s t p q : ℝ) :
    (s-t)*(p+q)+(s+1)*(t-p)=(s-t)*(q-1)-(1+t)*(p-s) := by ring

theorem solution_telescoping (n w a b : ℝ) :
    (a-b-w) - (a-b-(n-1)*w) = (n-2)*w := by ring

theorem solution_mode_three (w : ℝ) (hw : 0 < w) : (-2*w) < -w := by linarith

theorem solution_outer_flux (s i j : ℝ) (h : 0 < s) (hij : i < j) :
    s*j - s*i > 0 ∧ s*j - s*j = 0 := by
  exact ⟨sub_pos.mpr (mul_lt_mul_of_pos_left hij h), sub_self _⟩

theorem solution_large_radius : (15:ℝ)^2/(64^2*5) < (1/8:ℝ)^2 := by norm_num

theorem solution_plane_coefficient (s : ℝ) (hs : 0 < s) :
    (s^2-1)/(2*s^2*(s+1)^2)=(s-1)/(2*s^2*(s+1)) := by
  field_simp
  ring

theorem solution_comparison (f g : ℝ → ℝ) (a b : ℝ)
    (h : StrictAntiOn f (Set.Ioi 0)) (k : StrictMonoOn g (Set.Ioi 0))
    (hs : 0 < a) (ht : a < b) (s : ℝ) :
    margin s (f a) (g a) < margin s (f b) (g b) := by
  exact solution_growth s _ _ _ _ (h hs (hs.trans ht) ht) (k hs (hs.trans ht) ht)

theorem solution_interior_ode (p u n P z w : ℝ)
    (h : z = P*w) :
    P*(1-(p+u)*w)+P*(p+n+2-P)*w = P-(P+u-n-2)*z := by
  rw [h]
  ring

theorem solution_equilibrium_order (P Q a b : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (hx : 0 < P+a) (hy : 0 < Q+b) (h : a/P < b/Q) : Q/(Q+b) < P/(P+a) := by
  rw [div_lt_div_iff₀ hp hq] at h
  rw [div_lt_div_iff₀ hy hx]
  linarith

theorem solution_recurrence (p u v s x n : ℝ)
    (hp : 0 < p-n) (hs : 0 < s) (hx : 0 < x)
    (hu : u < p) (hv : 0 < n+v) :
    0 < (p-u)*(n+v)/((p-n)+(n+v))/(x+s) := by
  exact div_pos (div_pos (mul_pos (sub_pos.mpr hu) hv)
    (add_pos hp hv)) (add_pos hx hs)

theorem solution_telescope_sum (a : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (a (i+1) - a (i+2)) = a 1 - a (k+1) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [Finset.sum_range_succ, h]
    ring

theorem solution_far_factor (s : ℝ) (hs : 0 < s) :
    (s^2-1)/(2*s*(s+1)*(s+s^2))=(s-1)/(2*s^2*(s+1)) := by
  have h : 0 < s+s^2 := by positivity
  field_simp
  ring

theorem solution_linear_residual (z : ℝ) (i : ℝ → ℝ) (C : ℝ)
    (hz : 0 < z) (h : ∀ t, -C ≤ i t) :
    ∀ t, 0 < z*Real.exp (-C) ∧ z*Real.exp (-C) ≤ z*Real.exp (i t) := by
  intro t
  exact ⟨mul_pos hz (Real.exp_pos _),mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h t)) hz.le⟩

end BioProblems.Proofs.NutrientFront
