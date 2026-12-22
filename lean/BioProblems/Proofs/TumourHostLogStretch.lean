import BioProblems.Statements.TumourHostLogStretch

noncomputable section
namespace BioProblems.Proofs.TumourHostLogStretch
open BioProblems.Statements.TumourHostLogStretch

theorem solution_interface (k m g c : ℝ) (hk : 0<k) (hm : 0 < m) :
    3*k*(c-g) = -4*m*c ↔ c=strain k m g := by
  rw [strain,eq_div_iff (by positivity : 3*k+4*m≠0)]
  constructor <;> intro e <;> linarith

theorem solution_host (k m n g : ℝ) (hk : 0<k) (hm : 0 < m) (hn : m<n) (hg : 0<g) :
    strain k n g < strain k m g ∧ load k m g < load k n g := by
  have hp := hm.trans hn
  have h := mul_pos (show 0<k*k*g by positivity) (sub_pos.mpr hn)
  unfold load strain
  constructor
  · exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  · rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem solution_stop (b k m g : ℝ) (hk : 0<k) (hm : 0 < m) :
    0<1-b*load k m g ↔ 4*m*(3*b*k*g-1)<3*k := by
  unfold load strain
  rw [sub_pos,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)]
  constructor <;> intro e <;> linarith

theorem solution_log (f : ℝ → ℝ) (x a z : ℝ) (hx : HasDerivAt f a x) :
    HasDerivAt (fun t => gap z (f t)) (-a*gap z (f x)) x := by
  unfold gap
  have h := (hx.neg.exp.const_mul z)
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem solution_size (z a b : ℝ) (hz : 0<z) :
    gap z a < gap z b ↔ b<a := by
  unfold gap
  rw [mul_lt_mul_iff_right₀ hz,Real.exp_lt_exp,neg_lt_neg_iff]

theorem solution_no_hard_cutoff (k m g : ℝ) (hk : 0<k) (hm : 0 < m) (hg : 0<g) :
    0<strain k m g := by unfold strain; positivity


theorem solution_trial_cost (g a b c : ℝ) (ha : 0<a) (hb : 0<b) :
    a*(c-g)^2+b*(c-1)^2 =
      (a+b)*(c-(a*g+b)/(a+b))^2 + (a*b/(a+b))*(g-1)^2 := by
  field_simp
  ring

theorem solution_volume (g a b v e : ℝ) (hg : 1<g) (ha : 0<a) (hb : 0<b)
    (hl : a*(v-g)^2 ≤ e) (hm : e ≤ a*b/(a+b)*(g-1)^2) :
    1<v ∧ v<2*g-1 := by
  have hp : 0<(g-1)^2 := by exact sq_pos_of_pos (sub_pos.mpr hg)
  have hk : a*b/(a+b)<a := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos ha]
  have hs := (hl.trans hm).trans_lt (mul_lt_mul_of_pos_right hk hp)
  have H := lt_of_mul_lt_mul_left hs ha.le
  constructor
  · by_contra! ht
    nlinarith [sq_nonneg (v-1),mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hg.le)]
  · by_contra! ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤v-1 by linarith)]

theorem solution_variable_trial (g h b c : ℝ) (hh : 0<h) (hb : 0<b) :
    h*c^2-2*c+g+b*(c-1)^2 =
    (h+b)*(c-(1+b)/(h+b))^2+g+b-(1+b)^2/(h+b) := by
  field_simp
  ring

theorem solution_variable_bound (g h b v e : ℝ) (hg : 1<g)
    (hc : b+2-1/g < (1+b)^2/(h+b)) (hl : (v-g)^2/g ≤ e)
    (hu : e ≤ g+b-(1+b)^2/(h+b)) : 1<v := by
  have h₁ : 0<g := by linarith
  have hs : (v-g)^2/g < g-2+1/g := by linarith
  field_simp at hs
  by_contra! hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hg.le),sq_nonneg (1-v)]

theorem solution_host_energy (a b x y f g : ℝ) (hab : a<b)
    (ha : f+a*x≤g+a*y) (hb : g+b*y≤f+b*x) : y≤x := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]

end BioProblems.Proofs.TumourHostLogStretch
