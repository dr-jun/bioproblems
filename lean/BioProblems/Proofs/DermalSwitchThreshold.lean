import BioProblems.Statements.DermalSwitchThreshold

noncomputable section
namespace BioProblems.Proofs.DermalSwitchThreshold
open BioProblems.Statements.DermalSwitchThreshold

theorem solution_residual {h f p q x : ℝ} (hh : 0 < h) (hf : 0 < f)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    (h+p)*(activation h f p q-x)=x*(threshold h f x q-p) := by
  unfold activation threshold
  field_simp
  ring

theorem solution_threshold {h f p q x : ℝ} (hh : 0 < h) (hf : 0 < f)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    activation h f p q = x ↔ threshold h f x q = p := by
  have e := solution_residual hh hf hp hq hx
  constructor
  · intro he
    rw [he,sub_self,mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hx.ne')
  · intro he
    rw [he,sub_self,mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))

theorem solution_origin {p q f : ℝ} : activation 0 f p q = 0 := by simp [activation]

theorem solution_fmod {h f x u v : ℝ} (hh : 0 < h) (hf : 0 < f) (hx : 0 < x)
    (hu : 0 < u) (huv : u < v) : threshold h f x u < threshold h f x v := by
  have hv := hu.trans huv
  unfold threshold
  apply mul_lt_mul_of_pos_left _ hh
  apply sub_lt_sub_right
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hf hx) (sub_pos.mpr huv)]

theorem solution_hill_substitution {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    threshold (2.36*t^16/(t^16+0.016)) (0.00066/(t^17+0.002)) (t^10) q =
      ridge t (0.00066/q) := by
  unfold threshold ridge
  field_simp
  ring

theorem solution_zero_mode (a b c u v : ℝ) :
    characteristic a b c u v 0 = a*b*c*(1-u-v) := by unfold characteristic; ring

theorem solution_stable_test {a b c u v z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v < 1) (hz : 0 ≤ z) :
    0 < characteristic a b c u v z := by
  have hi : 0 < a*b*c*(1-u-v) := by
    have hj : 0 < 1-u-v := by linarith
    positivity
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < 1-v := by linarith
  have he : characteristic a b c u v z = a*b*c*(1-u-v) +
      z*(a*b+a*c*(1-u)+b*c*(1-v))+z^2*(a+b+c)+z^3 := by
    unfold characteristic
    ring
  rw [he]
  positivity

theorem solution_extra_regime :
    ridge 0 (99/500) < 1/50 ∧ 1/50 < ridge (3/5) (99/500) ∧
    ridge (3/4) (99/500) < 1/50 ∧ 1/50 < ridge (9/10) (99/500) ∧
    ridge 1 (99/500) < 1/50 := by norm_num [ridge]

theorem solution_four :
    ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 1 ∧
    ridge a (99/500) = 1/50 ∧ ridge b (99/500) = 1/50 ∧
    ridge c (99/500) = 1/50 ∧ ridge d (99/500) = 1/50 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := solution_extra_regime
  have hc : ContinuousOn (fun t => ridge t (99/500)) (Set.Ici 0) := by
    unfold ridge
    apply ContinuousOn.mul
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => by positivity
    · apply ContinuousOn.sub _ (by fun_prop)
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
        have : 0 ≤ t := ht
        positivity
  obtain ⟨a,⟨al,ar⟩,ea⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 3/5)
    (hc.mono fun _ h => h.1) ⟨h0.le,h1.le⟩
  obtain ⟨b,⟨bl,br⟩,eb⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ)/5 ≤ 3/4)
    (hc.mono fun _ h => le_trans (by norm_num) h.1) ⟨h2.le,h1.le⟩
  obtain ⟨c,⟨cl,cr⟩,ec⟩ := intermediate_value_Icc (by norm_num : (3:ℝ)/4 ≤ 9/10)
    (hc.mono fun _ h => le_trans (by norm_num) h.1) ⟨h2.le,h3.le⟩
  obtain ⟨d,⟨dl,dr⟩,ed⟩ := intermediate_value_Icc' (by norm_num : (9:ℝ)/10 ≤ 1)
    (hc.mono fun _ h => le_trans (by norm_num) h.1) ⟨h4.le,h3.le⟩
  change ridge a _ = _ at ea
  change ridge b _ = _ at eb
  change ridge c _ = _ at ec
  change ridge d _ = _ at ed
  refine ⟨a,b,c,d,lt_of_le_of_ne al ?_,lt_of_lt_of_le (lt_of_le_of_ne ar ?_) bl,
    lt_of_lt_of_le (lt_of_le_of_ne br ?_) cl,lt_of_lt_of_le (lt_of_le_of_ne cr ?_) dl,
    lt_of_le_of_ne dr ?_,ea,eb,ec,ed⟩
  all_goals intro e; subst_vars; linarith

theorem solution_majorant (t : ℝ) :
    (59/25)*t^6*(1-t^10) < 16*(t^16+2/125) := by
  let z : ℝ := 547/1000
  have hz : 0 < z := by unfold z; norm_num
  have h : 0 ≤ (t^2-z)^2*(3*t^12+6*t^10*z+9*t^8*z^2+12*t^6*z^3+
      15*t^4*z^4+10*t^2*z^5+5*z^6) := by positivity
  unfold z at h
  linarith [show 0 ≤ t^6 by positivity]

theorem solution_no_high_at_16 {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    ridge t w < 16 := by
  have he : (t^17+1/500)/(t^17+1/500+w) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  unfold ridge
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show (t^17+1/500)/(t^17+1/500+w)-t^10 ≤ 1-t^10 by linarith) (by positivity))
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact solution_majorant t

theorem solution_parameter_file :
    10 < ridge (3/4) (33/50000) ∧ ridge (3/4) (33/50000) < 16 := by
  norm_num [ridge]

end BioProblems.Proofs.DermalSwitchThreshold
