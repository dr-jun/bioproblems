import BioProblems.Statements.EpithelialTranslation

namespace BioProblems.Proofs.EpithelialTranslation
open BioProblems.Statements.EpithelialTranslation

open Real Filter
open scoped Topology

theorem solution_exp (k y : ℝ) :
    HasDerivAt (fun u : ℝ => exp (k*u)) (k*exp (k*y)) y := by
  simpa [mul_comm] using ((hasDerivAt_id' y).const_mul k).exp

theorem solution_kernel (k r y : ℝ) (hr : 0 < r) :
    HasDerivAt (waveK k r) (waveD k r y) y := by
  have er := solution_exp r y
  unfold waveK waveD
  by_cases h : k = r
  · simp only [if_pos h]
    convert! ((((hasDerivAt_id' y).sub_const (1/r)).mul er).div_const (2*r)) using 1
    field_simp
    ring
  · simp only [if_neg h]
    convert! (((solution_exp k y).sub (er.const_mul (k/r))).div_const (k^2-r^2)) using 1
    field_simp

theorem solution_resolvent (k r y : ℝ) (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (waveD k r) (r^2*waveK k r y+exp (k*y)) y := by
  have er := solution_exp r y
  unfold waveD waveK
  by_cases h : k = r
  · subst k
    simp only [if_true]
    convert! (((hasDerivAt_id' y).mul er).div_const 2) using 1
    field_simp
    ring
  · have hn : k^2-r^2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h)
    simp only [if_neg h]
    convert! ((((solution_exp k y).const_mul k).sub (er.const_mul k)).div_const (k^2-r^2)) using 1
    field_simp
    ring

theorem solution_trace (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    waveK k r 0 = -1/(r*(k+r)) ∧ waveD k r 0 = 0 := by
  by_cases h : k = r
  · subst k
    simp [waveK,waveD]
    field_simp
    ring
  · have hn : k^2-r^2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h)
    simp [waveK,waveD,h]
    field_simp
    ring

theorem solution_decay (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    Tendsto (waveK k r) atBot (𝓝 0) := by
  have er : Tendsto (fun y : ℝ => exp (r*y)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr tendsto_id)
  have ek : Tendsto (fun y : ℝ => exp (k*y)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr tendsto_id)
  unfold waveK
  by_cases h : k = r
  · have hy : Tendsto (fun y : ℝ => y*exp (r*y)) atBot (𝓝 0) := by
      have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr).comp
        (tendsto_neg_atBot_atTop (G := ℝ))
      simpa [Function.comp_def] using hp.neg
    have hl := (hy.sub (er.const_mul (1/r))).div_const (2*r)
    simpa [h,sub_mul] using hl
  · simpa [h] using (ek.sub (er.const_mul (k/r))).div_const (k^2-r^2)

theorem solution_travelling (m r z i : ℝ) (hm : 0 < m) (hr : 0 < r) :
    (∀ y, HasDerivAt (frontV m r z i) (frontD m r z i y) y) ∧
    (∀ y, HasDerivAt (frontD m r z i)
      (r^2*frontV m r z i y+(2*z*exp (2*y)-i*exp y)/m) y) ∧
    m*frontD m r z i 0=z ∧
    frontV m r z i 0=z/(m*(2+r))+i/(m*r*(1+r)) ∧
    Tendsto (frontV m r z i) atBot (𝓝 0) := by
  obtain ⟨k1,d1⟩ := solution_trace 1 r one_pos hr
  obtain ⟨k2,d2⟩ := solution_trace 2 r (by norm_num) hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y
    exact ((solution_exp r y).const_mul (z/(m*r))).add
      ((((solution_kernel 2 r y hr).const_mul (2*z)).sub
        ((solution_kernel 1 r y hr).const_mul i)).div_const m)
  · intro y
    convert! (((solution_exp r y).const_mul r).const_mul (z/(m*r))).add
      ((((solution_resolvent 2 r y (by norm_num) hr).const_mul (2*z)).sub
        ((solution_resolvent 1 r y one_pos hr).const_mul i)).div_const m) using 1
    unfold frontV
    rw [one_mul y]
    ring
  · simp only [frontD,d1,d2,mul_zero,exp_zero,mul_one,sub_zero,zero_div,add_zero]
    field_simp
  · simp only [frontV,k1,k2,mul_zero,exp_zero,mul_one]
    field_simp
    ring
  · have he : Tendsto (fun y : ℝ => exp (r*y)) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr tendsto_id)
    unfold frontV
    simpa using (he.const_mul (z/(m*r))).add
      ((((solution_decay 2 r (by norm_num) hr).const_mul (2*z)).sub
        ((solution_decay 1 r one_pos hr).const_mul i)).div_const m)

theorem solution_resonance : (4:ℝ)-2^2=0 ∧ (1:ℝ)-1^2=0 ∧
    frontV 1 1 (-1) 1 0 = 1/6 ∧ frontV 1 2 (-1) 1 0 = -1/12 := by
  norm_num [frontV,waveK]

theorem solution_physical (μ ξ z i : ℝ) (hm : 0 < μ) (hf : 0 < ξ) :
    ∃ (v w : ℝ → ℝ) (c : ℝ), (∀ y, HasDerivAt v (w y) y) ∧
      (∀ y, HasDerivAt w ((ξ*v y + 2*z*exp (2*y)-i*exp y)/(2*μ)) y) ∧
      2*μ*w 0=z ∧ Tendsto v atBot (𝓝 0) ∧ v 0=c ∧
      (∀ t, HasDerivAt (fun s : ℝ => c*s) (v 0) t) := by
  let r := √(ξ/(2*μ))
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2=ξ/(2*μ) := Real.sq_sqrt (by positivity)
  obtain ⟨h1,h2,h3,_,h5⟩ := solution_travelling (2*μ) r z i (by positivity) hr
  refine ⟨frontV (2*μ) r z i,frontD (2*μ) r z i,frontV (2*μ) r z i 0,
    h1,?_,h3,h5,rfl,?_⟩
  · intro y
    convert! h2 y using 1
    rw [hs]
    ring
  · intro t
    simpa using (hasDerivAt_id' t).const_mul (frontV (2*μ) r z i 0)

end BioProblems.Proofs.EpithelialTranslation
