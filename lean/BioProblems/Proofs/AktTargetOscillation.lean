import BioProblems.Statements.AktTargetOscillation

namespace BioProblems.Proofs.AktTargetOscillation

/- PMC2634840 · Table 1 rates v₁₁–v₁₅, Figs. 1B, 2–5, 7 and inline equation e001 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2634840/ -/
open BioProblems.Statements.AktTargetOscillation

theorem solution_mean (k g a b h m y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : a*m=k*h) (hy : b*y=g*m) :
    y=response k g a b h := by
  unfold response
  rw [eq_div_iff (by positivity)]
  calc y*(a*b) = a*(b*y) := by ring
       _ = g*(a*m) := by rw [hy]; ring
       _ = k*g*h := by rw [hm]; ring

theorem solution_gain (k g a b h u : ℝ) (hk : 0 < k) (hg : 0 < g)
    (ha : 0 < a) (hb : 0 < b) (hu : h < u) :
    response k g a b h < response k g a b u := by
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu (mul_pos hk hg)) (mul_pos ha hb)

theorem solution_convex_region (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    0 < 64*p^2*(48-5*p^4)/(16+p^4)^3 := by
  have h : p^4 ≤ 1 := pow_le_one₀ hp.le hu
  have k : 0 < 48-5*p^4 := by linarith
  positivity

theorem solution_saturation :
    hill (3-1/2)+hill (3+1/2)<2*hill 3 := by norm_num [hill]

theorem solution_positive_kernel (a b t : ℝ) (ht : 0 < t) (h : a ≠ b) :
    0 < kernel a b t := by
  unfold kernel
  rcases lt_or_gt_of_ne h with l|l
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) (by linarith)
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))) (by linarith)

theorem solution_kernel_equal (a t : ℝ) (ht : 0 < t) : 0 < t*Real.exp (-a*t) := by
  positivity

theorem solution_in_range_decrease :
    hill (2-1/10)+hill (2+1/10)<2*hill 2 ∧
    48-5*((19:ℝ)/10)^4 < 0 := by norm_num [hill]

theorem solution_peak_trough (H L c y : ℝ) (h : 2*c < L+y) (hy : y ≤ H) :
    c < (H+L)/2 := by linarith

theorem solution_amplitude (a b H L H' L' c : ℝ) (ha : 0 < a) (hb : a < b)
    (hp : 2*c < H+L) (hH : b*H ≤ (b-a)*c+a*H') (hL : b*L ≤ (b-a)*c+a*L') :
    (H+L)/2 < (H'+L')/2 := by
  apply lt_of_mul_lt_mul_left _ ha.le
  nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hp)]

end BioProblems.Proofs.AktTargetOscillation
