import BioProblems.Statements.HolidayBarrier
open BioProblems.Statements.HolidayBarrier

namespace BioProblems.Proofs.HolidayBarrier

/- arXiv:2502.09392v3 · Theorem 1, Eqs 9–19, bioRxiv v3 p. 15 and arXiv v3 final Euler comparison · https://arxiv.org/src/2502.09392v3 -/
open Set
theorem solution_system (l a x y s b u : ℝ) :
    sens l x y u - sens l s b 1 + 6*(b-y) - a*(res l s b-res l x y) =
    rowA l a x y s b * barrier a x y s b + rowD l a x y s b*(b-y)
      + 2*(1-u)*(1-x-l*y)*x ∧
    res l s b-res l x y = l*b*barrier a x y s b + rowC l a x y b*(b-y) := by
  unfold sens res rowA rowD rowC barrier; constructor <;> ring
theorem solution_box (l a x y s b : ℝ) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : x+y ≤ 13/50)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hn' : s+b ≤ 13/50) :
    0 ≤ rowA l a x y s b+3 ∧ 0 ≤ rowD l a x y s b ∧
    rowA l a x y s b+3+rowD l a x y s b ≤ 9 ∧
    0 ≤ l*b ∧ 0 ≤ rowC l a x y b+3 ∧ l*b+(rowC l a x y b+3) ≤ 9 := by
  have hL : 0 ≤ l := by linarith
  have hA : 0 ≤ a := by linarith
  have hxy : x+l*y ≤ 26/50 := by nlinarith
  have hxy' : l*x+y ≤ 26/50 := by nlinarith
  have hal : 0 ≤ l*a-1 ∧ l*a-1 ≤ 3 := by constructor <;> nlinarith
  have hv : 0 ≤ a*b*(l*a-1) ∧ a*b*(l*a-1) ≤ 6*(13/50) := by
    have hab : a*b ≤ 26/50 := by nlinarith
    exact ⟨mul_nonneg (by positivity) hal.1,by nlinarith [mul_le_mul_of_nonneg_left hal.2 (show 0 ≤ a*b by positivity)]⟩
  have hs' : -(13/50) ≤ s*(a-l) ∧ s*(a-l) ≤ 13/50 := by constructor <;> nlinarith
  have hm : (1+l)*(x+y) ≤ 39/50 := by nlinarith
  have hd : -4 ≤ a*((1+l)*(x+y)-2) ∧ a*((1+l)*(x+y)-2) ≤ 0 := by
    have he : 0 ≤ (1+l)*(x+y) := by positivity
    constructor <;> nlinarith [mul_nonneg hA he,mul_le_mul_of_nonneg_left hm hA]
  have hab : a*l*b ≤ 4*(13/50) := by nlinarith [mul_le_mul_of_nonneg_right hal.2 hb]
  have hd' : 0 ≤ b*(l*a-1) ∧ b*(l*a-1) ≤ 39/50 := by
    exact ⟨mul_nonneg hb hal.1, by nlinarith [mul_le_mul_of_nonneg_left hal.2 hb]⟩
  have hbl : l*b ≤ 26/50 := by nlinarith
  have h0 : 0 ≤ a*l*b := by positivity
  unfold rowA rowD rowC
  refine ⟨?_,?_,?_,by positivity,?_,?_⟩ <;> nlinarith
theorem solution_force (l x y u : ℝ) (hl : l ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : x+y ≤ 13/50) (hu : u ≤ 1) : 0 ≤ 2*(1-u)*(1-x-l*y)*x := by
  have hp : 0 ≤ 1-x-l*y := by nlinarith
  have : 0 ≤ 1-u := by linarith
  positivity
theorem solution_growth (l s b : ℝ) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hs : 0 ≤ s) (hs' : s ≤ 1/20) (hb : 1/5 ≤ b) (hn : s+b ≤ 101/400) :
    27/1000 ≤ sens l s b 1 + res l s b := by
  have hh : 89/200 ≤ 3/4-l*s-b := by nlinarith
  have hw : 0 ≤ (s+l*b)*s := by
    have : 0 < l := by linarith
    have : 0 < b := by linarith
    positivity
  unfold sens res
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ b by linarith)]
theorem solution_deadline (N : ℝ → ℝ) (h : ContinuousOn N (Icc 0 (1/10)))
    (hi : N 0 = 1/4) (hf : 1/4+27/1000*(1/10) ≤ N (1/10)) :
    ∃ t ∈ Icc (0:ℝ) (1/10), N t = 101/400 := by
  exact intermediate_value_Icc (by norm_num) h ⟨by rw [hi]; norm_num,by linarith⟩
theorem solution_positive (T : ℝ) (hT : 0 ≤ T) (he : T ≤ 1/10)
    (W Z : ℝ → ℝ) (hw : ContinuousOn W (Icc 0 T)) (hz : ContinuousOn Z (Icc 0 T))
    (dw : dominates T W Z W) (dz : dominates T W Z Z) :
    ∀ t ∈ Icc 0 T, 0 ≤ W t ∧ 0 ≤ Z t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) (hw.inf hz)
  let m := min (W t) (Z t)
  suffices 0 ≤ m by
    intro r hr
    exact le_min_iff.mp (le_trans this (hm hr))
  by_contra! hn
  have aux (v : ℝ → ℝ) (dv : dominates T W Z v) : m < v t := by
    obtain ⟨f,g,hf,hg,bd,hv⟩ := dv t ht
    have sub : Icc 0 t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
    have cint := (hf.mul (hw.mono sub)).add (hg.mul (hz.mono sub))
    have hlo : (∫ _ in (0:ℝ)..t, 9*m) ≤ ∫ r in (0:ℝ)..t, (f r * W r + g r * Z r) := by
      apply intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        (cint.intervalIntegrable_of_Icc ht.1)
      intro r hr
      obtain ⟨h1,h2,h3⟩ := bd r hr
      have h4 : m ≤ min (W r) (Z r) := hm (sub hr)
      obtain ⟨h5,h6⟩ := le_min_iff.mp h4
      change 9*m ≤ f r * W r + g r * Z r
      linarith only [mul_le_mul_of_nonneg_left h5 h1,mul_le_mul_of_nonneg_left h6 h2,mul_le_mul_of_nonpos_right h3 hn.le]
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hlo
    have htt := ht.2
    exact lt_of_lt_of_le (by nlinarith [mul_neg_of_pos_of_neg (show 0 < 1-9*t by linarith) hn] : m < t*(9*m)) (hlo.trans hv)
  exact (lt_irrefl m) (lt_min (aux W dw) (aux Z dz))
theorem solution_first_hit (a x y s b t : ℝ) (ha : 1 ≤ a)
    (hw : 0 ≤ Real.exp (3*t)*barrier a x y s b) (hz : 0 ≤ Real.exp (3*t)*(b-y))
    (h : s+b = 101/400) : ¬ x+y < 101/400 := by
  have h1 := nonneg_of_mul_nonneg_right hw (Real.exp_pos _)
  have h2 := nonneg_of_mul_nonneg_right hz (Real.exp_pos _)
  unfold barrier at h1
  nlinarith [mul_le_mul_of_nonneg_right ha h2]
theorem solution_euler (l x y : ℝ) (hx : 0 < x) (h : x+l*y < 1) :
    sens l x y 1 - sens l x y 0 = -2*(1-x-l*y)*x ∧ sens l x y 1 - sens l x y 0 < 0 := by
  have h1 : 0 < 1-x-l*y := by linarith
  unfold sens
  constructor <;> nlinarith
theorem solution_global_bound (T U : ℝ) (hT : 0 ≤ T) (hd : T ≤ 1/10)
    (S R x y : ℝ → ℝ)
    (hit : S T + R T = 101/400) (pre : ∀ t ∈ Ico 0 U, x t + y t < 101/400)
    (W Z : ℝ → ℝ)
    (defW : W T = Real.exp (3*T)*barrier (2-6*T) (x T) (y T) (S T) (R T))
    (defZ : Z T = Real.exp (3*T)*(R T - y T))
    (hw : ContinuousOn W (Icc 0 T)) (hz : ContinuousOn Z (Icc 0 T))
    (dom : T < U → dominates T W Z W ∧ dominates T W Z Z) : U ≤ T := by
  by_contra! hu
  obtain ⟨dw,dz⟩ := dom hu
  obtain ⟨a,b⟩ := solution_positive T hT hd W Z hw hz dw dz T (right_mem_Icc.mpr hT)
  rw [defW] at a
  rw [defZ] at b
  exact solution_first_hit _ _ _ _ _ _ (by linarith : 1 ≤ 2-6*T) a b hit (pre T ⟨hT,hu⟩)

end BioProblems.Proofs.HolidayBarrier
