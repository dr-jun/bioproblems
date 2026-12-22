import BioProblems.Statements.PrognosticScoreMixtures
open BioProblems.Statements.PrognosticScoreMixtures

namespace BioProblems.Proofs.PrognosticScoreMixtures

/- PMC5697800 · §§3–5, Assumptions 1–2, Theorems 1–3, Corollaries 1–3, (1)–(5) and simulation density · https://pmc.ncbi.nlm.nih.gov/articles/PMC5697800/ -/
theorem solution_score {ι : Type*} (w S h : ι → ℝ) (A : Finset ι) (b : ℝ)
    (hw : (∑ i ∈ A, w i * S i) ≠ 0) (hh : ∀ i ∈ A, h i = b) :
    (∑ i ∈ A, w i*S i*h i)/(∑ i ∈ A, w i*S i) = b := by
  rw [div_eq_iff hw, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => by rw [hh i hi])
theorem solution_mixture (f S c n : ℝ) (_hs : 0 < S) (hf : f = c*n) :
    f/S = c*(n/S) := by rw [hf, mul_div_assoc]
theorem solution_baseline (n S m : ℝ) (hs : 0 < S) :
    n/S = m ↔ n-S*m=0 := by
  rw [div_eq_iff hs.ne',sub_eq_zero,mul_comm m]
theorem solution_correction (a b x n S : ℝ) (hn : 0 < n) (hs : 0 < S) :
    a*b*x = (a*b*(n/S))*(x/(n/S)) := by field_simp
theorem solution_ratio (a b x y u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hv : 0 < v) :
    (a*x)/(b*y)=(a*u)/(b*v) ↔ x*v=u*y := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    apply mul_left_cancel₀ (show a*b ≠ 0 by positivity)
    linear_combination h
  · intro h
    linear_combination a*b*h
theorem solution_exponential (a t : ℝ) :
    HasDerivAt (surv a) (-a*surv a t) t := by
  unfold surv
  convert ((hasDerivAt_id' t).const_mul a).neg.exp using 1
  · rfl
  · simp only [Pi.neg_apply]
    ring
theorem solution_counterexample :
    marginal 1 (Real.log 2)=4/3 ∧ marginal 2 (Real.log 2)=12/5 ∧
    marginal 1 (Real.log 2) ≠ 3/2 ∧
    marginal 2 (Real.log 2)/marginal 1 (Real.log 2)=9/5 ∧ (9:ℝ)/5 ≠ 2 := by
  have h1 : surv 1 (Real.log 2) = 1/2 := by
    rw [surv,one_mul,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have hd (a : ℝ) : surv (2*a) (Real.log 2) = surv a (Real.log 2)^2 := by
    unfold surv
    rw [show -(2*a*Real.log 2) = -(a*Real.log 2)+ -(a*Real.log 2) by ring,
      Real.exp_add,sq]
  have h2 := hd 1
  rw [mul_one,h1] at h2
  have h4 := hd 2
  norm_num [h2] at h4
  norm_num [marginal, mix, h1, h2,h4]
theorem solution_density (u v : ℝ) (hv : 0 < v) :
    u/v=1 ↔ u=v := by rw [div_eq_iff hv.ne',one_mul]
theorem solution_simulation :
    Real.exp (-3)/Real.exp (-2) ≠ 1 ∧ Real.exp (-3)/Real.exp (-3)=1 := by
  rw [ne_eq,solution_density _ _ (Real.exp_pos _),solution_density _ _ (Real.exp_pos _),
    Real.exp_eq_exp]
  norm_num

open MeasureTheory
theorem solution_prognosis_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S h : X → ℝ) (hs : (∫ x, S x ∂μ) ≠ 0) :
    (∀ᵐ x ∂μ, h x=(∫ y, S y*h y ∂μ)/(∫ y, S y ∂μ)) ↔
      ∃ z, ∀ᵐ x ∂μ, h x=z := by
  constructor
  · intro h0
    exact ⟨_, h0⟩
  · rintro ⟨z,hz⟩
    have hx : (∫ y, S y*h y ∂μ) = (∫ y, S y ∂μ)*z := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hz] with x he
      rw [he]
    rw [hx,mul_comm, mul_div_cancel_right₀ _ hs]
    exact hz
theorem solution_weighting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S ξ : X → ℝ) (a b : ℝ) :
    (∫ x, S x*(a*b*ξ x) ∂μ)/(∫ x, S x ∂μ) =
    a*b*((∫ x, S x*ξ x ∂μ)/(∫ x, S x ∂μ)) := by
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring
theorem solution_at_risk (p s t x y : ℝ) :
    p*s*x+(1-p)*t*y-(p*s+(1-p)*t)*(p*x+(1-p)*y)=p*(1-p)*(s-t)*(x-y) := by
  ring
theorem solution_selection : mix (3/4) (1/4) 1 2=5/4 ∧
    mix (1/4) (3/4) 1 2=7/4 ∧ (5:ℝ)/4/(7/4) ≠ 1 := by norm_num [mix]

end BioProblems.Proofs.PrognosticScoreMixtures
