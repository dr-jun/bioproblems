import BioProblems.Statements.LeukemiaDoseFunctional

open BioProblems.Statements.LeukemiaDoseFunctional

/- Eqs. (1)–(21), §§3.3–4, CT4TD scenarios (i) and (ii)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7270334.1/PMC7270334.1.xml -/
namespace BioProblems.Proofs.LeukemiaDoseFunctional
noncomputable section

theorem solution_gap (C : ℝ → ℝ) (T L : ℝ) (h : ContinuousAt C 0)
    (h₀ : C 0 = 0) (hp : 0 < L) (ht : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T ∧ ∀ t ∈ Set.Ico 0 δ, C t < L := by
  obtain ⟨ε,he,hc⟩ := Metric.continuousAt_iff.mp h L hp
  refine ⟨min ε T, lt_min he ht, min_le_right .., ?_⟩
  intro t htm
  have hb : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htm.1]
    exact lt_of_lt_of_le htm.2 (min_le_left ..)
  have hc' := hc hb
  rw [Real.dist_eq, h₀, sub_zero] at hc'
  exact (le_abs_self _).trans_lt hc'

theorem solution_penalty (G x target : ℝ) (h : x < target) :
    loss x target G = G := if_pos h

theorem solution_corrected (lam tau g a b p q : ℝ) (h : lam ≠ tau) :
    b*tau*q+g*a*(lam*p-tau*q)/(lam-tau) =
    g*(a*p)+tau*tail lam tau g a b p q := by
  unfold tail
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem solution_repeated (r a b g t q : ℝ) :
    g*a*q + (b+g*a*t)*r*q = g*(a*q)+r*((b+g*a*t)*q) := by ring

theorem solution_printed_counter :
    let l : ℝ := -1
    let r : ℝ := -2
    (r*1+l)/(r-l) ≠ 1 ∧ (r*1-l)/(r-l) = 1 := by norm_num

theorem solution_exposure (x y k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) :
    x/(k+x)-y/(k+y) = k*(x-y)/((k+x)*(k+y)) := by
  have ha : 0 < k+x := by linarith
  have hb : 0 < k+y := by linarith
  field_simp
  ring

theorem solution_gut_blood :
    (1:ℝ)*1/1 ≠ 0 ∧ (0:ℝ)/1 = 0 ∧
    ∀ k d V : ℝ, 0 < k → 0 < d → 0 < V → 0 < k*d/V := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro k d V hk hd hv
  positivity

theorem solution_normalization (s t I : ℝ) (ht : s < t) (hi : I ≠ 0) :
    s + (s-t)/I*I < s ∧ s + (t-s)/I*I = t := by
  rw [div_mul_cancel₀ _ hi, div_mul_cancel₀ _ hi]
  constructor <;> linarith

theorem solution_rounding : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 ∧
    (1:ℝ)/2 * (1-0) = 1/2 := by norm_num

theorem solution_objective_sign : (0:ℝ) < |2-1| ∧ |(1:ℝ)-1| = 0 := by norm_num

theorem solution_hill_support (x y k A W : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) :
    (W*x - A*x/(k+x)) - (W*y - A*y/(k+y)) - (W-A*k/(k+y)^2)*(x-y) =
      A*k*(x-y)^2/((k+x)*(k+y)^2) := by
  have hp : 0 < k+x := by linarith
  have hq : 0 < k+y := by linarith
  field_simp
  ring

end
end BioProblems.Proofs.LeukemiaDoseFunctional
