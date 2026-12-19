import BioProblems.Statements.StatSurvivalSwitch

open BioProblems.Statements.StatSurvivalSwitch

/- Eqs. (2.9)–(2.16), Table 1 and Figs. 3–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8479343.1/PMC8479343.1.xml -/
namespace BioProblems.Proofs.StatSurvivalSwitch
noncomputable section

theorem solution_equilibria (a b x : ℝ) :
    x = a + 8/(2+3*(b+4/(1+x^2))^2) ↔ switchPoly a b x = 0 := by
  have hu : 0 < 1+x^2 := by positivity
  have hv : 0 < 2+3*(b+4/(1+x^2))^2 := by positivity
  rw [← sub_eq_iff_eq_add', eq_div_iff hv.ne']
  unfold switchPoly
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_dissipation (u v c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (h : u ≠ 0 ∨ v ≠ 0) : c*u*(-u)+d*v*(-v) < 0 := by
  rcases h with hu | hv
  · nlinarith [mul_pos hc (sq_pos_of_ne_zero hu), mul_nonneg hd.le (sq_nonneg v)]
  · nlinarith [mul_pos hd (sq_pos_of_ne_zero hv), mul_nonneg hc.le (sq_nonneg u)]

theorem solution_bax (B : ℝ) : 3/10 < bax B ↔ 13*B^2 < 27 := by
  have hd : 0 < 1+B^2 := by positivity
  unfold bax
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_gate (B : ℝ) (hb : 0 ≤ B) :
    gate B (bax B) ↔ B < 36/25 := by
  unfold gate
  rw [solution_bax]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, by nlinarith⟩

theorem solution_loss (x : ℝ) :
    (3/25:ℝ)*100/(100+x^2) - 1/10 = (20-x^2)/(10*(100+x^2)) := by
  have hd : 0 < 100+x^2 := by positivity
  field_simp
  ring

theorem solution_quotient (n den a b : ℝ) (h : 0 < den) :
    (a*n*den - n*(b*n))/den^2 = a*(n/den)-b*(n/den)^2 := by
  field_simp


theorem solution_zero_slope :
    (0:ℝ) ≤ 2*0 ∧ ¬ (0:ℝ) < 2*0 ∧ ∀ z : ℝ, 0 < z → 0 < 2*z := by
  norm_num

theorem solution_saddle_typo (B : ℝ) (hl : 1407/1000 < B) (hu : B < 1408/1000) :
    308/1000 < bax B ∧ bax B < 309/1000 ∧ bax B ≠ 2084/10000 := by
  have hd : 0 < 1+B^2 := by positivity
  have h : 308/1000 < bax B ∧ bax B < 309/1000 := by
    unfold bax
    constructor <;> field_simp <;> nlinarith
  exact ⟨h.1,h.2,by linarith [h.1]⟩

theorem solution_small_J :
    let b : ℝ := (1+4*(1/100))/(5+2/5)
    switchPoly (2/5) b (69/100) < 0 ∧ 0 < switchPoly (2/5) b (7/10) ∧
    switchPoly (2/5) b 2 < 0 ∧ 0 < switchPoly (2/5) b 4 := by
  norm_num [switchPoly]

theorem solution_scale (w B₀ X₀ B : ℝ) :
    w*(B₀*B)^2 = (w*B₀^2)*B^2 ∧
    w*(B₀*B)^2 - (w*X₀^2)*B^2 = w*(B₀-X₀)*(B₀+X₀)*B^2 := by
  constructor <;> ring

theorem solution_scale_witness : (1:ℝ)*(2*1)^2 ≠ (1*3^2)*1^2 := by norm_num

theorem solution_carrying (x : ℝ) :
    1-(1/10)/(12/(100+x^2)) = (20-x^2)/120 ∧
    (20-(9/2:ℝ)^2)/120 < 0 := by
  have hd : 0 < 100+x^2 := by positivity
  constructor
  · field_simp
    ring
  · norm_num

end
end BioProblems.Proofs.StatSurvivalSwitch
