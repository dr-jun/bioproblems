import BioProblems.Statements.AtezolizumabClearanceClock

namespace BioProblems.Proofs.AtezolizumabClearanceClock

/- PMC10681534 · PK Methods, time-varying CL, Results Table 2, Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10681534/ -/
open BioProblems.Statements.AtezolizumabClearanceClock

theorem solution_half (c a h : ℝ) (hh : 0 < h) :
    clr c a h h = c*Real.exp (-(a/2)) := by
  unfold clr
  rw [show a*h/(h+h)=a/2 by field_simp; ring]

theorem solution_geometric (c a h : ℝ) (hh : 0 < h) :
    (clr c a h h)^2 = c * (c*Real.exp (-a)) := by
  rw [solution_half _ _ _ hh, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  rw [show -(a/2)+-(a/2) = -a by ring]
  ring

theorem solution_fraction_counter :
    clr 1 (Real.log 4) 1 1 ≠ ((1:ℝ)+Real.exp (-(Real.log 4)))/2 := by
  have h := solution_geometric 1 (Real.log 4) 1 (by norm_num)
  rw [Real.exp_neg,Real.exp_log (by norm_num)] at h ⊢
  intro he
  rw [he] at h
  norm_num at h

theorem solution_inverse (x h p : ℝ) (hx : 0 ≤ x) (hh : 0 < h) (hp : p < 1) :
    x/(h+x)=p ↔ x=h*p/(1-p) := by
  rw [div_eq_iff (by linarith), eq_div_iff (by linarith)]
  constructor <;> intro he <;> linarith

theorem solution_cohort_bounds (x : ℝ) (h : 3966/100 ≤ x) (g : x ≤ 13476/100) :
    661/100 ≤ x/6 ∧ x/6 ≤ 1123/50 := by constructor <;> linarith

theorem solution_caption_order :
    ¬ ((13663:ℝ)/100 < 4892/100) ∧ (4892:ℝ)/100 < 13663/100 ∧
    (91:ℝ)/27 < 365/100 := by norm_num

end BioProblems.Proofs.AtezolizumabClearanceClock
