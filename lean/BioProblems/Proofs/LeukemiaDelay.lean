import BioProblems.Statements.LeukemiaDelay

open BioProblems.Statements.LeukemiaDelay

/- TrackBNine · Eqs. 1–5 and 18–19, Prop. 1–3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13511911.1/PMC13511911.1.xml -/
namespace BioProblems.Proofs.LeukemiaDelay
noncomputable section

theorem solution_proj (a l u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hb : u ≤ 1) :
    a*(dose a l-u)^2 ≤ reward a l (dose a l) - reward a l u := by
  have hp : 0 < 2*a := by positivity
  unfold dose reward
  by_cases h : l/(2*a) ≤ 0
  · rw [max_eq_left h, min_eq_right zero_le_one]
    have hl : l ≤ 0 := by simpa using (div_le_iff₀ hp).mp h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hl hu]
  rw [max_eq_right (le_of_not_ge h)]
  by_cases h1 : 1 ≤ l/(2*a)
  · rw [min_eq_left h1]
    have hc := (le_div_iff₀ hp).mp h1
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hb)]
  rw [min_eq_right (le_of_not_ge h1)]
  apply le_of_eq
  field_simp
  ring

theorem solution_damping_iff (w k : ℝ) (hw : 0 < w) :
    damp w k < 1 ↔ k < 1 := by
  unfold damp
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem solution_damping_counter :
    (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 2/(1+2) ∧ damp (1/2) 2 = 3/2 := by
  norm_num [damp]

theorem solution_flux (b t x : ℝ) (ht : 0 < t) (hb : 0 ≤ b) :
    b*t^2*x^2/(t^2+x^2) ≤ b*t^2 := by
  apply (div_le_iff₀ (by positivity : 0 < t^2+x^2)).mpr
  nlinarith [show 0 ≤ b*t^4 by positivity]

theorem solution_cell_average (len avg total energy variance : ℝ)
    (ht : total = len*avg) (he : variance = energy - 2*avg*total + len*avg^2)
    (hv : 0 ≤ variance) : len*avg^2 ≤ energy := by
  rw [ht] at he
  nlinarith

end
end BioProblems.Proofs.LeukemiaDelay
