import BioProblems.Statements.PediatricMetaboliteExposure

namespace BioProblems.Proofs.PediatricMetaboliteExposure

/- PMC7818442 · Population pharmacokinetics, Tables 2–3, Fig. 3, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7818442/ -/
open BioProblems.Statements.PediatricMetaboliteExposure

theorem solution_reduction (f z : ℝ) (hf : 0 < f) (h : f < 1) (hz : 0 < z) :
    absorption f z = z*f/(1-f+z*f) := by
  have h1 : 0 < 1-f := by linarith
  unfold absorption
  field_simp

theorem solution_printed (f : ℝ) (hf : 0 < f) (h : f < 1) :
    absorption f 1 = f := by
  rw [solution_reduction f 1 hf h one_pos]
  rw [one_mul,sub_add_cancel,div_one]

theorem solution_changed :
    absorption (33/50) 2 = 66/83 ∧ absorption (33/50) 2 ≠ 33/50 := by
  norm_num [absorption]

theorem solution_order (f x y : ℝ) (hf : 0 < f) (hh : f < 1) (hx : 0 < x)
    (hxy : x < y) : absorption f x < absorption f y := by
  have h1 : 0 < 1-f := by linarith
  have hy := hx.trans hxy
  rw [solution_reduction f x hf hh hx,solution_reduction f y hf hh hy,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hxy) (mul_pos hf h1)]

theorem solution_truncation (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    t ≤ a/5 ↔ t/(a+t) ≤ 1/6 := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_nonidentification (g l v : ℝ) :
    (g/2)/(l/2)=g/l ∧ (g/2)/(v/2)=g/v := by
  constructor <;> simp [div_div_div_cancel_right₀]

theorem solution_exposure_units : (4:ℝ)/(504/10) ≠ 1/10 := by norm_num

theorem solution_area_units (c t : ℝ) :
    (∫ _x : ℝ in (0:ℝ)..t, c)=c*t := by
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]

theorem solution_area_counter :
    (∫ _x : ℝ in (0:ℝ)..2, (1:ℝ))=2 ∧
      (∫ _x : ℝ in (0:ℝ)..2, (1:ℝ))≠1/2 := by
  rw [solution_area_units]
  norm_num

end BioProblems.Proofs.PediatricMetaboliteExposure
