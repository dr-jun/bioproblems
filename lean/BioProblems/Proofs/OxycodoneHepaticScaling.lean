import BioProblems.Statements.OxycodoneHepaticScaling

namespace BioProblems.Proofs.OxycodoneHepaticScaling

/- PMC3251796 · Calculation of in vitro clearance, Prediction of hepatic plasma clearance, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3251796/ -/
open BioProblems.Statements.OxycodoneHepaticScaling

theorem solution_reduction (Q f I R : ℝ) (hQ : 0 < Q) (hf : 0 < f)
    (hI : 0 < I) (hR : 0 < R) :
    Q*f*I/(Q+f*I/R) = clearance (f*I) (Q*R) := by
  unfold clearance
  field_simp
  ring

theorem solution_reciprocal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1/clearance x y = 1/x+1/y := by unfold clearance; field_simp; ring

theorem solution_bounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < clearance x y ∧ clearance x y < x ∧ clearance x y < y := by
  unfold clearance
  refine ⟨by positivity, ?_, ?_⟩ <;> rw [div_lt_iff₀ (by positivity)] <;> nlinarith

theorem solution_increase (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hh : y < z) :
    clearance x y < clearance x z := by
  have hz := hy.trans hh
  unfold clearance
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hh (pow_pos hx 2)]

theorem solution_inverse (x y h : ℝ) (hx : 0 < x) (hy : 0 < y) (hh : h < y) :
    clearance x y = h ↔ x=h*y/(y-h) := by
  unfold clearance
  rw [div_eq_iff (by positivity : x+y ≠ 0), eq_div_iff (by linarith : y-h ≠ 0)]
  constructor <;> intro e <;> nlinarith

theorem solution_ratio (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    clearance x (13*y/10) < (13/10)*clearance x y := by
  unfold clearance
  field_simp
  nlinarith [mul_pos hx hy, sq_pos_of_pos hy]

end BioProblems.Proofs.OxycodoneHepaticScaling
