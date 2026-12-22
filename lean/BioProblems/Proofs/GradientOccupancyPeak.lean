import BioProblems.Statements.GradientOccupancyPeak
open BioProblems.Statements.GradientOccupancyPeak

namespace BioProblems.Proofs.GradientOccupancyPeak

/- PMC3711811 · Figs. 1, 3A, 4 and 5, inline equations e015 and e027 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3711811/ -/
theorem solution_gap (A B h g : ℝ) (hb : 0 < B) (hh : 0 < h) (hg : 0 ≤ g) :
    A/(4*h*B) - response A B h g = A*(B-h*g)^2/(4*h*B*(B+h*g)^2) := by
  unfold response
  field_simp
  ring

theorem solution_maximum (A B h g : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hh : 0 < h) (hg : 0 ≤ g) :
    response A B h g ≤ A/(4*h*B) ∧ (response A B h g = A/(4*h*B) ↔ g=B/h) := by
  have H := solution_gap A B h g hb hh hg
  have hd : 0 < 4*h*B*(B+h*g)^2 := by positivity
  constructor
  · apply sub_nonneg.mp
    rw [H]
    positivity
  · rw [eq_comm, ← sub_eq_zero, H, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff,
      or_iff_left hd.ne', or_iff_right ha.ne', sub_eq_zero, eq_div_iff hh.ne']
    rw [mul_comm g h, eq_comm]

theorem solution_fold (A B h x y : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    response A B h x = response A B h y ↔ x=y ∨ B^2=h^2*x*y := by
  unfold response
  rw [div_eq_div_iff (by positivity : (B+h*x)^2 ≠ 0) (by positivity : (B+h*y)^2 ≠ 0),
    ← sub_eq_zero,show A*x*(B+h*y)^2-A*y*(B+h*x)^2=A*((x-y)*(B^2-h^2*x*y)) by ring,
    mul_eq_zero,or_iff_right ha.ne',mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem solution_sign (A B h g : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hh : 0 < h) (hg : 0 < g) : 0 < response A B h g := by
  unfold response
  positivity

end BioProblems.Proofs.GradientOccupancyPeak
