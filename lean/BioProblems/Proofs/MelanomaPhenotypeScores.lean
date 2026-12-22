import BioProblems.Statements.MelanomaPhenotypeScores

noncomputable section
namespace BioProblems.Proofs.MelanomaPhenotypeScores
open BioProblems.Statements.MelanomaPhenotypeScores

theorem solution_sign {a x l : ℝ} (ha : 0<a) (hx : 0<x) :
    1 < shifted a x l ↔ 1 < l := by
  rw [shifted, lt_div_iff₀ (by positivity),one_mul,add_lt_add_iff_left]
  exact (lt_mul_iff_one_lt_left hx)
theorem solution_compare {a x y l : ℝ} (ha : 0<a) (hx : 0≤x) (hy : 0≤y) :
    (shifted a y l-shifted a x l)*(a+y)*(a+x) = a*(l-1)*(y-x) := by
  unfold shifted
  field_simp
  ring
theorem solution_normalized (a x l : ℝ) (hl : 0<l) (h : 0<a+x) :
    shifted a x l/l=shifted x a (1/l) := by
  unfold shifted
  rw [add_comm x a]
  field_simp
  ring
theorem solution_score (x m s a b : ℝ) (ha : 0<a) :
    (a*x+b-(a*m+b))/(a*s)=(x-m)/s := by
  rw [show a*x+b-(a*m+b)=a*(x-m) by ring, mul_div_mul_left _ _ ha.ne']

end BioProblems.Proofs.MelanomaPhenotypeScores
