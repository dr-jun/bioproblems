import BioProblems.Statements.ResistanceRanks
open BioProblems.Statements.ResistanceRanks

namespace BioProblems.Proofs.ResistanceRanks

/- PMC6827891 · Eqs 4–11, differential network and adaptation score · https://pmc-oa-opendata.s3.amazonaws.com/PMC6827891.1/PMC6827891.1.xml -/
theorem solution_optimal (x y : ℝ) :
    6 ≤ loss x y ∧ (loss x y = 6 ↔ x+y=1 ∧ 0 ≤ x ∧ 0 ≤ y) := by
  unfold loss
  have h := le_abs_self x
  have g := le_abs_self y
  have a := sq_nonneg (x+y-1)
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro e
    have hz : (x+y-1)^2 = 0 := by nlinarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz),by nlinarith [abs_nonneg x], by nlinarith [abs_nonneg y]⟩
  · rintro ⟨e,hx,hy⟩
    rw [abs_of_nonneg hx,abs_of_nonneg hy,show 2-x-y=1 by linarith,e]
    norm_num
theorem solution_denominator (a b x y : ℝ) :
    x ≠ 0 ∧ y ≠ 0 ∧ (b-y)/y ≠ 0 ∧ (a-x)/x / ((b-y)/y) = (a-x)*y/(x*(b-y)) ↔
    x ≠ 0 ∧ y ≠ 0 ∧ b ≠ y := by
  constructor
  · rintro ⟨hx,hy,h,_⟩
    exact ⟨hx,hy,fun he => h (by rw [he]; simp)⟩
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,div_ne_zero (sub_ne_zero.mpr h) hy,?_⟩
    have he := sub_ne_zero.mpr h
    field_simp

end BioProblems.Proofs.ResistanceRanks
