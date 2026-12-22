import BioProblems.Statements.BurstTwoTimes
open BioProblems.Statements.BurstTwoTimes

namespace BioProblems.Proofs.BurstTwoTimes

/- PMC11615953 · Eq 1 and the DA/(LV) rate, loading Eq 2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC11615953.1/PMC11615953.1.xml -/
theorem solution_inverse (B x : ℝ) (hb : 0 < B) (hx : x < 1) :
    let a := release B x 1
    let c := release B x 2
    c/a - 1 = x ∧ a^2/(2*a-c) = B := by
  simp only [release,pow_one]
  have ha := mul_pos hb (sub_pos.mpr hx)
  have hd : 0 < 2*(B*(1-x))-B*(1-x^2) := by
    nlinarith [mul_pos hb (pow_pos (sub_pos.mpr hx) 2)]
  constructor
  · rw [sub_eq_iff_eq_add,div_eq_iff ha.ne']
    ring
  · rw [div_eq_iff hd.ne']
    ring
theorem solution_range (a c : ℝ) (ha : 0 < a) (h : a < c) (g : c < 2*a) :
    ∃ B x : ℝ, 0 < B ∧ 0 < x ∧ x < 1 ∧ release B x 1 = a ∧ release B x 2 = c := by
  have hd := sub_pos.mpr g
  refine ⟨a^2/(2*a-c),c/a-1,div_pos (pow_pos ha 2) hd,sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith)),?_,?_,?_⟩
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ ha]; linarith
  · simp only [release,pow_one]; rw [div_mul_eq_mul_div,div_eq_iff hd.ne']; field_simp; ring
  · simp only [release]; rw [div_mul_eq_mul_div,div_eq_iff hd.ne']; field_simp; ring
theorem solution_mixture (B x y w : ℝ) :
    let f := fun n => w*release B x n+(1-w)*release B y n
    f 1*(f 3-f 2)-(f 2-f 1)^2 = B^2*w*(1-w)*(1-x)*(1-y)*(x-y)^2 := by
  simp only [release]; ring

end BioProblems.Proofs.BurstTwoTimes
