import BioProblems.Statements.LineageNineStates
open BioProblems.Statements.LineageNineStates

namespace BioProblems.Proofs.LineageNineStates

/- PMC2580821 · Materials and Methods Eq. 1 (e002), Figs. 1–2 and S1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2580821/ -/
theorem solution_all (x y : ℝ) :
    rhs x y=0 ↔ x=1/5 ∨ x=1/2 ∨ x=9/7 := by
  have ht : (1+x^2)*rhs x y= -(x-1/5)*(x-1/2)*(x-9/7) := by
    unfold rhs
    field_simp
    ring
  have hp : (1+x^2) ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hp,ht]
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero, or_assoc]
theorem solution_slopes :
    -(1/5-1/2:ℝ)*(1/5-9/7)<0 ∧ -(1/2-1/5:ℝ)*(1/2-9/7)>0 ∧
    -(9/7-1/5:ℝ)*(9/7-1/2)<0 := by norm_num
theorem solution_exclusion (a b x y d : ℝ) (hn : x≠y) :
    a+b*x^2=d*x ∧ a+b*y^2=d*y ↔ d=b*(x+y) ∧ a=b*x*y := by
  constructor
  · rintro ⟨p,r⟩
    have f : (x-y)*(d-b*(x+y))=0 := by linarith
    have hd := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr hn))
    rw [hd] at p
    exact ⟨hd,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring
theorem solution_asymmetric_index (x y b : ℝ) :
    (b*(x-y)-2*x^2)*(b*(y-x)-2*y^2)-(-2*x*y)^2 =
      b*(x-y)^2*(2*(x+y)-b) := by ring

end BioProblems.Proofs.LineageNineStates
