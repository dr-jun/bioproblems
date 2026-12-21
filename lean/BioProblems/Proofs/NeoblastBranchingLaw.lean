import BioProblems.Statements.NeoblastBranchingLaw
open BioProblems.Statements.NeoblastBranchingLaw

namespace BioProblems.Proofs.NeoblastBranchingLaw

/- Fig. 2, Eqs. (1)–(2), Simulation of colony growth, Fig. 4 supplement
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12286600.1/PMC12286600.1.xml -/

theorem solution_fixed (p q x : ℝ) :
    offspring p q x=x ↔ x=1 ∨ p*x=q := by
  have h : offspring p q x-x=(x-1)*(p*x-q) := by unfold offspring; ring
  rw [← sub_eq_zero,h,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem solution_least (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (h : q < p)
    (hx : offspring p q x=x) :
    0 ≤ q/p ∧ q/p < 1 ∧ q/p ≤ x := by
  have u : q/p < 1 := (div_lt_one hp).mpr h
  refine ⟨by positivity, u, ?_⟩
  rcases (solution_fixed p q x).mp hx with rfl|he
  · exact u.le
  · rw [div_le_iff₀ hp]; nlinarith

theorem solution_mean_compare (p q : ℝ) (h : p ≠ q) :
    1+p-q < Real.exp (p-q) := by
  linarith [Real.add_one_lt_exp (sub_ne_zero.mpr h)]

end BioProblems.Proofs.NeoblastBranchingLaw
