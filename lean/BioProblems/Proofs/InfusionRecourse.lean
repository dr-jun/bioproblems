import BioProblems.Statements.InfusionRecourse
open BioProblems.Statements.InfusionRecourse

namespace BioProblems.Proofs.InfusionRecourse

/- Two-stage SMIP, timeeq to Isign, Proposition 1 and Appendix · https://arxiv.org/abs/2001.06806 -/
theorem solution_delay : legal 0 2 True ∧
    charge 1 (max (16-10) (17-10)) (0+2) <
    charge 0 ((16-10)+(16-10)) (0+1) := by
  norm_num [legal, charge, max_def]

theorem solution_gap (w o i : ℚ) :
    w+7*o+2*i < 12*o+i ↔ w+i < 5*o := by constructor <;> intro h <;> linarith

theorem solution_earliest (a prev nurse chair y : ℝ) :
    max (max a prev) (max nurse chair) ≤ y ↔
    (a ≤ y ∧ prev ≤ y) ∧ (nurse ≤ y ∧ chair ≤ y) := by simp only [max_le_iff]

theorem solution_fixed_assignment {I : Type}
    (g y : I → ℝ) (D : I → Finset I) (dur : I → I → ℝ) (a : I → ℝ)
    (ord : I → ℕ) (back : ∀ i, ∀ j ∈ D i, ord j < ord i)
    (early : ∀ i t, a i ≤ t → (∀ j ∈ D i, g j + dur j i ≤ t) → g i ≤ t)
    (ha : ∀ i, a i ≤ y i) (hy : ∀ i, ∀ j ∈ D i, y j + dur j i ≤ y i) :
    ∀ i, g i ≤ y i := by
  intro i
  induction i using (measure ord).wf.induction with
  | h i ih =>
    apply early i _ (ha i)
    intro j hj
    have h₁ : g j ≤ y j := ih j (back i j hj)
    linarith [hy i j hj]

end BioProblems.Proofs.InfusionRecourse
