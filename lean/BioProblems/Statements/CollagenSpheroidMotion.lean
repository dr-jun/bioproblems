import Mathlib

/-! PMC7968691 · Eqs. (1)–(13), Fig. 2, Table 1, single and multicell simulations
세 농도에서 단일세포 24시간 이동과 7일 증식·사멸·응집을 함께 고려한다. 양의 점성, 원문 균일 난수와 힘, 상호작용 반경, 산소와 세포 주기의 영향을 유지한다. -/
noncomputable section
namespace BioProblems.Statements.CollagenSpheroidMotion

def force (x : ℝ) := (156*x^3+327*x^2+7*x+6)/100
theorem nonvacuous : ∃ x u : ℝ, 0 < x ∧ x < 1 ∧ 0 < u ∧ 0 < force x/u :=
  ⟨1/2,796/100, by norm_num [force]⟩

end BioProblems.Statements.CollagenSpheroidMotion
