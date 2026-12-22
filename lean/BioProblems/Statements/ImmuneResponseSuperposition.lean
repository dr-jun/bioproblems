import Mathlib

/-! 2208.10661 · D-SPIN energy and normalized law, Figs. 2, drug combinations and dose titration sections
같은 조절망과 상태 공간에서 골수계·림프계의 단독·병용 반응, 가산 및 비가산 입력과 새 세포 상태의 분포, 실제 세포군 및 농도별 비교가 목표다. -/
noncomputable section
namespace BioProblems.Statements.ImmuneResponseSuperposition

def mix (a b c : ℝ) := a*b/c
theorem nonvacuous :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < mix a b c :=
  ⟨4,1,1,by norm_num [mix]⟩

end BioProblems.Statements.ImmuneResponseSuperposition
