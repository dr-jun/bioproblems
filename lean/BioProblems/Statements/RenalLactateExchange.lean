import Mathlib

/-! PMC8423093 · Methods, three-compartment matrix and cell-free model, Eqs. (1)–(7), Tables 2–3
비음수 흐름·이완·교환 계수에서 세포 안팎 신호의 분리 및 합산 관측, 역반응과 재유입을 포함해 추정 가능성과 실제 데이터의 강건성을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.RenalLactateExchange

def losses (u f a b e j v w p i x : ℝ) : ℝ × ℝ × ℝ :=
  (-(u+a+f)*p+b*i, a*p-(v+b+e)*i+j*x, e*i-(w+j)*x)
theorem nonvacuous : losses 1 1 1 1 1 1 1 1 1 1 1 = (-2,-1,-1) := by
  norm_num [losses]

end BioProblems.Statements.RenalLactateExchange
