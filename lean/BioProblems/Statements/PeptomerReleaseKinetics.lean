import Mathlib

/-! PMC13005684 · Figs. 2, 4, 5, Methods, MathML jats-math-1 to jats-math-3
두 화물과 두 효소에 대한 단일 지수 방출, 반감기와 독립 조절 가능성, 실제 결합체에서의 방출 및 세포 반응 차이를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.PeptomerReleaseKinetics

def decay (a b k t : ℝ) := b+(a-b)*Real.exp (-k*t)
def literal (a b k t : ℝ) := b+(a-a)*Real.exp (-k*t)
theorem nonvacuous : decay 1 0 1 0 = 1 := by norm_num [decay]

end BioProblems.Statements.PeptomerReleaseKinetics
