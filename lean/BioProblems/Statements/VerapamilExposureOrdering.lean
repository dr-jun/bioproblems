import Mathlib

/-! PMC11477534 · §§3.1–3.3, Fig. 2, Table 2, Nernst–Noyes–Whitney equation in Discussion
세 제형의 2분과 15분 용출 및 6명의 24시간 노출과 최고 농도 비교, 시간에 따른 표면적·포화와 실제 제형 효과의 관계를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.VerapamilExposureOrdering

def flux (d s v h k c : ℝ) := d*s*(k-c)/(v*h)
theorem nonvacuous : flux 1 2 1 1 3 1 = 4 := by norm_num [flux]

end BioProblems.Statements.VerapamilExposureOrdering
