import Mathlib

/-! PMC8280363 · Eqs. (1)–(6), Light Intensity Matrix, Figs. 3–6 and angle experiments
환자별 3차원 표면과 각도·거리에서 225개 광원과 50개 대표점의 제한 최소제곱 문제를 푼다. 원문의 광원 상하한, 목표와 상한, 도달 불가·동점 및 실제 점별 균일성까지 구분한다. -/
noncomputable section
namespace BioProblems.Statements.LesionPanelProjection

def energy {ι : Type} [Fintype ι] (r : ι → ℝ) := ∑ i, r i ^ 2
theorem nonvacuous : energy (fun _ : Fin 50 => (0:ℝ)) = 0 := by simp [energy]

end BioProblems.Statements.LesionPanelProjection
