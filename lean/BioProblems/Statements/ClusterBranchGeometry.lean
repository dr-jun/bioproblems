import Mathlib

/-! PMC13197843 · Eqs. (1)–(3), equivalent diameter and Table S2
양의 지름, 직사각형 단면 및 한 줄 배열에서 혈관 분기 형상과 세포 접촉 수가 분리 확률에 미치는 영향을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.ClusterBranchGeometry

def junction (d a b : ℝ) : Prop := d^3=a^3+b^3
def aspect (u v : ℝ) := 4*u*v/(u+v)^2
theorem nonvacuous : ∃ d a b, 0<d ∧ 0<a ∧ 0<b ∧ junction d a b := by
  refine ⟨(2:ℝ) ^ ((3:ℝ)⁻¹),1,1,by positivity,by norm_num,by norm_num,?_⟩
  unfold junction
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

end BioProblems.Statements.ClusterBranchGeometry
