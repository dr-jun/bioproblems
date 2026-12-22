import Mathlib

/-! 1912.11994 · Eqs. dx, dtheta, fixed_point and Fig. S1, trajectories A and B
β=40과 스위치 극한을 분리한다. 유한 N, a,v>0, θ(0)=0, 모든 부호 초기조건에서 발현과 후성유전의 상호작용이 고정점과 도달 가능한 운명 및 발달 경로의 강건성을 어떻게 바꾸는지 묻는다. -/
noncomputable section
namespace BioProblems.Statements.FateEpigeneticCorners

def saturated (x : ℝ) := (Real.exp (2*x)-1)/(Real.exp (2*x)+1)
def margin (a s h : ℝ) := s*(h+a*s)
theorem nonvacuous : ∃ a v s h : ℝ, 0 < a ∧ 0 < v ∧ s^2=1 ∧ 0 < margin a s h :=
  ⟨2,1,-1,1,by norm_num [margin]⟩

end BioProblems.Statements.FateEpigeneticCorners
