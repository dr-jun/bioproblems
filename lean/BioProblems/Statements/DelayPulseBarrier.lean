import Mathlib

/-! PMC4191102 · Eq. (2.2), Figs. 1–5, in particular d=τ=500
시간 지연에 따른 단일 유전자 회로의 운명 전환과 지속적 중간 진동 주장을 검토한다. 원문의 0 초기상태와 지연 전 무신호를 쓰며 n=5, α₀=β=0.5, α₁=S=1인 기준과 다른 펄스 및 과거 상태를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.DelayPulseBarrier

def hill (x : ℝ) := x^5/(1+x^5)
def pulse (t : ℝ) := 1-Real.exp (-t/2)
def gain (x : ℝ) := 2*x^4/(1+x^5)
theorem nonvacuous : pulse 0=0 ∧ hill 1=1/2 := by norm_num [pulse,hill]

end BioProblems.Statements.DelayPulseBarrier
