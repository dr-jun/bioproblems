import Mathlib

/-! PMC4239380 · Methods, PMC XML Equ1–Equ3 and matched full-text PDF
포화 세포수 b>1과 양의 성장률에서 초기값의 역산, 휴면 기간, 전이 정착률과 자연살해세포 효과의 식별을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.MetastasisDormancyClock

def logSize (b a t c d l : ℝ) := b*(1-Real.exp (-a*(t+c-d-l)))
theorem nonvacuous : logSize 1 1 0 0 0 0=0 := by norm_num [logSize]

end BioProblems.Statements.MetastasisDormancyClock
