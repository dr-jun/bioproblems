import Mathlib

/-! PMC6013780 · Fig. 2, Supplementary Theory Note 1, Figs. S2–S3
고리형 틈새에서 단일 표지 클론의 소실·고정·부분 크기를 중립 및 편향 조건에서 검토한다. 연령 의존 표지, 줄기세포 수, 교체율과 운명 분배를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.CryptFateKernel

def mass (n N l : ℝ) := (N-n)/(N*l)
def approxAge (R η l t : ℝ) := R*Real.exp (η*t)/(η+2*l)
def exactAge (R η l t : ℝ) := R*(Real.exp (η*t)-Real.exp (-2*l*t))/(η+2*l)
theorem nonvacuous : mass 1 5 (3/5) = 4/3 ∧ 0 < mass 4 5 (3/5) := by norm_num [mass]

end BioProblems.Statements.CryptFateKernel
