import Mathlib

/-! PMC13491466 · Area Compressibility Modulus, Widom particle insertion, Eqs. 1–3 and excess potential profiles
면적 요동과 압축률, 물 삽입 에너지 분포와 국소 장벽, 사슬 질서도 및 첨가제별 장벽 변화와 피부 투과의 연결을 점검한다. -/
noncomputable section
namespace BioProblems.Statements.SkinInsertionBarrier

def barrier (t w : ℝ) := -t*Real.log w
def order (x : ℝ) := (3*x^2-1)/2
def modulus (t a n v : ℝ) := 2*t*a/(n*v^2)
theorem nonvacuous : barrier 2 1 = 0 ∧ order 0 = -1/2 := by norm_num [barrier,order]

end BioProblems.Statements.SkinInsertionBarrier
