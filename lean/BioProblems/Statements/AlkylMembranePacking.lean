import Mathlib

/-! PMC3682106 · Eqs. (1)–(4), Table 2 and Fig. 12
양의 단면적, 탄화수소 꼬리의 부피와 길이에 따른 무차원 포장계수, 표의 탄소 수 환산, 압력별 초과 자유에너지와 세포막 결합을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.AlkylMembranePacking

def vol (n : ℝ) := 27.4+26.9*n
def len (n : ℝ) := 1.5+1.265*n
def packing (a n : ℝ) := vol n/(a*len n)
theorem nonvacuous : vol 15=430.9 ∧ len 15=20.475 := by norm_num [vol,len]

end BioProblems.Statements.AlkylMembranePacking
