import Mathlib

/-! PMC7820336 · Eqs. (1)–(11), Figs. 6, 9–10 and Conclusion
입자 크기와 상대속도에 따른 항력, 수동식과 혼합식의 두 세포 회수율 및 초기 조성에 따른 순도, 회전 속도별 모사와 실험을 대조한다. -/
noncomputable section
namespace BioProblems.Statements.CentrifugalPurity

def purity (x a b : ℝ) := a*x/(a*x+b*(1-x))
def response (r d m w : ℝ) := r*d^2/(18*m*(1+3/20*w))
theorem nonvacuous : purity (1/2) 76 40 = 19/29 := by norm_num [purity]

end BioProblems.Statements.CentrifugalPurity
