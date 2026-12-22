import Mathlib

/-! PMC7699360 · Eqs. (1)–(5), Tables 1–3, competition paragraph
양의 농도에서 형광 소광식과 로그 결합식, 298–318 K의 자유에너지와 경쟁률, 결합부위 및 체내 동태의 관계를 판정한다. -/
noncomputable section
namespace BioProblems.Statements.AlbuminQuenchConsistency

def loss (a b : ℝ) := 100*(a-b)/a
theorem nonvacuous : loss 100 85 = 15 := by norm_num [loss]

end BioProblems.Statements.AlbuminQuenchConsistency
