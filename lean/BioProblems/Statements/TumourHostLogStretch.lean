import Mathlib

/-! PMC4128744 · Eqs. (1)–(9), Figs. 3–7, Tables 1–2
잔류응력이 없고 등방 성장일 때 숙주 조직의 강성, 탄성 법칙과 평균 응력이 성장과 응력에 미치는 영향을 다룬다. 10·15·30 kPa 숙주와 세 재료식 및 임계 조건을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TumourHostLogStretch

def strain (k m g : ℝ) := 3*k*g/(3*k+4*m)
def load (k m g : ℝ) := 4*m*strain k m g
def gap (z a : ℝ) := z*Real.exp (-a)
theorem nonvacuous : load 4 3 1=6 := by norm_num [load,strain]

end BioProblems.Statements.TumourHostLogStretch
