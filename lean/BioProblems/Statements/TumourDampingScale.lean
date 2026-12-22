import Mathlib

/-! PMC10837793 · Eqs. (1)–(2), Figs. 2D–F, 4D, S8
단일 세포, 다세포 집합과 종양의 주파수 응답에서 강성·위상·감쇠와 크기의 관계 및 점탄성의 기원과 영향을 평가한다. 반경 역수 법칙 및 소산의 식별을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TumourDampingScale

def damping {ι : Type} (s : Finset ι) (w a b : ι → ℝ) :=
    ∑ i ∈ s, w i * (b i / a i)
def curve (base k r : ℝ) := base + k / r
theorem nonvacuous : curve 0 2 1 > curve 0 2 2 := by norm_num [curve]

end BioProblems.Statements.TumourDampingScale
