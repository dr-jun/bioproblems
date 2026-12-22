import Mathlib

/-! PMC13025707 · §§2.1.2, 3.1–3.2, Eqs. (13)–(18), (20), (26)–(31), Figs. 2–3
가우스 모형의 절대상관<1, 양의 시간·표준편차, 증식 편향 없는 보존력에서 상관을 낮추면 우물이 깊어진다는 일반화를 같은 감지 조건으로 검정한다. 상호정보량과 안정점도 판정한다. -/
noncomputable section
namespace BioProblems.Statements.GaussianFateDepth

/-- Specialization of (15),(17),(20) to zero bias and mean, unit scale and no proliferation. -/
def beta (d : ℝ) := 1/d-1
def gamma (r d : ℝ) := -(r^2)/(2*d)
def drift (b g x : ℝ) := g*x^3/3+b*x
def U (b g x : ℝ) := -(g*x^4/12+b*x^2/2)
def height (b g : ℝ) := -(3*b^2)/(4*g)
def well (b g x h : ℝ) : Prop :=
  0 < b ∧ g < 0 ∧ 0 < x ∧ drift b g x = 0 ∧ g*x^2+b < 0 ∧
    (∀ y : ℝ, U b g x ≤ U b g y) ∧ U b g 0 - U b g x = h
def valid (r d : ℝ) : Prop := 0 < r ∧ r < 1 ∧ 0 < d ∧ d < 1 ∧ d^2 = 1-r^2
def info (r : ℝ) := -Real.log (1-r^2)/2
theorem nonvacuous : valid (3/5) (4/5) ∧ valid (4/5) (3/5) := by norm_num [valid]

end BioProblems.Statements.GaussianFateDepth
