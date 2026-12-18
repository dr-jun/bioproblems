import Mathlib

namespace BioProblems.Statements.LineagePitchforkThreshold

noncomputable section

/-! Pal, Ghosh & Bose, arXiv:1405.1206, (1)–(2), Table 1 Fig. 2(i).
b=S=2, k=1, g=1/2. The symmetry-breaking threshold is determined
algebraically, independently of the numerical resolution of Fig. 8. -/
def rate (a x y : ℝ) : ℝ := a*x/(2+x)+4/(2+y)-x-x*y/2
def steady (a x y : ℝ) : Prop := rate a x y = 0 ∧ rate a y x = 0
def gap (a x y : ℝ) : ℝ := (x+2)*(y+2)-2*(a+2)
def oddMode (a x : ℝ) : ℝ := 2*(a+2)/(x+2)^2-1

def TargetThreshold : Prop :=
  ∀ a : ℝ, (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ steady a x y) ↔ 6 < a

theorem nonvacuous : steady 6 2 2 ∧ steady 7 1 4 ∧ steady 7 4 1 := by
  norm_num [steady, rate]

end

end BioProblems.Statements.LineagePitchforkThreshold
