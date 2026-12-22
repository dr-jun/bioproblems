import Mathlib

/-! PMC5459203 · Eq. (1), Figs. 2–5, bulk diffusion estimate and Methods
두 다공성 입자에서 형광 물질의 흡착과 방출을 다룬다. 양의 농도와 영점·포화, 유한 용액, 외부 확산과 내부 지연, 용매와 산도별 90분 방출을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.FluoresceinBathBalance

def load (a k c : ℝ) := a*c/(c+k)
def mass (a k v c : ℝ) := v*c+load a k c
def crossing (k a v m : ℝ) :=
    (Real.sqrt ((v*k+a-m)^2+4*v*m*k)-(v*k+a-m))/(2*v)
def delay (A b c : ℝ) := A/c+b
theorem nonvacuous : load 649.4 4.4 4.4 = 324.7 := by norm_num [load]

end BioProblems.Statements.FluoresceinBathBalance
