import Mathlib

namespace BioProblems.Statements.MSCMarkerReduction

noncomputable section

/-! Kontolati & Siettos, arXiv:1902.01481, TeX labels eq2.2, eq2.5–6 and eq3.13–14.
p is the SAA power in the rate numerator, q the YAPTAZ power in the reduction,
u the other denominator power. Hold the printed differential equations fixed. -/

def rate (k d p u q m : ℝ) := k*p/(1+u+q) - d*m
def reduced (k d r u q : ℝ) := k/d * (r/(1+u+q))

def TargetMarker : Prop :=
  ∀ k d p u q m : ℝ, 0 < k → 0 < d → 0 ≤ u → 0 ≤ q →
    (rate k d p u q m = 0 ↔ m = reduced k d p u q) ∧
    rate k d p u q (reduced k d q u q) = k*(p-q)/(1+u+q) ∧
    (rate k d p u q (reduced k d q u q) = 0 ↔ p = q) ∧
    (p < q → reduced k d p u q < reduced k d q u q)

def TargetCoupling : Prop :=
  ∀ a y k d K : ℝ, 0 < a → 0 < k → 0 < d → 0 < K → k*a - d*y = 0 →
  ∀ n : ℕ, n ≠ 0 →
    (y/K)^n = (k/d)^n * (a/K)^n ∧ ((y/K)^n = (a/K)^n ↔ k = d)

/-- Table 1, MYOD1 at SAA=3 and YAPTAZ=12, RUNX2 at SAA=4 and YAPTAZ=16. -/
theorem nonvacuous :
    (4:ℝ)*3 - 1*12 = 0 ∧ (4:ℝ)*4 - 1*16 = 0 ∧
    ((3:ℝ)/12)^20 < (12/12:ℝ)^20 ∧ ((4:ℝ)/16)^45 < (16/16:ℝ)^45 := by
  norm_num

end

end BioProblems.Statements.MSCMarkerReduction
