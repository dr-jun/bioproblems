import BioProblems.Statements.TransplantTacrolimusContrast

noncomputable section
namespace BioProblems.Proofs.TransplantTacrolimusContrast
open BioProblems.Statements.TransplantTacrolimusContrast

theorem solution_flip (a k v d x y : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hv : 0 < v) (h : a ≠ k) :
    traceAmount d a k v x y = traceAmount d k a (k*v/a) y x ∧ a*(k*v/a)=k*v := by
  unfold traceAmount
  constructor
  · have h₁ := sub_ne_zero.mpr h
    have h₂ := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring
  · field_simp
theorem solution_area (a k v d : ℝ) (ha : 0 < a) (hk : 0 < k) (hv : 0 < v)
    (h : a ≠ k) : d*a/(v*(a-k))*(1/k-1/a)=d/(k*v) := by
  have h₁ := sub_ne_zero.mpr h
  field_simp
theorem solution_absorption_contrast :
    (60.15:ℝ)<100*(0.354/0.221-1) ∧ (100:ℝ)*(0.354/0.221-1)<60.25 := by norm_num
theorem solution_precision (p q : ℝ) (h : 0 ≤ p) (g : p ≤ q) :
    0 ≤ q^2-p^2 := by nlinarith

end BioProblems.Proofs.TransplantTacrolimusContrast
