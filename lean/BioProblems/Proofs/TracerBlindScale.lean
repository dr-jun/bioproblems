import BioProblems.Statements.TracerBlindScale

noncomputable section
namespace BioProblems.Proofs.TracerBlindScale
open BioProblems.Statements.TracerBlindScale

theorem solution_scale (a K I v C : ℝ) (ha : 0 < a) :
    tissue (K/a) (a*I) (v/a) (a*C) = tissue K I v C := by
  unfold tissue
  field_simp
theorem solution_tail (a m y : ℝ) (hm : 0 < m) : a*m=y ↔ a=y/m :=
  (eq_div_iff hm.ne').symm
theorem solution_factor (K k v x : ℝ) (hv : 0 < v) (h : 0 < x+k) :
    factor K k v x = v*(x+(k+K/v))/(x+k) := by
  unfold factor
  field_simp
  ring
theorem solution_recover {z k j l a b : ℝ} (hj : j ≠ l) (hab : a ≠ b)
    (hz : (z=a ∨ z=j) ∧ (z=a ∨ z=l)) (hk : (k=b ∨ k=j) ∧ (k=b ∨ k=l)) :
    z=a ∧ k=b ∧ z ≠ k := by grind
theorem solution_shape {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    factor v 1 v x / (x+2) = factor (2*v) 1 v x / (x+3) := by
  unfold factor
  field_simp
  ring
theorem solution_percentiles : (95:ℝ)/100-5/100 = 9/10 ∧
    (95:ℝ)/100-5/100 ≠ 95/100 ∧ (97.5:ℝ)/100-2.5/100 = 95/100 := by norm_num

end BioProblems.Proofs.TracerBlindScale
