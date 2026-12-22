import BioProblems.Statements.OxypeucedaninExposure

noncomputable section
namespace BioProblems.Proofs.OxypeucedaninExposure
open BioProblems.Statements.OxypeucedaninExposure

theorem solution_reference :
    pct 2.5 318.25 484.47 < 10.255 ∧
    10.265 < pct 5 318.25 771.31 ∧ 10.265 < pct 10 318.25 1298.92 := by
  norm_num [pct]
theorem solution_counter (x y : ℝ) (hx : x ≤ 284.915) (hy : 318.245 ≤ y) :
    x/y < 9/10 := by
  rw [div_lt_iff₀ (by linarith : 0<y)]
  linarith
theorem solution_aggregate {ι : Type} (s : Finset ι) (x y : ι → ℝ) (k : ℝ)
    (h : ∀ i ∈ s, k*y i ≤ x i) :
    k*(∑ i ∈ s, y i) ≤ ∑ i ∈ s, x i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h
theorem solution_distinct :
    ((2:ℝ)/1+2/3)/2 ≠ (2+2)/(1+3) := by norm_num
theorem solution_order (d a b v : ℝ) (hd : 0<d) (hv : 0<v) (h : a<b) :
    pct d a v < pct d b v := by
  unfold pct
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) (by positivity)

end BioProblems.Proofs.OxypeucedaninExposure
