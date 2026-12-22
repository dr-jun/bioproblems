import BioProblems.Statements.OvarianReceptorReadouts
open BioProblems.Statements.OvarianReceptorReadouts

namespace BioProblems.Proofs.OvarianReceptorReadouts

/- PMC13195835 · Methods, H-score, migration speed, wound closure and nuclear GR ratio · https://pmc.ncbi.nlm.nih.gov/articles/PMC13195835/ -/
theorem solution_norm (x y : ℝ) : (step x y)^2=x^2+y^2 := by
  exact Real.sq_sqrt (by positivity)
theorem solution_rotation (x y a b : ℝ) (h : a^2+b^2=1) :
    step (a*x-b*y) (b*x+a*y) = step x y := by
  unfold step
  congr 1
  linear_combination (x^2+y^2)*h
theorem solution_counterexample : printed 3 4=12 ∧ step 3 4=5 ∧
    printed 3 0 ≠ step 3 0 ∧ ((1:ℝ)-0)^2 ≠ (1-1)^2 := by
  norm_num [printed,step]
theorem solution_scaling (t x y : ℝ) (ht : 0 ≤ t) :
    step (t*x) (t*y)=t*step x y := by
  unfold step
  rw [show (t*x)^2+(t*y)^2=t^2*(x^2+y^2) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]
theorem solution_signal (z u t a b : ℝ) (hz : 0 < z) (hu : u < t)
    (ha : 0 < a) (hb : a < b) : ratio (z*u) (z*t) a b = ratio u t a b := by
  unfold ratio
  rw [← mul_sub]
  have htu := sub_pos.mpr hu
  have hba := sub_pos.mpr hb
  field_simp
theorem solution_signal_counter :
    ((6:ℝ)/2)/((14-2)/(6-2))=1 ∧ ratio 6 14 2 6=3/2 ∧
    ((12:ℝ)/2)/((28-2)/(6-2)) ≠ 1 := by norm_num [ratio]
theorem solution_closure (a b : ℝ) (ha : 0 < a) :
    0 ≤ (a-b)/a ∧ (a-b)/a ≤ 1 ↔ 0 ≤ b ∧ b ≤ a := by
  rw [le_div_iff₀ ha,zero_mul, div_le_iff₀ ha]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
theorem solution_index_fix (x y z : ℝ) : (z-x)-(z-y)=y-x ∧
    (z-x=z-y ↔ x=y) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith
theorem solution_score (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a+b+c+d=100) :
    0 ≤ b+2*c+3*d ∧ b+2*c+3*d ≤ 300 := by constructor <;> linarith

end BioProblems.Proofs.OvarianReceptorReadouts
