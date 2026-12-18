import BioProblems.Statements.PyMTCellCalibration

open BioProblems.Statements.PyMTCellCalibration

namespace BioProblems.Proofs.PyMTCellCalibration

noncomputable section

/- PMC8959189 · 10.1371/journal.pcbi.1009953
   Mouse data analysis, displays e018–e020, Tables 1–2, Eqs. (1)–(4). -/
theorem solution_cancellation (a S : ℝ) (hs : 0 < S) : printed a S = 4*a/25 := by
  unfold printed
  field_simp

theorem solution_counterexample :
    printed 45 4 = 36/5 ∧ printed 45 4 ≠ 45/25 ∧
    indexed 45 4 1 = 45/25 ∧ cancer 45 (printed 45 4) ≠ 45*(191/200) := by
  norm_num [printed, indexed, cancer]

theorem solution_unique_scale (a S k : ℝ) (hs : 0 < S) :
    k*S/4 = a/25 ↔ k = (a/25)/(S/4) := by
  rw [eq_div_iff (show S/4 ≠ 0 by positivity), ← mul_div_assoc]

theorem solution_mean (a x y z w : ℝ) (h : 0 < x+y+z+w) :
    let f := indexed a (x+y+z+w)
    (f x + f y + f z + f w)/4 = a/25 := by
  dsimp [indexed]
  field_simp

theorem solution_feasible_iff (a S T r v : ℝ) (ha : 0 < a) (hs : 0 < S) (ht : 0 < T) :
    0 ≤ cancer (total a T v) (indexed a S r) ↔ T*r ≤ 25*S*v := by
  unfold cancer total indexed
  rw [mul_nonneg_iff_of_pos_left (by norm_num), sub_nonneg]
  field_simp

theorem solution_partition (n i : ℝ) :
    cancer n i + dead n i + i = n ∧ cancer n i = 191*dead n i := by
  unfold dead cancer
  constructor <;> ring

/-- At pointwise immune fraction 4 percent the two other shares are exact. -/
theorem solution_pointwise (n : ℝ) :
    cancer n (n/25) = 191*n/200 ∧ dead n (n/25) = n/200 := by
  unfold dead cancer
  constructor <;> ring

-- h,c,r collect the three activation coefficients from Eqs. (1)–(4).
theorem solution_T_balance (n h c r a dn dh dc dr : ℝ) :
    (a-(h+c+r+dn)*n) + (h*n-dh) + (c*n-dc) + (r*n-dr) =
      a-dn*n-dh-dc-dr := by ring

/-- The factor 191/192 is the share of residual cells, whereas the
cancer-to-necrotic ratio is 191. Both use the same reference proportions. -/
theorem solution_ratio_denominators :
    (955:ℝ)/5 ≠ 191/192 ∧ (955:ℝ)/(955+5) = 191/192 ∧ (955:ℝ)/5 = 191 := by
  norm_num

end

end BioProblems.Proofs.PyMTCellCalibration
