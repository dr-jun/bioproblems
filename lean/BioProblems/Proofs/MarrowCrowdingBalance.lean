import BioProblems.Statements.MarrowCrowdingBalance
open BioProblems.Statements.MarrowCrowdingBalance

namespace BioProblems.Proofs.MarrowCrowdingBalance

/- PMC11919261 · Model development, hematopoiesis feedback and MDS crowding equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC11919261/ -/
theorem solution_exact (m o x y : ℝ) (h : 0 < x+y) :
    ratio m o (x+y) < 1 ↔ o-y < x-m := by
  unfold ratio
  rw [div_lt_one h]
  constructor <;> intro hu <;> linarith

theorem solution_power (m o x y g : ℝ) (h : 0 < x+y)
    (hn : 0 ≤ m+o) (hg : 0 < g) :
    ratio m o (x+y) ^ g < 1 ↔ o-y < x-m := by
  rw [← solution_exact m o x y h]
  have h0 : 0 ≤ ratio m o (x+y) := div_nonneg hn h.le
  simpa using (Real.rpow_lt_rpow_iff h0 (by norm_num : (0:ℝ) ≤ 1) hg)

theorem solution_counter :
    (1:ℝ)<2 ∧ 1 < ratio 1 5 (2+3) ^ (2:ℕ) := by norm_num [ratio]

theorem solution_reallocation (m o t z g : ℝ) :
    ratio (m-z) (o+z) t ^ g = ratio m o t ^ g := by
  unfold ratio
  rw [show m-z+(o+z)=m+o by ring]

theorem solution_ratio_slope (m o y t : ℝ) (ht : 0 < t) (hy : o < y) :
    ratio m o t < ratio m y t :=
  div_lt_div_of_pos_right (by linarith) ht

theorem solution_excess (p f k h q : ℝ) :
    ((1+p)*k-f*h-q)-(k-h-q) = p*k+(1-f)*h := by ring

theorem solution_order (p f k h q : ℝ) (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hf : f ≤ 1) (hh : 0 ≤ h) :
    k-h-q ≤ (1+p)*k-f*h-q := by
  apply sub_nonneg.mp
  rw [solution_excess]
  exact add_nonneg (mul_nonneg hp hk) (mul_nonneg (sub_nonneg.mpr hf) hh)

end BioProblems.Proofs.MarrowCrowdingBalance
