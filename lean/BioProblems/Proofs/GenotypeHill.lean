import BioProblems.Statements.GenotypeHill

namespace BioProblems.Proofs.GenotypeHill
open BioProblems.Statements.GenotypeHill

theorem solution_ranking :
    (1:ℝ)+1/256 > 1/4+1/4 ∧ (1:ℝ)*(1/256)<1/4*(1/4) := by norm_num

theorem solution_joint (p q r s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) :
    p*q < r*s ↔ Real.log p+Real.log q < Real.log r+Real.log s := by
  rw [← Real.log_mul hp.ne' hq.ne',← Real.log_mul hr.ne' hs.ne']
  exact (Real.log_lt_log_iff (by positivity : 0 < p*q) (by positivity : 0 < r*s)).symm

theorem solution_geometric (a w r : ℝ) (hw : w ≠ 0) (hr : r ≠ 1) :
    (hillInv a w r 2-hillInv a w r 1)/(hillInv a w r 1-hillInv a w r 0) = r := by
  have h : w*(r-1) ≠ 0 := mul_ne_zero hw (sub_ne_zero.mpr hr)
  simp only [hillInv,pow_one,pow_zero]
  have he : a+w*r-(a+w*1) = w*(r-1) := by ring
  rw [he,div_eq_iff h]
  ring

theorem solution_three (a b w z r s : ℝ) (hw : w ≠ 0) (hz : z ≠ 0)
    (hr : r ≠ 1) (hs : s ≠ 1)
    (h : ∀ i ≤ 2, hillInv a w r i=hillInv b z s i) : r=s ∧ a=b ∧ w=z := by
  have hk : r=s := by
    calc
      r = _ := (solution_geometric a w r hw hr).symm
      _ = s := by rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),solution_geometric b z s hz hs]
  subst s
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  simp only [hillInv,pow_one,pow_zero] at h0 h1
  have h2 : w=z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hr)
    linarith
  exact ⟨rfl,by linarith,h2⟩

theorem solution_two :
    (∀ i ≤ 1, hillInv (1/3) (2/3) (1/4) i=hillInv (1/4) (3/4) (1/3) i) ∧
    hillInv (1/3) (2/3) (1/4) 2 ≠ hillInv (1/4) (3/4) (1/3) 2 := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [hillInv]
  · norm_num [hillInv]

end BioProblems.Proofs.GenotypeHill
