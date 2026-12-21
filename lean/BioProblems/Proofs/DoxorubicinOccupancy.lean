import BioProblems.Statements.DoxorubicinOccupancy
open BioProblems.Statements.DoxorubicinOccupancy

namespace BioProblems.Proofs.DoxorubicinOccupancy

/- PMC6533104, (3)–(9), (12), heart and tumour simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6533104.1/PMC6533104.1.xml -/

theorem solution_unique_split (n k x y : ℝ) (hn : 0 ≤ n) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : x < y) : cellTotal n k x < cellTotal n k y := by
  have h : 0 < y := hx.trans_lt hy
  unfold cellTotal
  apply add_lt_add_of_lt_of_le hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hn hk.le) (sub_nonneg.mpr hy.le)]

theorem solution_binding_threshold (n k x p : ℝ) (hk : 0 < k) (hx : 0 ≤ x) :
    p * cellTotal n k x ≤ cellTotal n k x - x ↔
    x = 0 ∨ p*(k+x+n) ≤ n := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, cellTotal]
  rw [or_iff_right h.ne']
  unfold cellTotal
  have h₀ : 0 < k+x := by positivity
  have he : cellTotal n k x = x*(k+x+n)/(k+x) := by
    unfold cellTotal
    field_simp
  change p * cellTotal n k x ≤ cellTotal n k x - x ↔ _
  rw [he, ← mul_div_assoc]
  field_simp
  constructor <;> intro hl <;> linarith only [hl]

theorem solution_return_flow (p q a b c : ℝ) :
    (p+q)*a-p*b+p*(b-a)+q*(c-a) = q*c ∧
    (p+q)*a-p*b-q*c+p*(b-a)+q*(c-a) = 0 := by
  constructor <;> ring

end BioProblems.Proofs.DoxorubicinOccupancy
