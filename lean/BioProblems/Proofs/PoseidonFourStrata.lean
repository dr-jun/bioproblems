import BioProblems.Statements.PoseidonFourStrata
open BioProblems.Statements.PoseidonFourStrata

namespace BioProblems.Proofs.PoseidonFourStrata

/- PMC11484735 · Survival extrapolation, Base-case analysis Table 1, scenario analysis Table S9 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11484735/ -/
theorem solution_envelope (w q c a b u v : ℝ)
    (l : 100000 ≤ w) (r : w ≤ 150000)
    (hq : q-a ≤ u+1/100) (hc : v-1 ≤ c-b)
    (h₁ : 100000*(u+1/100) < v-1) (h₂ : 150000*(u+1/100) < v-1) :
    benefit w q c < benefit w a b := by
  have h : w*(u+1/100) < v-1 := by
    rcases le_total 0 (u+1/100) with hp|hp
    · exact (mul_le_mul_of_nonneg_right r hp).trans_lt h₂
    · exact (mul_le_mul_of_nonpos_right l hp).trans_lt h₁
  unfold benefit
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ w by linarith)]

theorem solution_price (w q c a b rebate : ℝ) :
    (benefit w a b ≤ benefit w q (c-rebate) ↔ c-b-w*(q-a) ≤ rebate) ∧
    (benefit w a b = benefit w q (c-rebate) ↔ rebate = c-b-w*(q-a)) := by
  unfold benefit
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_text_counter (c b : ℝ) (hc : 257723.5 ≤ c) (hc' : c ≤ 257724.5)
    (hb : 133170.5 ≤ b) (hb' : b ≤ 133171.5) :
    c-b ≠ 124533 ∧ 124552 ≤ c-b ∧ c-b ≤ 124554 ∧ (257724 : ℝ)-133171 = 124553 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem solution_free_comparator (w : ℝ) (l : 100000 ≤ w) (r : w ≤ 150000) :
    benefit w 0.88 133171 < benefit w 1.12 155978 ∧
    benefit w 1.12 155978 < benefit w 0.89 93211 := by
  unfold benefit
  constructor <;> linarith

theorem solution_abstract_counter :
    ¬ benefit 100000 1.36 262377 ≤ benefit 100000 1.35 307168 := by
  norm_num [benefit]

theorem solution_abstract_repair (w : ℝ) (l : 100000 ≤ w) (r : w ≤ 150000) :
    benefit w 1.35 307168 < benefit w 1.36 262377 ∧
    benefit w 1.06 257724 < benefit w 0.95 195531 ∧
    benefit w 1.15 274578 < benefit w 1.12 224783 ∧
    benefit w 1.12 266399 < benefit w 0.89 184473 := by
  unfold benefit
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem solution_all_strata (w : ℝ) (_l : 100000 ≤ w) (r : w ≤ 150000) :
    benefit w 1.36 262377 < benefit w 0.88 133171 ∧
    benefit w 0.95 195531 < benefit w 0.88 133171 ∧
    benefit w 1.12 224783 < benefit w 0.88 133171 ∧
    benefit w 0.89 184473 < benefit w 0.88 133171 := by
  unfold benefit
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end BioProblems.Proofs.PoseidonFourStrata
