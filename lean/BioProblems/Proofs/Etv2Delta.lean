import BioProblems.Statements.Etv2Delta
open BioProblems.Statements.Etv2Delta

namespace BioProblems.Proofs.Etv2Delta

/- PMC9458468 · Eqs 2–5, BioTIP Step C, Fig 6 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9458468.1/PMC9458468.1.xml -/
theorem solution_mean (n : ℕ) (x : Fin n → ℝ) (m q : ℝ) (hm : ∑ i, x i = n*m) :
    ∑ i, shrink q m (x i) = n*m := by
  unfold shrink
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
theorem solution_absolute (x l : ℝ) (h : l ≤ 1) :
    |shrink l 0 x| = (1-l)*|x| := by simp [shrink,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
theorem solution_crossing :
    (3:ℝ)/4/(1/2) > 1/2/(1/2) ∧ shrink (3/4) 0 (3/4)/(1/2) < 1/2/(1/2) := by
  norm_num [shrink]
theorem solution_gap (x y a b e : ℝ) (h : 2*e < x-y) (ha : x-e ≤ a) (hb : b ≤ y+e) :
    b < a := by linarith
theorem solution_tie (x y : ℝ) (h : y ≤ x) :
    x-(x-y)/2 = y+(x-y)/2 ∧ 0 ≤ (x-y)/2 := by constructor <;> linarith

end BioProblems.Proofs.Etv2Delta
