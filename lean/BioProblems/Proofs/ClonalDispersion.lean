import BioProblems.Statements.ClonalDispersion
open BioProblems.Statements.ClonalDispersion

namespace BioProblems.Proofs.ClonalDispersion

/- PMC13644795 · Fig 5F and diversity score, 30 principal components, peak entropy · https://pmc-oa-opendata.s3.amazonaws.com/PMC13644795.1/PMC13644795.1.xml -/
theorem solution_spread (n : ℕ) (hn : 0 < n) (r : Fin n → ℝ) :
    ∑ i, (r i - radius n r)^2 = ∑ i, (r i)^2 - (n:ℝ)*(radius n r)^2 := by
  have hm : (∑ i, r i) = (n:ℝ)*radius n r := by unfold radius; field_simp
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hm,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
theorem solution_bound (n : ℕ) (hn : 0 < n) (r : Fin n → ℝ) :
    (n:ℝ)*(radius n r)^2 ≤ ∑ i, (r i)^2 := by
  rw [← sub_nonneg,← solution_spread n hn r]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
theorem solution_nonidentifiable : radius 4 ![2,0,0,2] = radius 2 ![1,1] ∧
    ((2:ℝ)^2 + 2^2)/4 ≠ (1^2+1^2)/2 := by
  norm_num [radius,Fin.sum_univ_succ]
theorem solution_between (a b x y : ℝ) (h : 0 < a+b) :
    a*x^2+b*y^2-(a*x+b*y)^2/(a+b)=a*b*(x-y)^2/(a+b) := by field_simp; ring

end BioProblems.Proofs.ClonalDispersion
