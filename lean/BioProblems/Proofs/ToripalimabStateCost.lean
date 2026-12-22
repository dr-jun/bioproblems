import BioProblems.Statements.ToripalimabStateCost
open BioProblems.Statements.ToripalimabStateCost

namespace BioProblems.Proofs.ToripalimabStateCost

/- PMC10258326 · Partitioned survival and willingness to pay, Tables 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10258326/ -/
theorem solution_partition (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y-x ∧ 0 ≤ 1-y ∧ x+(y-x)+(1-y)=1) ↔
      0 ≤ x ∧ x ≤ y ∧ y ≤ 1 := by
  simp only [sub_nonneg]
  simp

theorem solution_utility (a b x y : ℝ) : a*x+b*(y-x) = (a-b)*x+b*y := by ring

theorem solution_robust (q c q' c' : ℝ) (hq : 1/200 < q) (hu : |q'-q| ≤ 1/200)
    (hv : |c'-c| ≤ 1/2) (h : 0 < lowerNet c q) : c'/q' < 37654 := by
  have h1 := (abs_le.mp hu).1
  have h2 := (abs_le.mp hv).2
  unfold lowerNet at h
  rw [div_lt_iff₀ (by linarith : 0 < q')]
  linarith

theorem solution_all_scenarios :
    0 < lowerNet 18501 (57/100) ∧ 0 < lowerNet 23080 (71/100) ∧
    0 < lowerNet 24393 (75/100) ∧ 0 < lowerNet 19037 (57/100) ∧
    |(18501:ℝ)/32237-57/100| < 1/200 ∧ |(23080:ℝ)/32494-71/100| < 1/200 ∧
    |(24393:ℝ)/32559-75/100| < 1/200 ∧ |(19037:ℝ)/33171-57/100| < 1/200 := by
  norm_num [lowerNet,abs_lt]

theorem solution_boundary (x y r : ℝ) (hy : 0 < y) :
    x/y=r ↔ r*y-x=0 := by
  rw [div_eq_iff hy.ne',sub_eq_zero,eq_comm]

theorem solution_display :
    (45268:ℝ)-26768≠18501 ∧
    |((452684:ℝ)/10-267676/10)-18501| < 1/2 ∧
    |(452684:ℝ)/10-45268| < 1/2 ∧ |(267676:ℝ)/10-26768| < 1/2 := by
  norm_num [abs_lt]

theorem solution_four_grids (c q : ℝ)
    (row : (c=18501 ∧ q=57/100) ∨ (c=23080 ∧ q=71/100) ∨
      (c=24393 ∧ q=75/100) ∨ (c=19037 ∧ q=57/100))
    (x y : ℝ) (hx : |x-c| ≤ 1/2) (hy : |y-q| ≤ 1/200) :
    x/y < 37654 := by
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact solution_robust _ _ _ _ (by norm_num) hy hx (by norm_num [lowerNet])

end BioProblems.Proofs.ToripalimabStateCost
