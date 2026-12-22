import BioProblems.Statements.PembrolizumabProfileDesign

namespace BioProblems.Proofs.PembrolizumabProfileDesign

/- PMC10771435 · Results Figs. 5–8, protocol set P, sensitivity table, Methods profile likelihood and site-of-action model · https://pmc.ncbi.nlm.nih.gov/articles/PMC10771435/ -/
open BioProblems.Statements.PembrolizumabProfileDesign

theorem solution_horizon (t : ℕ × ℕ × ℕ) (h : window t) :
    1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 30 := by
  unfold window at h
  omega

theorem solution_window_card :
    ((Finset.Icc (5:ℕ) 10).product (Finset.Icc (16:ℕ) 30)).card = 90 := by
  norm_num [Finset.card_product,Nat.card_Icc]

theorem solution_counts : Nat.choose 30 2 = 435 ∧ Nat.choose 30 3 = 4060 := by decide

theorem solution_printed_rate :
    (22:ℝ)/100 < 100/435 ∧ (100:ℝ)/435 < 24/100 ∧ (100:ℝ)/435 ≠ 2/100 := by norm_num

theorem solution_six_seven :
    (6:ℝ)*100/435 < 14/10 ∧ (7:ℝ)*100/435 > 16/10 := by norm_num

theorem solution_information (a b x y : ℝ) :
    (a^2+x^2)*(b^2+y^2)-(a*b+x*y)^2=(a*y-b*x)^2 := by ring

theorem solution_one_measure (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x+b*y=0 := by
  refine ⟨b,-a,?_,by ring⟩
  simpa only [ne_eq,neg_eq_zero,or_comm] using h

theorem solution_bounded_not_unique :
    ((-1:ℝ)^2-1)^2 = 0 ∧ ((1:ℝ)^2-1)^2 = 0 ∧ (-1:ℝ) ≠ 1 ∧
    ∀ x : ℝ, (x^2-1)^2 ≤ 1 → x^2 ≤ 2 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro x h
  nlinarith [sq_nonneg (x^2-2)]

theorem solution_rounding :
    225/1000 < (100:ℝ)/435 ∧ (100:ℝ)/435 < 235/1000 ∧
    1375/1000 < (600:ℝ)/435 ∧ (600:ℝ)/435 < 1385/1000 ∧
    1605/1000 < (700:ℝ)/435 ∧ (700:ℝ)/435 < 1615/1000 := by norm_num

end BioProblems.Proofs.PembrolizumabProfileDesign
