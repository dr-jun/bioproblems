import BioProblems.Statements.FibroblastTensionSwitch
open BioProblems.Statements.FibroblastTensionSwitch

namespace BioProblems.Proofs.FibroblastTensionSwitch

/- PMC11033709 · Eq. (1), Eq. (3), Fig. 2, Appendix (A1)–(A10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11033709/ -/
theorem solution_grid :
    0 < grid 2 ∧ grid 3 < 0 ∧ grid 6 < 0 ∧ 0 < grid 7 ∧ 0 < grid 9 ∧ grid 10 < 0 := by
  norm_num [grid]
theorem solution_three (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc (2/10) 1))
    (hg : ∀ i : ℕ, i ∈ [2,3,6,7,9,10] → f (i/10) = grid i) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ f a = 0 ∧ f b = 0 ∧ f c = 0 := by
  obtain ⟨a2,a3,a6,a7,a9,a10⟩ := solution_grid
  rw [← hg 2 (by decide)] at a2
  rw [← hg 3 (by decide)] at a3
  rw [← hg 6 (by decide)] at a6
  rw [← hg 7 (by decide)] at a7
  rw [← hg 9 (by decide)] at a9
  rw [← hg 10 (by decide)] at a10
  norm_num at a2 a3 a6 a7 a9 a10
  rw [show (1/5:ℝ) = 2/10 by norm_num] at a2
  rw [show (3/5:ℝ) = 6/10 by norm_num] at a6
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' (show (2/10:ℝ) ≤ 3/10 by norm_num)
    (hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num))) (show (0:ℝ) ∈ _ from ⟨a3.le,a2.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc (show (6/10:ℝ) ≤ 7/10 by norm_num)
    (hc.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))) (show (0:ℝ) ∈ _ from ⟨a6.le,a7.le⟩)
  obtain ⟨c,hc',ec⟩ := intermediate_value_Icc' (show (9/10:ℝ) ≤ 1 by norm_num)
    (hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) (show (0:ℝ) ∈ _ from ⟨a10.le,a9.le⟩)
  exact ⟨a,b,c,by linarith [ha.2,hb.1],by linarith [hb.2,hc'.1],ea,eb,ec⟩
theorem solution_curvature (x n : ℝ) (hn : 0 < n) (hx : 0 < x) (hu : x < 1) :
    (x ≤ 1/2 → 0 < n*x*(1-x)^2 + 1-2*x) ∧
    (1/2 ≤ x → n*(1-x)*(1-3*x)-2 < 0) := by
  constructor
  · intro h
    have hp : 0 < n*x*(1-x)^2 := by have : 0 < 1-x := by linarith
                                    positivity
    linarith
  · intro h
    have hp : 0 < n*(1-x)*(3*x-1) :=
      mul_pos (mul_pos hn (by linarith)) (by linarith)
    linarith
theorem solution_stationary (u v w p d J : ℝ) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    let X := J*(1+w*(p+d)/(v*d))/u
    let Y := J*(p+d)/(v*d)
    let Z := J/d
    J-u*X+w*Y=0 ∧ u*X-(w+v)*Y+p*Z=0 ∧ v*Y-(p+d)*Z=0 := by
  dsimp
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring
theorem solution_printed : (1:ℝ)-(1+1*(1+1))+1*(2+1) = 1 ∧
    (1:ℝ)+0 ≠ 0*1+1*0 ∧ (2:ℝ)/3*2 ≠ 2/3 := by norm_num
theorem solution_mean (p : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (i:ℝ)*p i =
      ∑ i ∈ Finset.range n, ((i:ℝ)+1)*p (i+1) := by
  rw [Finset.sum_range_succ']
  simp
theorem solution_product (p r : ℕ → ℝ) (h : ∀ i, p (i+1)=p i*r i) (n : ℕ) :
    p n = p 0 * ∏ i ∈ Finset.range n, r i := by
  induction n with
  | zero => simp
  | succ n ih => rw [h,ih,Finset.prod_range_succ,mul_assoc]

end BioProblems.Proofs.FibroblastTensionSwitch
