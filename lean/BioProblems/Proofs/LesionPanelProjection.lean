import BioProblems.Statements.LesionPanelProjection

noncomputable section
namespace BioProblems.Proofs.LesionPanelProjection
open BioProblems.Statements.LesionPanelProjection

theorem solution_projection {ι : Type} [Fintype ι] (r d : ι → ℝ) :
    energy (fun i => r i+d i) = energy r + 2*(∑ i, r i*d i)+energy d := by
  unfold energy
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem solution_optimal {ι : Type} [Fintype ι] (r d : ι → ℝ) (h : 0 ≤ ∑ i, r i*d i) :
    energy r+energy d ≤ energy (fun i => r i+d i) := by
  rw [solution_projection]
  linarith
theorem solution_unique_output {ι : Type} [Fintype ι] (r d : ι → ℝ)
    (h : 0 ≤ ∑ i, r i*d i) (he : energy (fun i => r i+d i) = energy r) (j : ι) :
    d j = 0 := by
  have hu := solution_optimal r d h
  have hj : d j ^ 2 ≤ energy d :=
    Finset.single_le_sum (f:=fun i => d i ^ 2) (fun i _ => sq_nonneg (d i)) (Finset.mem_univ j)
  nlinarith
theorem solution_ceiling : (2:ℝ)*60>110 ∧ ∀ x : ℝ, 2*x≤110 →
    (55-100)^2+(2*55-100)^2 ≤ (x-100)^2+(2*x-100)^2 := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  nlinarith [sq_nonneg (x-55)]
theorem solution_necessity (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*a+t^2*b) : 0 ≤ a := by
  by_contra! ha
  have hd : 0 < b-a := by linarith
  let t := -a/(b-a)
  have ht : 0 < t := div_pos (by linarith) hd
  have h1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : t*(b-a) = -a := div_mul_cancel₀ _ hd.ne'
  have hn : 2*a+t*b < 0 := by nlinarith [mul_neg_of_pos_of_neg ht ha]
  nlinarith [h t ht h1,mul_neg_of_pos_of_neg ht hn]
theorem solution_table_audit : (110:ℕ) ≠ 100 ∧ (8648:ℕ)-7141=1507 ∧
    (8473:ℕ)-7523=950 ∧ (1507:ℕ)>1500 := by decide
theorem solution_separation (a b c : ℝ) (h : a≤b) (he : b<c) : a ≠ c := by linarith

end BioProblems.Proofs.LesionPanelProjection
