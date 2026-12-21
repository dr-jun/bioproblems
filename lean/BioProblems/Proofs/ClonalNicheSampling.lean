import BioProblems.Statements.ClonalNicheSampling
open BioProblems.Statements.ClonalNicheSampling

namespace BioProblems.Proofs.ClonalNicheSampling

/- PMC6488293, Fig 2A, Methods, author response and Supplementary file 1, Model Matlab Code steps 1–5 · https://doi.org/10.7554/eLife.39950 -/
theorem solution_capacity (ι : Type) [Fintype ι] (x : ι → ℝ) :
    ∑ i, cap (x i) = ∑ i, x i - ∑ i, max 0 (x i-1) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cap
  rcases le_total (x i) 1 with h | h
  · rw [min_eq_right h,max_eq_left (by linarith),sub_zero]
  · rw [min_eq_left h,max_eq_right (by linarith)]
    ring
theorem solution_capped_sample :
    cap (4/3)+cap (1/3)+cap (1/3)=5/3 ∧
    cap (4/3)*cap (1/3)*cap (1/3)=1/9 := by norm_num [cap]
theorem solution_mutations (s : ℝ) (n : ℕ) :
    (1+s)^(n+1)-(1+s)^n=s*(1+s)^n := by rw [pow_succ];ring
theorem solution_variance (p : ℝ) (h : 0<p) (g : p<1) : 0<p*(1-p) :=
  mul_pos h (sub_pos.mpr g)

theorem solution_initial_counter : (if (1:ℕ)≥3 then 1 else 1)=1 ∧ ¬ ((1:ℕ)≥3) := by decide
theorem solution_corrected_mask (t u : ℕ) (h : t ≠ 1) :
    (if t≥u then 1 else t)=1 ↔ u≤t := by
  by_cases k : u≤t <;> simp [k,h]

end BioProblems.Proofs.ClonalNicheSampling
