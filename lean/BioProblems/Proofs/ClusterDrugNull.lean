import BioProblems.Statements.ClusterDrugNull
open BioProblems.Statements.ClusterDrugNull

namespace BioProblems.Proofs.ClusterDrugNull

/- arXiv:2209.04364 · Methods, Problem setup, Methods compared, Simulation scenarios, PROUD trial · https://arxiv.org/abs/2209.04364 -/
open Finset

theorem solution_exact {ι : Type} (Ω : Finset ι) (w score : ι → ℝ)
    (hw : ∀ i ∈ Ω, 0 ≤ w i) (α : ℝ) (ha : 0 ≤ α) :
    ∑ i ∈ Ω.filter (fun i => tail Ω w score i ≤ α), w i ≤ α := by
  classical
  let S := Ω.filter (fun i => tail Ω w score i ≤ α)
  change ∑ i ∈ S, w i ≤ α
  by_cases h : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image S score h
    apply le_trans _ (mem_filter.mp hi).2
    unfold tail
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, hmin j hj⟩)
      (fun j hj _ => hw j (mem_filter.mp hj).1)
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact ha

theorem solution_tie_probability (a u v : ℝ) (h : u ≤ a) (h' : a ≤ u+v) (hv : 0 < v) :
    0 ≤ (a-u)/v ∧ (a-u)/v ≤ 1 ∧ u+v*((a-u)/v) = a := by
  refine ⟨div_nonneg (by linarith) hv.le, (div_le_iff₀ hv).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem solution_odds_direction :
    (0.033 : ℝ)*(1-0.066)/((1-0.033)*0.066) = 467/967 ∧
    Real.log (467/967) < 0 ∧ Real.log (967/467) > 0 := by
  exact ⟨by norm_num, Real.log_neg (by norm_num) (by norm_num), Real.log_pos (by norm_num)⟩

theorem solution_zero_cv (s r : ℝ) (hs : 5 < s) (hr : 0 < r) :
    (s-5)+(s-5)^2/r > (s*0)^2 ∧ (s-5)+5 = s := by
  have h := div_nonneg (sq_nonneg (s-5)) hr.le
  constructor <;> linarith

theorem solution_nb_parameters (m v : ℝ) (hm : 0 < m) (hv : m < v) :
    0 < m^2/(v-m) ∧ m+m^2/(m^2/(v-m)) = v := by
  have h := sub_pos.mpr hv
  constructor
  · positivity
  · field_simp
    ring

end BioProblems.Proofs.ClusterDrugNull
