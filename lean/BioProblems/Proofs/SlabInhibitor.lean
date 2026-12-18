import BioProblems.Statements.SlabInhibitor

open BioProblems.Statements.SlabInhibitor

/- ce1–ce5, set, obj, exi, exi-oc, adj, os, thm:os
   https://arxiv.org/src/2410.14114 -/
namespace BioProblems.Proofs.SlabInhibitor
noncomputable section

theorem solution_variational {M x y : ℝ} (hm : 0 ≤ M) (hy : y ∈ Set.Icc 0 M) :
    (clip M x-x)*(y-clip M x) ≥ 0 := by
  unfold clip
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,min_eq_right hm]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.1)
  rw [max_eq_right h]
  rcases le_total x M with k|k
  · simp [min_eq_right k]
  · rw [min_eq_left k]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr k) (sub_nonpos.mpr hy.2)

theorem solution_gap {M B L y : ℝ} (hm : 0 ≤ M) (hb : 0 < B) (hy : y ∈ Set.Icc 0 M) :
    let p := clip M (L/(2*B))
    B*(y-p)^2 ≤ cost B L y-cost B L p := by
  intro p
  have he : L = 2*B*(L/(2*B)) := by field_simp
  have h : 0 ≤ (2*B*p-L)*(y-p) := by
    rw [show 2*B*p-L = 2*B*(p-L/(2*B)) by linarith,mul_assoc]
    exact mul_nonneg (by positivity) (solution_variational hm hy)
  unfold cost
  linarith

theorem solution_zero_penalty {L x M : ℝ} (h : 0 < L) (hx : x < M) :
    cost 0 L M < cost 0 L x := by
  unfold cost
  nlinarith

theorem solution_initial_endpoint : (∀ x ∈ Set.Icc (0:ℝ) 1, (1:ℝ) ∈ Set.Icc 0 1) ∧
    (1:ℝ) ∉ Set.Ioo 0 1 := by simp

theorem solution_short_time {X Y c t : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : X+Y ≤ c*t*(X+Y)) (hk : c*t < 1) : X=0 ∧ Y=0 := by
  have hw : X+Y ≤ 0 := le_of_not_gt fun k => by nlinarith [mul_lt_mul_of_pos_right hk k]
  constructor <;> linarith

end
end BioProblems.Proofs.SlabInhibitor
