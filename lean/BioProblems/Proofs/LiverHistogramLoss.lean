import BioProblems.Statements.LiverHistogramLoss

noncomputable section
namespace BioProblems.Proofs.LiverHistogramLoss
open BioProblems.Statements.LiverHistogramLoss

theorem solution_actual (p : ℝ) (h : 1<p) :
    signedQ (Real.log p) (Real.log p⁻¹)=0 ∧
    0<absoluteQ (Real.log p) (Real.log p⁻¹) := by
  have hg := Real.log_pos h
  simp only [signedQ, absoluteQ, Real.log_inv,abs_neg,abs_of_pos hg]
  constructor <;> linarith

theorem solution_zero (a b : ℝ) : absoluteQ a b = 0 ↔ a=0 ∧ b=0 := by
  unfold absoluteQ
  constructor
  · intro h
    exact ⟨abs_eq_zero.mp (by linarith [abs_nonneg a,abs_nonneg b]),
      abs_eq_zero.mp (by linarith [abs_nonneg a,abs_nonneg b])⟩
  · rintro ⟨rfl,rfl⟩; norm_num

theorem solution_two_voxel_optimum (a b x : ℝ) :
    absoluteQ (x-a) (x-b) = (b-a)/2 ↔ x ∈ Set.Icc a b := by
  unfold absoluteQ
  constructor
  · intro e
    constructor <;> linarith [le_abs_self (x-a),le_abs_self (x-b),
      neg_le_abs (x-a),neg_le_abs (x-b)]
  · rintro ⟨l,u⟩
    rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr u)]
    ring

theorem solution_cutoff : ¬ ((0.30 : ℝ) > 0.3) ∧ (0.30:ℝ) ≥ 0.3 := by norm_num

theorem solution_partition (x : ℝ) :
    x<0.18 ∨ (0.18≤x ∧ x<0.3) ∨ 0.3≤x := by
  rcases lt_or_ge x 0.18 with h|h
  · exact Or.inl h
  rcases lt_or_ge x 0.3 with h2|h2
  · exact Or.inr (Or.inl ⟨h,h2⟩)
  · exact Or.inr (Or.inr h2)

theorem solution_lower (a b x : ℝ) :
    (b-a)/2 ≤ absoluteQ (x-a) (x-b) := by
  unfold absoluteQ
  linarith [le_abs_self (x-a),neg_le_abs (x-b)]

end BioProblems.Proofs.LiverHistogramLoss
