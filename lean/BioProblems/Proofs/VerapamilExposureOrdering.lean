import BioProblems.Statements.VerapamilExposureOrdering

noncomputable section
namespace BioProblems.Proofs.VerapamilExposureOrdering
open BioProblems.Statements.VerapamilExposureOrdering

theorem solution_area_iff {d a b v h k c : ℝ} (hd : 0<d) (hv : 0<v) (hh : 0<h) (hab : a<b) :
    flux d a v h k c < flux d b v h k c ↔ c < k := by
  unfold flux
  rw [div_lt_div_iff_of_pos_right (mul_pos hv hh), ← sub_pos, ← sub_mul, ← mul_sub,
    mul_pos_iff_of_pos_left (mul_pos hd (sub_pos.mpr hab)), sub_pos]

theorem solution_saturation (d s v h k : ℝ) : flux d s v h k k = 0 := by simp [flux]

theorem solution_interval (k z A B : ℝ) :
    k-(k-(k-z)*Real.exp (-A)) - (k-z)*Real.exp (-A) = 0 ∧
    k-(k-(k-(k-z)*Real.exp (-A)))*Real.exp (-B) = k-(k-z)*Real.exp (-(A+B)) := by
  rw [neg_add, Real.exp_add]; constructor <;> ring

theorem solution_label_swap : (39.57:ℝ) ≠ 81.48 ∧ (81.48:ℝ) > 2*39.57 ∧
    (39.57:ℝ)<70.11 := by norm_num

theorem solution_means : (155.08:ℝ)/116.21 ∈ Set.Ioo 1.33 1.34 ∧
    (208.15:ℝ)/116.21 ∈ Set.Ioo 1.79 1.80 ∧ (45.34:ℝ)/26.47 ∈ Set.Ioo 1.71 1.72 := by
  norm_num [Set.mem_Ioo]

end BioProblems.Proofs.VerapamilExposureOrdering
