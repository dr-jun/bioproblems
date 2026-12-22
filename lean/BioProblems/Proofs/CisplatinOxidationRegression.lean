import BioProblems.Statements.CisplatinOxidationRegression

noncomputable section
namespace BioProblems.Proofs.CisplatinOxidationRegression
open BioProblems.Statements.CisplatinOxidationRegression

theorem solution_squares {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    ∑ i, (y i-w*x i)^2 =
      squaredCost (∑ i, x i^2) (∑ i, x i*y i) (∑ i, y i^2) w := by
  unfold squaredCost
  rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (by intros; ring)
theorem solution_unique {a : ℝ} (ha : 0<a) (b c w : ℝ) (h : w≠b/a) :
    squaredCost a b c (b/a) < squaredCost a b c w := by
  have e : squaredCost a b c w-squaredCost a b c (b/a)=a*(w-b/a)^2 := by
    unfold squaredCost
    field_simp
    ring
  exact sub_pos.mp (e.symm ▸ (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h))))
theorem solution_no_signal (c w : ℝ) : squaredCost 0 0 c w=c := by simp [squaredCost]
theorem solution_aic_counterexample :
    (-66.32:ℝ)< -61.90 ∧ (-61.90:ℝ)-(-66.32)=4.42 := by norm_num
theorem solution_aic_corrected {a b : ℝ} (ha : |a+66.32|≤0.005)
    (hb : |b+61.90|≤0.005) : a<b ∧ 4.41≤b-a ∧ b-a≤4.43 := by
  rw [abs_le] at ha hb
  constructor
  · linarith
  constructor <;> linarith
theorem solution_observations (t z : ℝ) : joint t z z=0.938*z := by
  unfold joint
  ring
theorem solution_intervention (t x y z : ℝ) : joint t x z-joint t y z=t*(x-y) := by
  unfold joint
  ring
theorem solution_nonidentification :
    (∀ z, joint 0 z z=joint 0.938 z z) ∧ joint 0 1 0≠joint 0.938 1 0 := by
  constructor
  · intro z
    rw [solution_observations,solution_observations]
  · norm_num [joint]

end BioProblems.Proofs.CisplatinOxidationRegression
