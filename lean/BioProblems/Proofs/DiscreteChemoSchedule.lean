import BioProblems.Statements.DiscreteChemoSchedule

open BioProblems.Statements.DiscreteChemoSchedule

/- exactForwardSingleStage, MILP, stoMILP, moreEffectiveConc and nestedEulerApprox
   https://arxiv.org/src/2111.02000 -/
namespace BioProblems.Proofs.DiscreteChemoSchedule
noncomputable section

theorem solution_counter : (∀ _i : Fin 2, minusRule 60 (1/2) 100) ∧
    (∑ _i : Fin 2, (60:ℝ)) > 100 := by
  norm_num [minusRule]
theorem solution_correct {ι : Type} [Fintype ι] (x p : ι → ℝ) (s : ℝ)
    (hp : ∑ i, p i = 1) (h : ∀ i, plusRule (x i) (p i) s) : ∑ i, x i ≤ s := by
  calc
    _ ≤ ∑ i, s*p i := Finset.sum_le_sum fun i _ => h i
    _ = s := by rw [← Finset.mul_sum, hp, mul_one]
theorem solution_strict : (80:ℝ)+20 ≤ 100 ∧ ¬ plusRule 80 (1/2) 100 := by
  norm_num [plusRule]
theorem solution_stable (a : ℝ) : |1-a|<1 ↔ 0<a ∧ a<2 := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith
theorem solution_order (x y w v : ℕ → ℝ) (a : ℝ) (ha : a≤1)
    (h : x 0 ≤ y 0) (e : ∀ i, v i ≤ w i)
    (hx : ∀ i, x (i+1)=step (x i) a (w i))
    (hy : ∀ i, y (i+1)=step (y i) a (v i)) (n : ℕ) : x n ≤ y n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [hx,hy]
    exact sub_le_sub (mul_le_mul_of_nonneg_left ih (by linarith : 0≤1-a)) (e n)
theorem solution_mccormick_gap : (0:ℝ) ≤ 1/2 ∧ (0:ℝ) ≥ 1/2+1/2-1 ∧
    (0:ℝ) ≠ (1/2)*(1/2) := by norm_num

end
end BioProblems.Proofs.DiscreteChemoSchedule
