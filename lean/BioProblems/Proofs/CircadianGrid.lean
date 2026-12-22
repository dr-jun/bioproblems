import BioProblems.Statements.CircadianGrid

namespace BioProblems.Proofs.CircadianGrid
open BioProblems.Statements.CircadianGrid

theorem solution_order (x y m n : ℝ) :
    clockCost x y ≤ clockCost m n ↔ 7*(x-m) ≤ 3*(n-y) := by
  unfold clockCost
  constructor <;> intro h <;> linarith

theorem solution_exact {ι : Type} (m v : ι → ℝ) (i : ι) :
    (∀ j, clockCost (m i) (v i) ≤ clockCost (m j) (v j)) ↔
    (∀ j, 7*(m i-m j) ≤ 3*(v j-v i)) := forall_congr' fun _ => solution_order _ _ _ _

theorem solution_robust (x y m n e : ℝ) (h : clockCost x y+2*e < clockCost m n)
    (a b : ℝ) (ha : a ≤ clockCost x y+e) (hb : clockCost m n-e ≤ b) : a < b := by
  linarith

theorem solution_grid {ι : Type} (f : ℝ → ℝ) (t : ι → ℝ) (j : ι) (L : ℝ)
    (hL : 0 ≤ L) (hbest : ∀ i, f (t j) ≤ f (t i))
    (hlip : ∀ x y, f x - f y ≤ L*|x-y|)
    (z : ℝ) (hnear : ∃ i, |t i-z| ≤ 0.05) :
    f (t j) ≤ f z + 0.05*L := by
  obtain ⟨i,hi⟩ := hnear
  linarith [hlip (t i) z,mul_le_mul_of_nonneg_left hi hL,hbest i]

theorem solution_adversary (t : ℝ) (ht : 0 < t) (h : t < 0.1) :
    t*(t-0.1) < 0 ∧ ∀ n : ℕ, 0 ≤ ((n:ℝ)/10)*((n:ℝ)/10-0.1) := by
  refine ⟨mul_neg_of_pos_of_neg ht (sub_neg.mpr h),?_⟩
  rintro (_|n)
  · norm_num
  · push_cast
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem solution_slope (u : ℝ) : u*(1-u) ≤ 1/4 ∧ (u*(1-u)=1/4 ↔ u=1/2) := by
  refine ⟨by nlinarith [sq_nonneg (u-1/2)],?_⟩
  constructor
  · intro h
    have h1 : (u-1/2)^2=0 := by linarith
    linarith [sq_eq_zero_iff.mp h1]
  · intro h
    rw [h]; norm_num

end BioProblems.Proofs.CircadianGrid
