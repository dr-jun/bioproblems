import BioProblems.Statements.SquamousExchange

namespace BioProblems.Proofs.SquamousExchange
open BioProblems.Statements.SquamousExchange

theorem solution_strict : StrictMono edgeRate := by
  intro a b h
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 7/5) h)
    (by norm_num : (0:ℝ) < 5/100000)

theorem solution_admissible (j : ℕ) : edgeRate j ≤ 1 ↔ j ≤ 29 := by
  constructor
  · intro h
    by_contra! hn
    have h' := solution_strict.monotone (show 30 ≤ j by omega)
    exact (not_le.mpr (show 1 < edgeRate 30 by norm_num [edgeRate])) (h'.trans h)
  · intro h
    exact (solution_strict.monotone h).trans (by norm_num [edgeRate])

theorem solution_probability (x : ℝ) : 0 ≤ min 1 (max 0 x) ∧ min 1 (max 0 x) ≤ 1 ∧
    (0 ≤ x → x ≤ 1 → min 1 (max 0 x) = x) := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _,
    fun a b => by rw [max_eq_right a,min_eq_right b]⟩

theorem solution_contrast (a b w d : ℝ) :
    (w*(a-b)-d*a)-(w*(b-a)-d*b)=(2*w-d)*(a-b) ∧
    (w*(b-a)-d*a)-(w*(a-b)-d*b)=-(2*w+d)*(a-b) := by constructor <;> ring

theorem solution_negative (a w d : ℝ) (ha : 0 < a) (hw : 0 < w) :
    w*(0-a)-d*0 < 0 ∧ 0 < w*(a-0)-d*0 := by
  constructor <;> linarith [mul_pos hw ha]

theorem solution_dissipation (a b w d : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ d) :
    a*(w*(b-a)-d*a)+b*(w*(a-b)-d*b) ≤ 0 := by
  linarith [mul_nonneg hw (sq_nonneg (a-b)),mul_nonneg hd (sq_nonneg a),
    mul_nonneg hd (sq_nonneg b)]

end BioProblems.Proofs.SquamousExchange
