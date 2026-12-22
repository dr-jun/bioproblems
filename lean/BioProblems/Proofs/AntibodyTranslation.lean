import BioProblems.Statements.AntibodyTranslation

namespace BioProblems.Proofs.AntibodyTranslation
open BioProblems.Statements.AntibodyTranslation

theorem solution_finite_balance (M M₀ A₁ A₂ b k d u v I : ℝ) (hk : 0 < k)
    (hm : M-M₀ = -k*u) (h1 : A₁=b*u-d*I-v) (h2 : A₂=v) :
    d*I + A₁+A₂ + b*M/k = b*M₀/k := by
  field_simp
  linear_combination k*h1 + k*h2 + b*hm

theorem solution_full_exposure (M b k d I : ℝ) (hk : 0 < k) (hd : 0 < d)
    (h : d*I=b*M/k) : I=exposure M b k d := by
  unfold exposure
  field_simp at h ⊢
  linarith

theorem solution_target (b k d I M : ℝ) (hb : 0 < b) (hk : 0 < k) (hd : 0 < d) :
    I ≤ exposure M b k d ↔ I*k*d/b ≤ M := by
  unfold exposure
  rw [le_div_iff₀ (mul_pos hk hd), div_le_iff₀ hb]
  ring_nf

theorem solution_scaling (b M k d c : ℝ) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c) :
    exposure M (b*c) k (d*c) = exposure M b k d := by
  unfold exposure
  field_simp

theorem solution_power (A α : ℝ) : A*Real.rpow 1 α = A ∧ A+Real.rpow 1 α ≠ A := by
  simp

theorem solution_direction : (1.93 : ℝ) < 3.63 ∧ (3.63:ℝ)/1.93=363/193 ∧
    (0.42:ℝ)/0.28=3/2 ∧ (0.42:ℝ)/0.28 ≠ 1.35 := by norm_num

theorem solution_printed_index (A : ℝ) (ha : 0 < A) :
    ∀ x : ℝ, A*x + 1 = A ↔ x = (A-1)/A := by
  intro x
  rw [eq_div_iff ha.ne']
  constructor <;> intro h <;> linarith

theorem solution_correct_law (A α x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    A*(x*y)^α = A*x^α*y^α := by
  rw [Real.mul_rpow hx.le hy.le, mul_assoc]

end BioProblems.Proofs.AntibodyTranslation
