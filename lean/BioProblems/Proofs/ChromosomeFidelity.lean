import BioProblems.Statements.ChromosomeFidelity

noncomputable section
namespace BioProblems.Proofs.ChromosomeFidelity
open BioProblems.Statements.ChromosomeFidelity

theorem solution_linear_not_sufficient :
    (1:ℝ)/2 ≤ Real.log 2 ∧ ¬ survives 2 (1-1/2) 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  · norm_num [survives]
theorem solution_sharp (s a : ℝ) (c : ℕ) (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) :
    survives s a c ↔ 1-a < 1-Real.exp (-Real.log s/c) := by
  have hp : 0 < s*a^c := by positivity
  have hr : 0 < (c:ℝ) := by exact_mod_cast hc
  unfold survives
  rw [sub_lt_sub_iff_left, ← Real.log_lt_log_iff (by norm_num : (0:ℝ)<1) hp,
    Real.log_one, Real.log_mul hs.ne' (by positivity), Real.log_pow,
    ← Real.lt_log_iff_exp_lt ha, div_lt_iff₀ hr]
  constructor <;> intro h <;> nlinarith
theorem solution_strict_gap (x : ℝ) (h : 0 < x) : 1-Real.exp (-x)<x := by
  have g := Real.add_one_lt_exp (by linarith : -x ≠ 0)
  linarith
theorem solution_heterogeneous (a b : ℝ) (h : a ≠ b) : a*b < ((a+b)/2)^2 := by
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

end BioProblems.Proofs.ChromosomeFidelity
