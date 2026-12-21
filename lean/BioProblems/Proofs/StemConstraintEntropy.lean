import BioProblems.Statements.StemConstraintEntropy
open BioProblems.Statements.StemConstraintEntropy

namespace BioProblems.Proofs.StemConstraintEntropy

/- Entropy Estimation, eq.entropy and both differentiation series · https://arxiv.org/abs/1712.07870 -/
theorem solution_nested : binH (1/4) < binH (1/2) := by
  have h : Real.log ((2:ℝ)^4) < Real.log ((3:ℝ)^3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  have hh : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  unfold binH
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num, show (1:ℝ)-1/2 = 1/2 by norm_num,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  norm_num at h
  linarith

end BioProblems.Proofs.StemConstraintEntropy
