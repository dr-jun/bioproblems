import BioProblems.Statements.NecroticLimitMass

open BioProblems.Statements.NecroticLimitMass

/- Press, Eq2, (A1)–(A4), (H1)–(H7), Cond1–2, Theo-conv-rate, Conv-n and Conv-c
   https://arxiv.org/src/2210.07014 -/
namespace BioProblems.Proofs.NecroticLimitMass
noncomputable section

theorem solution_inconsistent (v a : ℝ) (ha : 0 < a) (hv : 0 < v) : ¬ v < -a := by
 linarith

theorem solution_lower_bound (c d m : ℝ) (hc : 9/10 ≤ c) (hd : d ≤ 1) (hm : 0 ≤ m) :
 2*m ≤ growth c d*m := by
 unfold growth
 exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem solution_capacity (m : ℝ) (h : (1:ℝ)/4*Real.exp 2 ≤ m) : 1 < m := by
 have h1 := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
 rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add] at h
 nlinarith [sq_nonneg (Real.exp 1 - 2)]

theorem solution_gradient (p k n : ℝ) (hk : k ≠ 0) (h : 1-n ≠ 0)
 (hp : p = k*n/(1-n)) : n*(k/(1-n)^2) = p*(p+k)/k := by
 rw [hp]
 field_simp
 ring

theorem solution_pressure_typo :
 (1:ℝ)/3*(1/(1-1/3)^2) ≠ (1/2)/1+1/2 := by norm_num

end
end BioProblems.Proofs.NecroticLimitMass
