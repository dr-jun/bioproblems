import BioProblems.Statements.QuiescenceTransportDecay

open BioProblems.Statements.QuiescenceTransportDecay

/- (1.1)–(1.9), Theorem 1.1, (2.23), Lemmas 6.2–6.4 and §7
   https://arxiv.org/src/0712.2484 -/
namespace BioProblems.Proofs.QuiescenceTransportDecay
noncomputable section

theorem solution_diagonal (C : ℝ) : allowance C C < 1 := by
  have h' : C < Real.exp C := by linarith [Real.add_one_le_exp C]
  rw [allowance, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos C)).2 h'
theorem solution_shift (C a : ℝ) : allowance C (a-a) = C := by simp [allowance]
theorem solution_bound (u e L : ℝ) (hu : u ≤ L*e+u/4) (hp : 0 < L*e) :
    u < 2*L*e := by linarith
theorem solution_unique (d : ℝ) (hd : 0 ≤ d) (h : d ≤ d/2) : d = 0 := by linarith
theorem solution_quiescent (n p q r z : ℝ) (a : p+q=n) (b : r+z=n) :
    |q-z|=|p-r| := by rw [show q-z= -(p-r) by linarith, abs_neg]

end
end BioProblems.Proofs.QuiescenceTransportDecay
