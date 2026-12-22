import BioProblems.Statements.AdaptiveHamiltonian
open BioProblems.Statements.AdaptiveHamiltonian

namespace BioProblems.Proofs.AdaptiveHamiltonian

/- arXiv:1812.01805 · Supplement, Bellman, HJB_TS and bang, recovery and failure boundaries · https://arxiv.org/src/1812.01805 -/
theorem solution_off (p P d b : ℝ) (hc : 0 < 1-P*p*(1-p)) (hd : 0 < d) :
    running p P 0 b < running p P d b := by
  simp [running, mul_pos hc hd]

theorem solution_full (p P d D b : ℝ) (hc : 1-P*p*(1-p) < 0) (hd : d < D) :
    running p P D b < running p P d b := by
  exact add_lt_add_right (mul_lt_mul_of_neg_left hd hc) b

theorem solution_tie (p P d b : ℝ) (hc : P*p*(1-p)=1) :
    running p P d b = running p P 0 b := by simp [running,hc]

theorem solution_no_singular (a c K J P Q : ℝ) (hac : a ≠ c) (hk : K ≠ 0)
    (hp : P=1) (hd : Q*K=0) (hq : P*(a-c)-Q*J=0) : False := by
  have h := (mul_eq_zero.mp hd).resolve_right hk
  rw [h,hp,zero_mul,sub_zero,one_mul] at hq
  exact hac (sub_eq_zero.mp hq)

theorem solution_boundary (p : ℝ) (h : p=0 ∨ p=1) (P d b : ℝ) :
    running p P d b = b+d := by rcases h with h|h <;> simp [running,h]

end BioProblems.Proofs.AdaptiveHamiltonian
