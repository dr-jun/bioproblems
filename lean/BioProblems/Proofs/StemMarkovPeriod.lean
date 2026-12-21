import BioProblems.Statements.StemMarkovPeriod
open BioProblems.Statements.StemMarkovPeriod

namespace BioProblems.Proofs.StemMarkovPeriod

/- PMC3599082, threshold ergodic set, Eqs. 3–7 and discussion of aperiodicity · https://doi.org/10.1186/1687-4153-2013-4 -/
theorem solution_unique (p q x : ℝ) (h : 0 < p+q) :
    step p q x = x ↔ x = q/(p+q) := by
  unfold step
  rw [eq_div_iff h.ne']
  constructor <;> intro h₁ <;> linarith

theorem solution_periodic (x : ℝ) :
    step 1 1 (step 1 1 x) = x ∧ (step 1 1 x = x ↔ x=1/2) ∧
    (x+step 1 1 x)/2 = 1/2 := by
  unfold step
  exact ⟨by ring, by constructor <;> intro h <;> linarith, by ring⟩

theorem solution_iterates (p q x a : ℝ) (h : step p q a = a) (n : ℕ) :
    (step p q)^[n] x - a = (1-p-q)^n*(x-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_right_comm,← ih]
    unfold step at *
    linarith

end BioProblems.Proofs.StemMarkovPeriod
