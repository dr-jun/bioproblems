import BioProblems.Statements.TumourFrontBarrier
open BioProblems.Statements.TumourFrontBarrier

namespace BioProblems.Proofs.TumourFrontBarrier

/- PMC12314015, Eqs. 1–10, travelling coordinate and auxiliary derivative · https://doi.org/10.1038/s41598-025-13088-y -/
theorem solution_wrong_fourth : (2:ℝ)^4*4 ≠ 2^2*4 := by norm_num

theorem solution_derivatives (D : ℕ → ℝ) (l : ℝ) (h : recursion D l) (n q : ℕ) :
    D (q+2*n) = (l^2)^n * D q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih, pow_succ]
    ring

theorem solution_wedge (Z k c u l : ℝ) (h : Z*l^2-c*l+k=0)
    (hk : 0 < k) (hu : 0 < u) :
    k*u*(1-u)-c*(l*u)+Z*l*(l*u) < 0 ∧
    c^2-4*Z*k = (c-2*Z*l)^2 := by
  constructor
  · nlinarith [congrArg (fun t => t*u) h, mul_pos hk (sq_pos_of_pos hu)]
  · linear_combination -4*Z*h

theorem solution_constant_family (b x N : ℝ) :
    -b+b*x^2+b*(1-x^2)+N=N := by ring

end BioProblems.Proofs.TumourFrontBarrier
