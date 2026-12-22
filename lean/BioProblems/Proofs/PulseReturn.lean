import BioProblems.Statements.PulseReturn
open BioProblems.Statements.PulseReturn

namespace BioProblems.Proofs.PulseReturn

/- arXiv:2502.19878 · Eqs map, fp_alpha, jacobian, Schur and m-cycle · https://arxiv.org/src/2502.19878 -/
theorem solution_alternation (t : ℝ) :
    step (state t).1 (state t).2.1 (state t).2.2 (1-t) = state (-t) := by
  simp only [step,state,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem solution_least_period (t : ℝ) (ht : 0 < t) : state t ≠ state (-t) := by
  intro h
  have hh := congrArg Prod.fst h
  simp only [state] at hh
  linarith

theorem solution_flat (j d : ℝ) : j*0+d*0=0 := by ring

theorem solution_strict (j d a b : ℝ) (hj : 0 < j) (hd : d < 0)
    (ha : a ≤ 0) (hb : 0 ≤ b) : j*a+d*b < 0 ↔ a < 0 ∨ 0 < b := by
  constructor
  · intro h
    by_contra! k
    rw [le_antisymm ha k.1, le_antisymm k.2 hb] at h
    linarith
  · rintro (h|h)
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hj h) (mul_nonpos_of_nonpos_of_nonneg hd.le hb)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hj.le ha) (mul_neg_of_neg_of_pos hd h)

theorem solution_unit_root (z : ℝ) :
    z^3+31/16*z^2+59/64*z-1/64=(z+1)*(64*z^2+60*z-1)/64 := by ring

theorem solution_contraction (q c : ℝ) (hq : q ≠ 0) (hc : 0 < c) (hs : c*q^2 < 1) :
    (-q+c*q^3)^2 < q^2 := by
  have h : 0 < q^2 := sq_pos_of_ne_zero hq
  have ht : 0 < c*q^2 := mul_pos hc h
  have hh : 0 < q^2*(c*q^2)*(2-c*q^2) :=
    mul_pos (mul_pos h ht) (by linarith)
  linarith

end BioProblems.Proofs.PulseReturn
