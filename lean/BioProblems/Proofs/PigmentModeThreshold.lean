import BioProblems.Statements.PigmentModeThreshold
open BioProblems.Statements.PigmentModeThreshold

namespace BioProblems.Proofs.PigmentModeThreshold

/- PMC4432648 · Eqs. (14)–(20), Analytical results, Fig. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4432648/ -/
theorem solution_vacancy (b L s x m : ℝ)
    (hx : b*(1-x-m)-s*x*m = 0) (hm : L*x*(1-x-m)-s*x*m = 0) :
    L*x=b ∨ 1-x-m=0 := by
  have hh : (L*x-b)*(1-x-m)=0 := by linear_combination hm-hx
  simpa [sub_eq_zero] using mul_eq_zero.mp hh

theorem solution_mixed_det (b L s H q : ℝ) (hb : 0 < b) (hs : 0 < s) (hl : b < L) :
    (-L*(s+b)/(L+s))*(-b*(L+s)/L) -
    (b*(-L+s*q-s)/L)*((-s*(L-b)*(H-1)*q-b*(L+s))/(L+s)) =
    s*b*(L-b)/L * modeDet (b/(L-b)) (s/(L+s)) (H-1) q := by
  have hL : 0 < L := by linarith
  have hd : 0 < L-b := by linarith
  unfold modeDet
  field_simp
  ring

theorem solution_critical (u c R Q q : ℝ)
    (a : c*R*Q^2=1) (b : (R-u)*Q=2) :
    Q^2*modeDet u c R q = (q-Q)^2 := by
  unfold modeDet
  linear_combination q^2*a - Q*q*b

theorem solution_only_mode (u c R Q q : ℝ) (hq : 0 < Q)
    (a : c*R*Q^2=1) (b : (R-u)*Q=2) :
    modeDet u c R q = 0 ↔ q=Q := by
  have hh := solution_critical u c R Q q a b
  constructor
  · intro h
    rw [h,mul_zero] at hh
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)
  · intro h
    subst q
    exact (mul_eq_zero.mp (by simpa using hh : Q^2*modeDet u c R Q = 0)).resolve_left
      (by positivity)

theorem solution_below (u c r R Q q : ℝ) (hu : 0 < u) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hlt : r < R) (hp : 0 < Q)
    (a : c*R*Q^2=1) (b : (R-u)*Q=2) :
    0 < modeDet u c r q := by
  have h1 : 0 ≤ modeDet u c R q := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < Q^2 by positivity)
    rw [solution_critical u c R Q q a b]
    exact sq_nonneg _
  have e : R*modeDet u c r q =
      (R-r)*(1+u*q)+r*modeDet u c R q := by unfold modeDet; ring
  have hR : 0 < R := by linarith
  have h2 : 0 < R-r := by linarith
  apply pos_of_mul_pos_right _ hR.le
  rw [e]
  positivity

theorem solution_above (u c r R Q : ℝ) (hu : 0 < u) (hp : 0 < Q)
    (hR : 0 < R) (hr : R < r) (a : c*R*Q^2=1) (b : (R-u)*Q=2) :
    modeDet u c r Q < 0 := by
  have hh := (solution_only_mode u c R Q Q hp a b).mpr rfl
  have e : R*modeDet u c r Q =
      (R-r)*(1+u*Q)+r*modeDet u c R Q := by unfold modeDet; ring
  rw [hh,mul_zero,add_zero] at e
  by_contra! h
  exact (mul_nonneg hR.le h).not_gt (e.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (by positivity)))

theorem solution_negative_eigenproduct (D t : ℝ) (hd : D < 0) :
    ∃ z : ℝ, 0 < z ∧ z^2-t*z+D=0 := by
  have hp : 0 < t^2-4*D := by nlinarith [sq_nonneg t]
  have he := Real.sq_sqrt hp.le
  refine ⟨(t+Real.sqrt (t^2-4*D))/2,?_,?_⟩
  · nlinarith [Real.sqrt_pos.mpr hp]
  · nlinarith

theorem solution_boundary (s b L q : ℝ) (hs : 0 < s) (hb : 0 < b)
    (hl : 0 < L) (hq : 0 ≤ q) :
    s*(b-L) ≤ s*(b-L+L*q) ∧ -s*b ≤ s*b*(q-1) := by
  constructor <;> nlinarith [mul_nonneg (mul_pos hs hl).le hq, mul_nonneg (mul_pos hs hb).le hq]

end BioProblems.Proofs.PigmentModeThreshold
