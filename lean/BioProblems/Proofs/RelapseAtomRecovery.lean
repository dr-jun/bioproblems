import BioProblems.Statements.RelapseAtomRecovery
open BioProblems.Statements.RelapseAtomRecovery

namespace BioProblems.Proofs.RelapseAtomRecovery

/- PMC9451098, Eqs. 1, 2 and 10, TTR definition and Fig. 2 · https://doi.org/10.1371/journal.pcbi.1010444 -/
theorem solution_zero_atom (v s d : ℝ) : delay v s d = 0 ↔ v+s ≤ d := by
  unfold delay
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem solution_diagnosis_cut : (0:ℝ) < 1/2 ∧ ¬ (1:ℝ) ≤ 1/2 := by norm_num

theorem solution_conditional (z p : ℝ) (hp : p < 1) :
    z/(1-p) = 1 ↔ z = 1-p := by
  rw [div_eq_iff (by linarith : 1-p ≠ 0), one_mul]

theorem solution_recovery (x y a b q r : ℝ) (h : x ≠ y)
    (e : -a+q*x= -b+r*x) (f : -a+q*y= -b+r*y) : q=r ∧ a=b := by
  have k : (q-r)*(x-y)=0 := by linarith
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr h))
  subst r
  exact ⟨rfl,by linarith⟩

end BioProblems.Proofs.RelapseAtomRecovery
