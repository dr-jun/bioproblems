import BioProblems.Statements.FingerViscosity

namespace BioProblems.Proofs.FingerViscosity
open BioProblems.Statements.FingerViscosity

open Real

theorem solution_recovery (b m t k e z A B C D : ℝ)
    (h : lengthGroups b m t k e z=(A,B,C,D)) :
    A-B-C+D=b*t/z ∧ B-D=k/z ∧ C-D=m*t/z ∧ D=e/z := by
  simp only [lengthGroups,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  refine ⟨?_,?_,?_,rfl⟩ <;> ring

theorem solution_invariance (b m t k e z a : ℝ) (ha : 0 < a) :
    lengthGroups (b*a) (m*a) (t/a) k e z=lengthGroups b m t k e z := by
  have h : (b*a+m*a)*(t/a)=(b+m)*t := by field_simp
  have h' : m*a*(t/a)=m*t := by field_simp
  simp only [lengthGroups,h,h']

theorem solution_log (p d x : ℝ) (hp : 0 < p) (hd : 0 < d) (hx : 0 < x) :
    -log (x/p)+log (x/d)=log (p/d) := by
  rw [Real.log_div hx.ne' hp.ne',Real.log_div hx.ne' hd.ne',Real.log_div hp.ne' hd.ne']
  ring

theorem solution_finite (p d : ℝ) (hd : 0 < d) (h : d < p) :
    0 < log (p/d)/(p^2-d^2) := by
  exact div_pos (Real.log_pos ((one_lt_div hd).mpr h)) (by nlinarith)

theorem solution_zero_mode (L d : ℝ) (hd : 0 < d) (h : L=1/(2*d^2)) :
    0 < L ∧ 2*d^2*L=1 := by
  rw [h]
  exact ⟨by positivity,by field_simp⟩

theorem solution_amplitude_bound (p d : ℝ) (hd : 0 < d) (h : d < p) :
    1/(2*p^2) ≤ Real.log (p/d)/(p^2-d^2) ∧ Real.log (p/d)/(p^2-d^2) ≤ 1/(2*d^2) := by
  have hp := hd.trans h
  have q : 0 < p^2-d^2 := by nlinarith
  have up := Real.log_le_sub_one_of_pos (show 0 < (p/d)^2 by positivity)
  have lo := Real.log_le_sub_one_of_pos (show 0 < (d/p)^2 by positivity)
  rw [Real.log_pow,Real.log_div hp.ne' hd.ne'] at up
  rw [Real.log_pow,Real.log_div hd.ne' hp.ne'] at lo
  rw [Real.log_div hp.ne' hd.ne']
  norm_num at up lo
  field_simp at up lo
  rw [div_le_div_iff₀ (by positivity) q,div_le_div_iff₀ q (by positivity)]
  constructor <;> linarith

end BioProblems.Proofs.FingerViscosity
