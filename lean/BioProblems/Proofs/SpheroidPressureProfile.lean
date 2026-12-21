import BioProblems.Statements.SpheroidPressureProfile
open BioProblems.Statements.SpheroidPressureProfile

namespace BioProblems.Proofs.SpheroidPressureProfile

/- arXiv:1111.5814, growth and growth2, Figs Growth curves and Surface model · https://arxiv.org/abs/1111.5814 -/
theorem solution_flow (r k a t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (radius r k a) (k * radius r k a t/3 + a) t ∧ radius r k a 0 = r := by
  constructor
  · have h := (((((hasDerivAt_id' t).const_mul k).div_const 3).exp).const_mul
      (r+3*a/k)).sub_const (3*a/k)
    have e : k * radius r k a t/3 + a =
        (r+3*a/k)*(Real.exp (k*t/3)*(k*1/3)) := by
      unfold radius
      field_simp
      ring
    rw [e]
    exact h
  · simp [radius]

theorem solution_zero (r a t : ℝ) :
    HasDerivAt (fun x => r+a*x) a t := by
  simpa using ((hasDerivAt_id' t).const_mul a).const_add r

theorem solution_identification (k a l b x y : ℝ) (h : x ≠ y)
    (h₁ : k*x/3+a = l*x/3+b) (h₂ : k*y/3+a = l*y/3+b) :
    k=l ∧ a=b := by
  have e : (k-l)*(x-y)=0 := by linear_combination 3*h₁-3*h₂
  have g := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h))
  subst l
  exact ⟨rfl, by linarith⟩

theorem solution_shell (r s : ℝ) (hs : 0 < s) (hr : s < r) :
    3*r^2*s - (r^3-(r-s)^3) = s^2*(3*r-s) ∧
      r^3-(r-s)^3 < 3*r^2*s := by
  have e : 0 < 3*r-s := by linarith
  constructor
  · ring
  · nlinarith [mul_pos (sq_pos_of_pos hs) e]

end BioProblems.Proofs.SpheroidPressureProfile
