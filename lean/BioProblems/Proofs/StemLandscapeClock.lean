import BioProblems.Statements.StemLandscapeClock
open BioProblems.Statements.StemLandscapeClock

/- Methods, equations (1)–(5), figures 2 and 6, barrier and MFPT sections.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3731225.1/PMC3731225.1.xml -/
namespace BioProblems.Proofs.StemLandscapeClock
noncomputable section

theorem solution_clock (k x a b j v D c : ℝ) (hc : 0 < c) :
    (drift (c*k) x (c*a) (c*b) = 0 ↔ drift k x a b = 0) ∧
    (covariance (c*j) v (c*D) = 0 ↔ covariance j v D = 0) := by
  rw [show drift (c*k) x (c*a) (c*b) = c*drift k x a b by unfold drift; ring,
    show covariance (c*j) v (c*D) = c*covariance j v D by unfold covariance; ring]
  simp [hc.ne']

theorem solution_path {n : ℕ} (f : ℝ → Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (h : ∀ t, HasDerivAt f (F (f t)) t) (c t : ℝ) :
    HasDerivAt (fun t => f (c*t)) (c • F (f (c*t))) t := by
  simpa [Function.comp_def] using (h (c*t)).scomp t ((hasDerivAt_id' t).const_mul c)

theorem solution_time_change (t c : ℝ) (ht : 0 < t) (hc : 1 < c) : t/c < t :=
  (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

theorem solution_nonidentical (x y w : ℝ) (h : x ≠ y) (hw : 0 < w) (hu : w < 1) :
    (w*x^2+(1-w)*y^2) - (w*x+(1-w)*y)^2 > 0 := by
  rw [show (w*x^2+(1-w)*y^2) - (w*x+(1-w)*y)^2 = w*(1-w)*(x-y)^2 by ring]
  exact mul_pos (mul_pos hw (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem solution_half_not_inflection (h : ℝ) (hh : 0 < h) :
    h^4/(h^4+h^4) = 1/2 ∧ 3*h^4-5*h^4 ≠ 0 ∧
    ∀ x : ℝ, 3*h^4-5*x^4 = 0 ↔ x^4 = 3*h^4/5 := by
  have hp : 0 < h^4 := by positivity
  refine ⟨?_,by linarith,?_⟩
  · rw [div_eq_iff (by positivity)]
    ring
  · intro x
    constructor <;> intro e <;> linarith

end
end BioProblems.Proofs.StemLandscapeClock
