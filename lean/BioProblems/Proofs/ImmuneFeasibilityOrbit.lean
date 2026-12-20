import BioProblems.Statements.ImmuneFeasibilityOrbit
open BioProblems.Statements.ImmuneFeasibilityOrbit

/- Kuznetsov equations (1a)–(3b), practical identifiability (4), fitted quantities and prediction error.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9522842.1/PMC9522842.1.xml -/
namespace BioProblems.Proofs.ImmuneFeasibilityOrbit
noncomputable section

theorem solution_flat_trace (s d r m g x y t : ℝ) :
    Effector (s+t*x) (d+t) r m g x y = Effector s d r m g x y := by
  unfold Effector
  ring

theorem solution_repeated_size {s t p q x z : ℝ} (hx : x ≠ z)
    (h1 : s-p*x=t-q*x) (h2 : s-p*z=t-q*z) : s=t ∧ p=q := by
  have hp : p=q := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (p-q)*(x-z)=0 by linear_combination h2 - h1)).resolve_right
      (sub_ne_zero.mpr hx)
  rw [hp] at h1
  exact ⟨by linarith,hp⟩

theorem solution_pole {g k r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (h : r*g*(k-g)=0) : k=g :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos hr hg).ne')

theorem solution_output {a b c x y : ℝ} (hy : 0 < y)
    (h : (a-c*x)*y=(b-c*x)*y) : a=b := by
  have h1 := mul_right_cancel₀ hy.ne' h
  linarith

end
end BioProblems.Proofs.ImmuneFeasibilityOrbit
