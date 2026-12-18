import BioProblems.Statements.ImmuneCubicCrossing

open BioProblems.Statements.ImmuneCubicCrossing

/- System (1), Eqs. (4)–(12), Theorems 6–7 and numerical simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11647952.1/PMC11647952.1.xml -/
namespace BioProblems.Proofs.ImmuneCubicCrossing
noncomputable section

theorem solution_real_roots (l : ℝ) : cubic l = (l+1)*(l^2-1/8) := by unfold cubic; ring
theorem solution_no_frequency (w : ℝ) : -(w^2)-1/8 < 0 := by nlinarith [sq_nonneg w]
theorem solution_spectral_repair (a b c w : ℝ) (hw : 0 < w) :
    (-a*w^2+c=0 ∧ -w^3+b*w=0) ↔ (c=a*b ∧ b=w^2) := by
  constructor
  · rintro ⟨h,k⟩
    have h1 : (b-w^2)*w=0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hw)
    have hb : b = w^2 := sub_eq_zero.mp h2
    rw [hb]
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring
theorem solution_motion (w v : ℝ) (hw : w^2=1/8) (h : (3*w^2+2*w-1/8)*v=w/8) :
    v ≠ 0 := by
  intro e
  rw [e,mul_zero] at h
  nlinarith

end
end BioProblems.Proofs.ImmuneCubicCrossing
