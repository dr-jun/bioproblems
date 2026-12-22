import BioProblems.Statements.RegulativeFateSpectrum

noncomputable section
namespace BioProblems.Proofs.RegulativeFateSpectrum
open BioProblems.Statements.RegulativeFateSpectrum

theorem solution_factor (t a b r z : ℝ) :
    poly t a b r z = t*z^2 + (t*r-a)*z + b-a*r := by unfold poly; ring

theorem solution_transverse (t a b r z : ℝ) :
    (t*z-a)^2*(z+r)+b*(t*z-a) = (t*z-a)*poly t a b r z := by unfold poly; ring

theorem solution_outer_branch (t a b r d : ℝ) (ht : 0 < t) (ha : a < 0)
    (hb : 0 ≤ b) (hr : 0 < r) (hd : 0 ≤ d) :
    stable t a b (r+d) := by
  have h : 0 < r+d := by linarith
  exact ⟨sub_pos.mpr (ha.trans (mul_pos ht h)),
    sub_pos.mpr ((mul_neg_of_neg_of_pos ha h).trans_le hb)⟩

theorem solution_imaginary (t a b r w : ℝ) (hw : 0 < w) :
    ((t*r-a)*w = 0 ∧ b-a*r-t*w^2 = 0) ↔
      a=t*r ∧ b=t*(r^2+w^2) := by
  constructor
  · rintro ⟨h,k⟩
    have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw.ne')
    exact ⟨e.symm, by rw [← e] at k; linarith⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

theorem solution_diffusive_threshold (a b d r : ℝ) (ha : 0 < a) :
    b-a*(r+d) < 0 ↔ b/a-r < d := by
  rw [sub_lt_iff_lt_add,sub_lt_iff_lt_add,div_lt_iff₀ ha]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.RegulativeFateSpectrum
