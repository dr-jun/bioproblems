import BioProblems.Statements.NecrosisStrip
open BioProblems.Statements.NecrosisStrip

namespace BioProblems.Proofs.NecrosisStrip

/- stationary, condition1, condc, linstat, thm_main and Outlook · https://arxiv.org/abs/1104.2445 -/
theorem solution_singular (a b c d : ℝ) :
    (∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ mode a b c d u v) ↔ a*d-b*c=0 := by
  constructor
  · rintro ⟨u,v,hu|hv,h,k⟩
    · apply (mul_eq_zero.mp (show (a*d-b*c)*u=0 by linear_combination d*h-b*k)).resolve_right hu
    · apply (mul_eq_zero.mp (show (a*d-b*c)*v=0 by linear_combination a*k-c*h)).resolve_right hv
  · intro h
    by_cases h₁ : a=0 ∧ b=0
    · obtain ⟨rfl,rfl⟩ := h₁
      by_cases h₂ : c=0 ∧ d=0
      · obtain ⟨rfl,rfl⟩ := h₂
        exact ⟨1,0,by norm_num [mode]⟩
      · refine ⟨d,-c,?_,by unfold mode; constructor <;> ring⟩
        by_contra! hh
        exact h₂ ⟨neg_eq_zero.mp hh.2,hh.1⟩
    · refine ⟨b,-a,?_,?_,?_⟩
      · by_contra! hh
        exact h₁ ⟨neg_eq_zero.mp hh.2,hh.1⟩
      · ring
      · linarith

theorem solution_sine (a b c d : ℝ) (h : mode a b c d 0 1) : b=0 ∧ d=0 := by
  simpa [mode] using h

theorem solution_flux (k s c l h z : ℝ) (hk : 0<k) (_hs : 0<s)
    (hc : c^2-s^2=1) (hz : k*s*z=h-l*c) :
    k*s*(z*c+l*s/k) = h*c-l := by
  field_simp
  linear_combination c*hz-l*hc

end BioProblems.Proofs.NecrosisStrip
