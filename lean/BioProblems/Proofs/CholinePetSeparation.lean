import BioProblems.Statements.CholinePetSeparation

noncomputable section
namespace BioProblems.Proofs.CholinePetSeparation
open BioProblems.Statements.CholinePetSeparation

theorem solution_no_classifier (f : ℝ × ℝ → ℕ) :
    ¬ (f (0.14,0.12)=7 ∧ f (0.14,0.12)=8) := by omega
theorem solution_rounded (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < flux a b c ∧ flux a b c < a := by
  unfold flux
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
theorem solution_continuum {a c y : ℝ} (hc : 0<c) (hy : 0<y) (h : y<a) :
    0 < c*(a-y)/y ∧ flux a (c*(a-y)/y) c = y := by
  have hb : 0 < c*(a-y)/y := div_pos (mul_pos hc (sub_pos.mpr h)) hy
  refine ⟨hb,?_⟩
  rw [flux,div_eq_iff (by positivity)]
  field_simp
  ring
theorem solution_sign_flip : 2*(1/2:ℝ)^5>0.05 ∧ 2*(1/2:ℝ)^6<0.05 := by norm_num

end BioProblems.Proofs.CholinePetSeparation
