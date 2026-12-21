import BioProblems.Statements.BreastStemPlateau
open BioProblems.Statements.BreastStemPlateau

namespace BioProblems.Proofs.BreastStemPlateau

/- PMC3747506, Eqs. 1–3, Fig. 1c, Results paragraph on the steady-state plateau · https://doi.org/10.1038/srep02473 -/
theorem solution_correct_plateau (g₀ g₁ b c d x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hd : 0 < d) :
    Plateau g₀ g₁ b c d x y z ↔ g₀=0 ∧ g₁<0 ∧ y=b*x/(-g₁) ∧ z=c*y/d := by
  constructor
  · rintro ⟨e,f,g⟩
    have hn : g₁ < 0 := by
      by_contra! h
      linarith [mul_pos hb hx, mul_nonneg h hy.le]
    exact ⟨(mul_eq_zero.mp e).resolve_right hx.ne', hn,
      (eq_div_iff (neg_ne_zero.mpr hn.ne)).mpr (by linarith),
      (eq_div_iff hd.ne').mpr (by linarith)⟩
  rintro ⟨rfl,h,k,l⟩
  rw [eq_div_iff (neg_ne_zero.mpr h.ne)] at k
  rw [eq_div_iff hd.ne'] at l
  exact ⟨by ring, by linarith, by linarith⟩

theorem solution_printed_counterexample :
    Plateau 0 (1/4-1/2) (3/4) (3/4) 1 4 12 9 ∧ ¬ ((1:ℝ)/2 < 1/4) ∧
    ∀ x y : ℝ, 0 < x → 0 ≤ y → 0 < 3/4*x + (1/4-1/8)*y := by
  refine ⟨by norm_num [Plateau], by norm_num, ?_⟩
  intro x y h k
  linarith

end BioProblems.Proofs.BreastStemPlateau
