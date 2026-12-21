import BioProblems.Statements.OvaryFeedback
open BioProblems.Statements.OvaryFeedback

namespace BioProblems.Proofs.OvaryFeedback

/- PMC4278842, Model equations 1–11 and Fig 3 · https://doi.org/10.1371/journal.pone.0116050 -/
theorem solution_suppression (v L B x y : ℝ) (hv : 0<v) (hl : 0<L)
    (hb : 0<B) (hx : 0≤x) (h : x<y) : response v L B y < response v L B x := by
  unfold response
  exact div_lt_div_of_pos_left hv (by positivity) (by gcongr)

theorem solution_binding (k off loss x y z : ℝ)
    (h : k*x*y=(off+loss)*z) : off*z-k*x*y = -loss*z := by linarith

theorem solution_order (f g : ℝ → ℝ) (x y z : ℝ)
    (hx : f x = 0) (hz : g z < 0) (h : f x < g x)
    (ht : x < z) (hc : ContinuousOn g (Set.Icc x z))
    (hy : ∀ u, u ∈ Set.Icc x z → g u = 0 → u ≤ y) : x < y := by
  obtain ⟨u,hu,gu⟩ := intermediate_value_Icc' ht.le hc
    (show (0:ℝ) ∈ Set.Icc (g z) (g x) from ⟨hz.le, by linarith⟩)
  have hux : x ≠ u := by
    intro he
    rw [← he] at gu
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_ne hu.1 hux) (hy u hu gu)

end BioProblems.Proofs.OvaryFeedback
