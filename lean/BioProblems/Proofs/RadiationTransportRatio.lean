import BioProblems.Statements.RadiationTransportRatio
open BioProblems.Statements.RadiationTransportRatio

namespace BioProblems.Proofs.RadiationTransportRatio

/- PMC10042520 · Mass transport model, Eqs. 1–2, Fig. 1E–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC10042520/ -/
theorem solution_printed (K J : ℝ → ℝ) (t s f : ℝ) (hs : 0 < s) :
    model K J t s f = f*base K J (t*s) s := by
  unfold model base
  rw [mul_div_cancel_right₀ t hs.ne']
  rw [show s^2-1 = -(1-s^2) by ring]
  rw [show s*(t*s)*K (t*s)*(1-s^2)=s^2*(t*K (t*s)*(1-s^2)) by ring]
  rw [show 2*s^2*(s*J (t*s)-J t) = s^2*(2*(s*J (t*s)-J t)) by ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]
  rw [mul_neg,neg_mul,div_neg]
  ring

theorem solution_repair (K J : ℝ → ℝ) (t s f : ℝ) (hs : 0 < s) :
    model K J (t/s) s f = f*base K J t s := by
  rw [solution_printed K J _ s f hs,div_mul_cancel₀ t hs.ne']

theorem solution_log_slope (t a b : ℝ) (ht : 0 < t) (ha : 0 < a) (h : a < b) :
    0 < t*((b/a)^2-1) := by
  have hi : 1 < b/a := (one_lt_div ha).mpr h
  exact mul_pos ht (by nlinarith)

theorem solution_average (R : ℝ → ℝ → ℝ) (t s : ℝ) (hs : 0 < s) (hu : s < 1)
    (h : ∀ u ∈ Set.Ioc (1:ℝ) (1/s), R t u < R (t*s) u)
    (hc : ∀ r, ContinuousOn (R r) (Set.Icc (1:ℝ) (1/s))) :
    avg R t s < avg R (t*s) s := by
  have a : 1 < 1/s := (one_lt_div hs).mpr hu
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt a
    (hc t) (hc (t*s)) (fun u h' => (h u h').le)
    ⟨1/s,⟨a.le,le_rfl⟩,h _ ⟨a,le_rfl⟩⟩

theorem solution_counter (K J : ℝ → ℝ) (t s f : ℝ) (hs : 0 < s) (hf : 0 < f)
    (h : base K J t s < base K J (t*s) s) :
    f*base K J t s < model K J t s f := by
  rw [solution_printed K J _ s f hs]
  exact mul_lt_mul_of_pos_left h hf

end BioProblems.Proofs.RadiationTransportRatio
