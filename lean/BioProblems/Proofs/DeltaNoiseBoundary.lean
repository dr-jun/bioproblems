import BioProblems.Statements.DeltaNoiseBoundary
open BioProblems.Statements.DeltaNoiseBoundary

namespace BioProblems.Proofs.DeltaNoiseBoundary

/- arXiv:1503.01915v1 · Reduced model nd5–nd7, Fig. 2, stochastic forcing · https://arxiv.org/abs/1503.01915v1 -/
theorem solution_break (x : ℝ) (hx : 0 ≤ x) :
    1 < 500*x^5/(1+100*x^5) ↔ 1 < 400*x^5 := by
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_asymmetric (t b x : ℝ) (ht : 1 < t) :
    t*x*(1+b*x^5)-x*(1+b*(t*x)^5) = x*(t-1)*(1-b*x^5*(loop t-1)) ∧
    5*t^2 < loop t := by
  unfold loop
  refine ⟨by ring, ?_⟩
  have := sub_pos.mpr ht
  have ht' : 0 < t := by linarith
  nlinarith [show 0 < (t-1)^2*(t^2+3*t+1) by positivity]

theorem solution_no_cone (z : ℝ) (hz : z < -1/10) : step 0 1 1 1 z < 0 := by
  unfold step
  linarith

theorem solution_projection (n d μ σ z : ℝ) :
    0 ≤ max 0 (step n d μ σ z) ∧ (0 ≤ step n d μ σ z → max 0 (step n d μ σ z) = step n d μ σ z) :=
  ⟨le_max_left _ _, max_eq_right⟩

theorem solution_box (s : ℝ) (hs : 0 < s) :
    (∃ z : ℝ, step 0 1 1 s z < 0) ∧
    ∀ y : ℝ, min 1 (max 0 y) ∈ Set.Icc (0 : ℝ) 1 ∧
      (y ∈ Set.Icc (0 : ℝ) 1 → min 1 (max 0 y) = y) := by
  constructor
  · refine ⟨-1/s, ?_⟩
    unfold step
    field_simp
    linarith
  · intro y
    exact ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
      fun h => by rw [max_eq_right h.1, min_eq_right h.2]⟩

end BioProblems.Proofs.DeltaNoiseBoundary
