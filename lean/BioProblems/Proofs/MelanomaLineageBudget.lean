import BioProblems.Statements.MelanomaLineageBudget
open BioProblems.Statements.MelanomaLineageBudget

namespace BioProblems.Proofs.MelanomaLineageBudget

/- arXiv:1806.06644, The model, Eq2–Eq6 and Fig 4 · https://arxiv.org/abs/1806.06644 -/
theorem solution_empty (r p : ℝ) (hr : 0 < r) (hp : p < 1) :
    0 < printed r p 0 0 ∧ source r p 0 0 = 0 := by
  simp only [printed, source, mul_zero, sub_zero, mul_one]
  exact ⟨mul_pos hr (by linarith), trivial⟩

theorem solution_five_generations (r p c t a b d e f u : ℝ) :
    let z := r*(1-t)
    z*p*c+(source r p c t-z*a)+(2*z*a-z*b)+(2*z*b-z*d)+
      (2*z*d-z*e)+(2*z*e-u*f) = z*(c+a+b+d+e)-u*f := by
  dsimp [source]
  ring

theorem solution_missing_flux (r p c t a b d e : ℝ) :
    r*(1-t)*(p*c+(1-p)) - r*(1-t)*(c+a+b+d+e) =
      r*(1-t)*((1-p)*(1-c)-(a+b+d+e)) := by ring

theorem solution_fraction (p c a z loss : ℝ) (hc : 0 < c) :
    0 < (z*p*c)*(c+a) - c*(z*(c+a)-loss) ↔ z*(1-p)*(c+a) < loss := by
  have e : (z*p*c)*(c+a)-c*(z*(c+a)-loss)=c*(loss-z*(1-p)*(c+a)) := by ring
  rw [e, mul_pos_iff_of_pos_left hc, sub_pos]

end BioProblems.Proofs.MelanomaLineageBudget
