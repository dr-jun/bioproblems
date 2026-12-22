import BioProblems.Statements.TwoCompartmentClock
open BioProblems.Statements.TwoCompartmentClock

namespace BioProblems.Proofs.TwoCompartmentClock

/- PMC12794529 · Eqs. 1–4 and simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC12794529/ -/
theorem solution_balance (C Q V U x y : ℝ) :
    central C Q V U x y + peripheral Q V U x y = -(C*x/V) := by
  unfold central peripheral
  ring

theorem solution_clock (C Q V U x y w : ℝ) (hw : 0 < w) (hv : 0 < V) (hu : 0 < U) :
    central (C*w^3) (Q*w^3) (V*w^4) (U*w^4) x y = central C Q V U x y / w ∧
    peripheral (Q*w^3) (V*w^4) (U*w^4) x y = peripheral Q V U x y / w := by
  unfold central peripheral
  constructor
  · field_simp
  · field_simp

theorem solution_poles (C Q V U p w : ℝ) (hw : 0 < w) (hv : 0 < V) (hu : 0 < U) :
    denom (C*w^3) (Q*w^3) (V*w^4) (U*w^4) p =
      denom C Q V U (w*p) / w^2 := by
  unfold denom
  field_simp

theorem solution_separated (C Q V U : ℝ) (hq : 0 < Q) (hv : 0 < V) (hu : 0 < U) :
    0 < ((C+Q)/V+Q/U)^2 - 4*C*Q/(V*U) := by
  have h : ((C+Q)/V+Q/U)^2 - 4*C*Q/(V*U) =
      ((C+Q)/V-Q/U)^2 + 4*Q^2/(V*U) := by
    field_simp
    ring
  rw [h]
  positivity

theorem solution_stability (C Q V U p : ℝ) (hc : 0 < C) (hq : 0 < Q)
    (hv : 0 < V) (hu : 0 < U) (he : denom C Q V U p = 0) : p < 0 := by
  by_contra! hp
  unfold denom at he
  have : 0 < p^2+((C+Q)/V+Q/U)*p+C*Q/(V*U) := by positivity
  linarith

theorem solution_total (C w x : ℝ) (hw : 0 < w) (hc : 0 < C) :
    (x*w^4)/(C*w^3) = w*(x/C) := by field_simp

end BioProblems.Proofs.TwoCompartmentClock
