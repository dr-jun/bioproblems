import Mathlib

namespace BioProblems.Statements.ResistanceFitBounds

noncomputable section

/-! Magi et al., PMC8445918, Mathematical simulation and Sensitivity analysis.
A deterministic calibration bound, with the exact 0.1 offset in the paper. -/
open Finset Real

def score {n : ℕ} (s e : Fin n → ℝ) :=
  ∑ i, ((s i - e i)/(e i + 1/10))^2

def TargetFit : Prop :=
  ∀ {n : ℕ} (s e w : Fin n → ℝ), (∀ i, 0 ≤ e i) →
    (score s e = 0 ↔ s = e) ∧
    (∑ i, w i * (s i - e i))^2 ≤ score s e * ∑ i, (w i*(e i + 1/10))^2 ∧
    (∀ c : ℝ, (∀ i, s i = e i + c*w i*(e i+1/10)^2) →
      (∑ i, w i * (s i-e i))^2 = score s e * ∑ i, (w i*(e i+1/10))^2)

def TargetElasticity : Prop :=
  ∀ (q : ℝ → ℝ) (v d : ℝ), 0 < v → 0 < q v → HasDerivAt q d v →
    HasDerivAt (fun z => log (q (exp z))) (d*v/q v) (log v)

theorem nonvacuous :
    score (fun _ : Fin 2 => 1/100) (fun _ => 0) = 1/50 ∧
    HasDerivAt (fun v : ℝ => v^2) 2 1 := by
  constructor
  · norm_num [score]
  · convert! (hasDerivAt_id' (1:ℝ)).pow 2 using 1; norm_num

end

end BioProblems.Statements.ResistanceFitBounds
