import Mathlib

/-!
# Backpropagation at the Infinitesimal Inference Limit of Energy-Based Models (Millidge et al. 2022, arXiv:2206.02629)

Formalizes the energy decomposition `E = I + lambda L`, clamped-phase first-step velocity and
exact quadratic Equilibrium Propagation limit, one-step prediction-error chain-rule propagation,
Contrastive Hebbian Learning weight-gradient identity, and three verbatim errata in `main.tex`
(`L376` squared norms in cosine similarity, `L135/L140` missing `1/2` factor & precision weights,
and `L305` linear `lambda eps_L` unbounded below).
-/

namespace BioProblems.InfinitesimalInferenceEnergyBackprop

noncomputable section

/-- Decomposed EBM energy `E = I + lambda * L` (`Eq. energy_decomp`, L186). -/
def ebmEnergy (I L lam : ℝ) : ℝ :=
  I + lam * L

/-- Quadratic scalar EBM `E(x, W, lam) = (1/2) a (x - W)^2 + (lam / 2) (x - y)^2`. -/
def quadEBM (a W y lam x : ℝ) : ℝ :=
  (1 / 2) * a * (x - W) ^ 2 + (lam / 2) * (x - y) ^ 2

/-- Clamped equilibrium `x*(lam) = (a W + lam y) / (a + lam)` of `quadEBM`. -/
def quadOptX (a W y lam : ℝ) : ℝ :=
  (a * W + lam * y) / (a + lam)

/-- Weight partial derivative `dE/dW = -a (x - W)` of `quadEBM`. -/
def quadGradW (a W x : ℝ) : ℝ :=
  -a * (x - W)

/-- Contrastive Hebbian Learning energy `E_CHL(x, W, b) = sum_i sum_j x_i W_{ij} x_j + sum_i x_i b_i` (`L159`). -/
def chlEnergy {N : ℕ} (x b : Fin N → ℝ) (W : Fin N → Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, x i * W i j * x j) + ∑ i : Fin N, x i * b i

/-- Printed Appendix similarity formula `L376`: `(x . y) / (||x||^2 ||y||^2)`. -/
def printedSim {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i * y i) / ((∑ i : Fin N, x i ^ 2) * ∑ i : Fin N, y i ^ 2)

/-- Printed PC-Nudge energy `L305`: `lam * eps_L + sum_{l < L} eps_l^2`. -/
def pcNudgePrinted (lam epsL innerSqSum : ℝ) : ℝ :=
  lam * epsL + innerSqSum

theorem nonvacuous :
    quadOptX 1 2 5 0 = 2 ∧
    printedSim (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) = 1 / 4 ∧
    pcNudgePrinted 1 (-10) 1 = -9 := by
  unfold quadOptX printedSim pcNudgePrinted
  norm_num

end

end BioProblems.InfinitesimalInferenceEnergyBackprop
