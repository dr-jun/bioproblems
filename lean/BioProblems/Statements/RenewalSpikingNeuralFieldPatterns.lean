import Mathlib

/-!
# Pattern Formation in a Spiking Neural-Field of Renewal Neurons (Dumont & Tarniceriu 2024, arXiv:2406.01167)

Formalizes the asynchronous renewal steady state, exponential synaptic filter transfer function,
exact Poisson-limit Wilson-Cowan reduction of the true linearized characteristic equation,
and two verbatim errata in `Pattern_arxiv.tex` (`L629/L369` flipped sign on the double-integral
hazard perturbation term and `L1365` `f_1(A) = (2 pi A)^{-n}` power/label error).
-/

namespace BioProblems.RenewalSpikingNeuralFieldPatterns

noncomputable section

/-- Spatial domain volume `(2 pi)^n` on the `n`-torus `[-pi, pi]^n`. -/
def torusVol (piVal : ℝ) (n : ℕ) : ℝ :=
  (2 * piVal) ^ n

/-- Asynchronous steady-state firing rate for constant Poisson hazard `mu > 0` (`Eq. SFR`, L325). -/
def asyncPoissonRate (piVal : ℝ) (n : ℕ) (mu : ℝ) : ℝ :=
  mu / torusVol piVal n

/-- Exponential synaptic filter Laplace transform `kappa_lam = 1 / (1 + tau * lam)` (`L608, L633`). -/
def synFilter (tau lam : ℝ) : ℝ :=
  1 / (1 + tau * lam)

/-- True Poisson-limit characteristic function from `L600` (retaining minus sign in `q_1` ODE). -/
def charTruePoisson (S lam Jhat tau Sprime qTot : ℝ) : ℝ :=
  1 - Jhat * synFilter tau lam * Sprime * qTot - S / (S + lam) +
    Jhat * synFilter tau lam * Sprime * qTot * (S / (S + lam))

/-- Printed Poisson-limit characteristic function from `L368-L369, L655-L656` (flipped sign from `L629`). -/
def charPrintedPoisson (S lam Jhat tau Sprime qTot : ℝ) : ℝ :=
  1 - Jhat * synFilter tau lam * Sprime * qTot - S / (S + lam) -
    Jhat * synFilter tau lam * Sprime * qTot * (S / (S + lam))

/-- Correct `f_2(A) = (A (2 pi)^n)^{-1}` (`L549`) vs printed `L1365` `(2 pi A)^{-n}`. -/
def f2Correct (piVal A : ℝ) (n : ℕ) : ℝ :=
  (A * (2 * piVal) ^ n)⁻¹

def f2PrintedL1365 (piVal A : ℝ) (n : ℕ) : ℝ :=
  (2 * piVal * A)⁻¹ ^ n

theorem nonvacuous :
    charTruePoisson 1 0 2 1 1 1 = 0 ∧
    charPrintedPoisson 1 0 2 1 1 1 = -4 ∧
    f2Correct 1 2 2 = 1 / 8 ∧ f2PrintedL1365 1 2 2 = 1 / 16 := by
  unfold charTruePoisson charPrintedPoisson synFilter f2Correct f2PrintedL1365
  norm_num

end

end BioProblems.RenewalSpikingNeuralFieldPatterns
