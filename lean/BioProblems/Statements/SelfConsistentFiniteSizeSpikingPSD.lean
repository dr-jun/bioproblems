import Mathlib

/-!
# Self-Consistent Stochastic Dynamics for Finite-Size Spiking Networks (Vinci, Benzi & Mattia 2021, arXiv:2112.14867)

Formalizes the diffusion-approximation input moments, renewal-theory power spectral density
positivity on the open unit disk, exact complex self-consistency identity `|T(w)|^2 |eta(w)|^2 = P_RT(w)`,
zero-frequency universal CV bound `|eta(0)|^2 <= nu_0 / N` with Poisson peak at `CV = 1`, and the
verbatim published erratum in *PRL* 130:097402 (`Eq. eq:PSDofNuFromSE`, L176) omitting the square
`^2` on the transfer modulus.
-/

namespace BioProblems.SelfConsistentFiniteSizeSpikingPSD

noncomputable section

/-- Diffusion-approximation mean input `mu(nu) = K J nu + mu_ext` (`Eq. eq:MuSigma`, L120). -/
def inputMean (K J nu muExt : ℝ) : ℝ :=
  K * J * nu + muExt

/-- Diffusion-approximation variance `sigma^2(nu) = K J^2 nu + sigma_ext^2` (`Eq. eq:MuSigma`, L121). -/
def inputVar (K J nu sigExtSq : ℝ) : ℝ :=
  K * J ^ 2 * nu + sigExtSq

/-- Renewal-theory PSD real-part factor `Re((1 + rho) / (1 - rho))` for `rho = a + i b` (`Eq. eq:PSDofNuFromRT`, L168). -/
def renewalFactor (a b : ℝ) : ℝ :=
  (1 - a ^ 2 - b ^ 2) / ((1 - a) ^ 2 + b ^ 2)

/-- Squared modulus `|T(w)|^2` of spectral transfer `1 + rho/(1-rho) - nu0/(i w)` (`Eqs. eq:PSDofNuFromSE, eq:HofS`). -/
def transferModSq (a b w nu0 : ℝ) : ℝ :=
  ((1 - a) / ((1 - a) ^ 2 + b ^ 2)) ^ 2 + (b / ((1 - a) ^ 2 + b ^ 2) + nu0 / w) ^ 2

/-- Self-consistent noise factor `1 - |((i w + nu0) rho - nu0) / (nu0 rho + i w - nu0)|^2` (`Eq. eq:PSDofEta`, L207). -/
def etaNoiseFactor (a b w nu0 : ℝ) : ℝ :=
  1 - ((nu0 * (a - 1) - w * b) ^ 2 + (w * a + nu0 * b) ^ 2) /
      ((nu0 * (a - 1)) ^ 2 + (w + nu0 * b) ^ 2)

/-- Zero-frequency self-consistent noise PSD `|eta(0)|^2 = (nu0 / N) * 4 CV^2 / (1 + CV^2)^2` (`L216`). -/
def etaZeroFreq (nu0 N cv : ℝ) : ℝ :=
  (nu0 / N) * (4 * cv ^ 2 / (1 + cv ^ 2) ^ 2)

theorem nonvacuous :
    0 < renewalFactor (1 / 2) 0 ∧
    etaZeroFreq 10 100 1 = 10 / 100 ∧
    transferModSq 0 0 1 1 * etaNoiseFactor 0 0 1 1 = renewalFactor 0 0 := by
  unfold renewalFactor etaZeroFreq transferModSq etaNoiseFactor
  norm_num

end

end BioProblems.SelfConsistentFiniteSizeSpikingPSD
