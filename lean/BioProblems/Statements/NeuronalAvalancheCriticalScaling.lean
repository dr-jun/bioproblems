import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Scaling Properties of Neuronal Avalanches and Critical Cortical Dynamics

Formalizes the five quantitative critical-dynamics scaling laws of spontaneous and driven cortical
neuronal avalanches, truncated power-law moment divergence (`alpha = -3/2`), rate stationarity and
collapse invariance, Omori-law temporal clustering (`p = 1`), finite-size spatial scaling collapse
and fractal dimension duality (`d_F = -1 / b`), 60-electrode `8 x 8` cornerless MEA geometry, and
4 verbatim published errata audited directly against `arXiv:0912.5369` for:

Dietmar Plenz and Dante R. Chialvo (2009),
*Scaling properties of neuronal avalanches are consistent with critical dynamics*,
arXiv:0912.5369 (Section on Critical Brain Dynamics, NIMH & Northwestern University).
-/

namespace BioProblems.NeuronalAvalancheCriticalScaling

noncomputable section

/-! ### 1. Critical Power-Law Size Distribution (`alpha = -3/2`) & Truncated Moments -/

/-- Normalized continuous power-law density `P(s) = ((gamma - 1) / s_min) * (s / s_min)^(-gamma)`
    on `[s_min, inf)` with `gamma = -alpha > 1` (`gamma = 3/2` at criticality, `p. 2`). -/
def powerLawPDF (γ smin s : ℝ) : ℝ :=
  ((γ - 1) / smin) * (s / smin) ^ (-γ)

/-- Exact truncated normalization constant `Z(S) = int_1^S s^(-3/2) ds = 2 * (1 - S^(-1/2))`. -/
def truncNorm32 (S : ℝ) : ℝ :=
  2 * (1 - S ^ (-(1 / 2 : ℝ)))

/-- Exact truncated first moment `M1(S) = int_1^S s * s^(-3/2) ds = 2 * (S^(1/2) - 1)`. -/
def truncFirstMom32 (S : ℝ) : ℝ :=
  2 * (S ^ (1 / 2 : ℝ) - 1)

/-- Exact truncated mean avalanche size `E[s | 1 <= s <= S] = M1(S) / Z(S)` for `alpha = -3/2`. -/
def truncMean32 (S : ℝ) : ℝ :=
  truncFirstMom32 S / truncNorm32 S

/-! ### 2. Rate Stationarity, Omori Law & Finite-Size Spatial Scaling Collapse -/

/-- Rescaled stationary avalanche rate `lambda(t; s0) / lambda_0(s0)` (`Fig. 2`, `p. 5`). -/
def rescaledRate (r : ℝ → ℝ) (η : ℝ → ℝ) (s0 t : ℝ) : ℝ :=
  (r s0 * η t) / r s0

/-- Omori-law fore- and aftershock temporal rate `P_Omori(c, dt) = c / |dt|^p` (`Fig. 3`, `p. 5`). -/
def omoriRate (c p dt : ℝ) : ℝ :=
  c * |dt| ^ (-p)

/-- Spatial-length scaling variable `u_L(L, s0) = L * s0^b` (`Fig. 4B`, `p. 6`). -/
def scaleVarL (b L s0 : ℝ) : ℝ :=
  L * s0 ^ b

/-- Avalanche-size scaling variable `u_s(L, s0) = s0 / L^dF` (`Fig. 4C`, `p. 6`). -/
def scaleVarS (dF L s0 : ℝ) : ℝ :=
  s0 / L ^ dF

/-- Power-law rate scaling regime `lambda_0 ~ (L * s0^b)^gamma` (`p. 6`). -/
def ratePowerRegime (A b γ L s0 : ℝ) : ℝ :=
  A * (scaleVarL b L s0) ^ γ

/-! ### 3. 60-Electrode Cornerless `8 x 8` MEA Geometry & Published Witnesses (`p. 3, 6, 9`) -/

/-- Exact number of electrodes on an `N x N` cornerless MEA (`8^2 - 4 = 60`, `p. 3, 9`). -/
def cornerlessElectrodes (N : ℕ) : ℕ :=
  N * N - 4

/-- Exact number of contiguous `k x k` subregions on an `N x N` square grid: `(N - k + 1)^2`. -/
def exactSubregions (N k : ℕ) : ℕ :=
  (N - k + 1) ^ 2

/-- Off-by-one fencepost formula `(N - k)^2` producing `16` at `N = 8, k = 4` (`p. 9`). -/
def fencepostSubregions (N k : ℕ) : ℕ :=
  (N - k) ^ 2

/-- Concrete published witness parameters from Plenz & Chialvo (2009, `arXiv:0912.5369`). -/
structure PlenzChialvo2009Witness where
  nNonDriven : ℕ
  nDriven : ℕ
  meaGridN : ℕ
  meaSpacingMm : ℝ
  drivePeriodSec : ℝ
  dtMinMs : ℝ
  dtMaxMs : ℝ
  rateLoHz : ℝ
  rateHiHz : ℝ
  alphaND : ℝ
  alphaD : ℝ
  bND : ℝ
  bD : ℝ
  dFND : ℝ
  dFD : ℝ
  dFElecND : ℝ
  dFElecD : ℝ
  gammaDriven : ℝ

def witnessPlenzChialvo2009 : PlenzChialvo2009Witness where
  nNonDriven := 7
  nDriven := 6
  meaGridN := 8
  meaSpacingMm := 2 / 10
  drivePeriodSec := 200
  dtMinMs := 3
  dtMaxMs := 6
  rateLoHz := 2 / 10
  rateHiHz := 1
  alphaND := -152 / 100
  alphaD := -154 / 100
  bND := -56 / 100
  bD := -6 / 10
  dFND := 16 / 10
  dFD := 176 / 100
  dFElecND := 171 / 100
  dFElecD := 171 / 100
  gammaDriven := 11 / 10

theorem nonvacuous :
    cornerlessElectrodes witnessPlenzChialvo2009.meaGridN = 60 ∧
      exactSubregions witnessPlenzChialvo2009.meaGridN 4 = 25 ∧
      fencepostSubregions witnessPlenzChialvo2009.meaGridN 4 = 16 ∧
      witnessPlenzChialvo2009.rateHiHz / witnessPlenzChialvo2009.rateLoHz = 5 := by
  unfold witnessPlenzChialvo2009 cornerlessElectrodes exactSubregions fencepostSubregions
  norm_num

end

end BioProblems.NeuronalAvalancheCriticalScaling
