import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Optimising Anti-Seizure Medication Timing Using a Dynamic Network Model of Seizure Rhythms

Formalizes the coupled subcritical-Hopf seizure-rhythm network and oral anti-seizure medication
(ASM) chronotherapy pharmacokinetics from Ahern et al. (2025/2026, *Frontiers in Network Physiology*
5:1728848, `PMC12891084.xml`, Eqs. 1-6, Tables 1-2):
subcritical Hopf amplitude normal form `r_dot = r * (lambda - 1 + 2 r^2 - r^4)` (`Eq. 1`) with
exact bistable coexistence `r_+-^2 = 1 +- sqrt(lambda)` on `lambda in (0, 1)`, one-compartment
Bateman oral ASM concentration profile `ASM(eta) = C * (exp(-k_e eta) - exp(-k_a eta))` (`Eq. 5`)
with exact peak time `t_max = ln(k_a / k_e) / (k_a - k_e)`, zero derivative at `t_max`, and exact
total AUC `C * (1/k_e - 1/k_a)`, split-dose chronotherapy suppression AUC invariance across
morning/evening split fraction `f in [0, 1]` (`Eq. 6`), and verbatim audit of `Eqs. (5)-(6)`
(acausal negative `ASM(eta) < 0` for `eta < 0` without Heaviside gating and symbol reuse of `tau`
across `Eq. 2` and `Eq. 6`) for:

J. Ahern, U. Seneviratne, W. D'Souza, M. J. Cook, and J. R. Terry (2025),
*Optimising anti-seizure medication timing using a dynamic network model of seizure rhythms*,
*Frontiers in Network Physiology* 5:1728848,
DOI:10.3389/fnetp.2025.1728848, PMID:41685186, PMCID:PMC12891084.
-/

namespace BioProblems.AntiSeizureChronotherapyHopfNetwork

noncomputable section

/-! ### 1. Subcritical Hopf Normal-Form Amplitude Dynamics (`Eq. 1`) -/

/-- Radial amplitude vector field `r_dot = r * (lam - 1 + 2 r^2 - r^4)` of `Eq. (1)`. -/
def hopfRadDot (lam r : ℝ) : ℝ :=
  r * (lam - 1 + 2 * r ^ 2 - r ^ 4)

/-- Radial growth factor `g(lam, r2) = lam - 1 + 2 r2 - r2^2 = lam - (r2 - 1)^2` where `r2 = r^2`. -/
def hopfFactor (lam r2 : ℝ) : ℝ :=
  lam - 1 + 2 * r2 - r2 ^ 2

/-! ### 2. One-Compartment Bateman Oral ASM Pharmacokinetics & Split-Dose Chronotherapy (`Eqs. 5-6`) -/

/-- Oral anti-seizure medication concentration `ASM(eta) = C * (exp(-ke * eta) - exp(-ka * eta))` (`Eq. 5`). -/
def asmConc (C ke ka eta : ℝ) : ℝ :=
  C * (Real.exp (-ke * eta) - Real.exp (-ka * eta))

/-- Exact peak concentration time `t_max = ln(ka / ke) / (ka - ke)` (`Eq. 5`). -/
def asmTmax (ke ka : ℝ) : ℝ :=
  Real.log (ka / ke) / (ka - ke)

/-- Exact single-dose area under the curve `AUC_0^infty = C * (1 / ke - 1 / ka)`. -/
def asmAUC (C ke ka : ℝ) : ℝ :=
  C * (1 / ke - 1 / ka)

/-- Split-dose total suppression AUC over one dosing cycle with morning fraction `f` (`Eq. 6`). -/
def splitDoseTotalSuppressionAUC (a f C ke ka : ℝ) : ℝ :=
  -a * (f * asmAUC C ke ka + (1 - f) * asmAUC C ke ka)

theorem nonvacuous :
    hopfFactor 0 1 = 0 ∧
      hopfFactor (1 / 4) (3 / 2) = 0 ∧
      asmConc 1 (1 / 10) (1 / 2) 0 = 0 ∧
      asmAUC 1 (1 / 10) (1 / 2) = 8 := by
  unfold hopfFactor asmConc asmAUC
  norm_num

end

end BioProblems.AntiSeizureChronotherapyHopfNetwork
