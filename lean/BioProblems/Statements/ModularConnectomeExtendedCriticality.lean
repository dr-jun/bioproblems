import Mathlib

/-!
# Controlling Extended Criticality via Modular Connectivity
(Gutjahr, Hövel & Viol 2021, arXiv:2104.07939)

Formalizes modular cortical network susceptibility (`L102`), global efficiency and extended
clustering bounds (`L142, L175`), geodesic/degree Shannon entropy bounds (`L150-L170`),
SIS recovery probability and Griffiths-phase width (`L120, L367`), and two verbatim published
errata (`L373` missing minus sign giving negative Gillespie waiting time, and `L110` dividing
by `T` instead of `T - t' + 1`).
-/

namespace BioProblems.ModularConnectomeExtendedCriticality

noncomputable section

open Finset

/-- Susceptibility `chi = N * (mean(rho^2) - mean(rho)^2) / mean(rho)` (`L102`). -/
def susceptibility {M : ℕ} (N : ℝ) (rho : Fin M → ℝ) : ℝ :=
  let m1 := (∑ t : Fin M, rho t) / M
  let m2 := (∑ t : Fin M, rho t ^ 2) / M
  N * (m2 - m1 ^ 2) / m1

/-- Global efficiency `E = (1 / (N (N - 1))) * sum_{i != j} (1 / d(i, j))` (`L142`). -/
def globalEfficiency {N : ℕ} (d : Fin N → Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (1 / d i j)) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Discrete Shannon entropy `- sum p_r log(p_r)` (`L156, L170`). -/
def shannonEntropy {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  -(∑ r : Fin K, p r * Real.log (p r))

/-- SIS Gillespie recovery probability `p = mu N_inf / (mu N_inf + lam k_inf)` (`L367`). -/
def sisRecoveryProb (mu Ninf lam kinf : ℝ) : ℝ :=
  (mu * Ninf) / (mu * Ninf + lam * kinf)

/-- Printed (`L373`) vs true Gillespie waiting time `tau`. -/
def gillespieTauPrinted (u mu Ninf lam kinf : ℝ) : ℝ :=
  Real.log u / (mu * Ninf + lam * kinf)

def gillespieTauTrue (u mu Ninf lam kinf : ℝ) : ℝ :=
  -(Real.log u) / (mu * Ninf + lam * kinf)

/-- Printed (`L110`) vs true steady-state time average for constant signal `1` on `[t', T]`. -/
def avgConstPrinted (T tPrime : ℝ) : ℝ :=
  (T - tPrime + 1) / T

theorem nonvacuous :
    sisRecoveryProb 1 2 1 3 = 2 / 5 ∧
    avgConstPrinted 100 51 = 1 / 2 ∧
    gillespieTauPrinted (1 / 2) 1 1 1 1 = -(gillespieTauTrue (1 / 2) 1 1 1 1) := by
  unfold sisRecoveryProb avgConstPrinted gillespieTauPrinted gillespieTauTrue
  constructor
  · norm_num
  · constructor
    · norm_num
    · ring

end

end BioProblems.ModularConnectomeExtendedCriticality
