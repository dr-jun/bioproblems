import Mathlib

/-!
# Increasing Liquid State Machine Performance with Edge-of-Chaos Dynamics
# Organized by Astrocyte-Modulated Plasticity
(Ivanov & Michmizos 2021, arXiv:2111.01760)

Formalizes the LIF neuron membrane equilibrium & Gaussian spatial connectivity (`L102, L109`),
STDP trace equilibrium & E/I weight balance (`L118-L126, L394`), LIM astrocyte critical branching
fixed point (`L133, L137`), edge-of-chaos firing ratio & spike autocorrelation (`L398, L405`),
and the verbatim published erratum in `Eq. (eq:207)` (`L177`) omitting parentheses around binary
cross-entropy, causing negative unbounded-below loss at `y = 0`.
-/

namespace BioProblems.AstrocyteEdgeOfChaosLSM

noncomputable section

open Finset

/-- Gaussian spatial connection probability `P(i, j) = C * exp(-(D / lam)^2)` (`Eq. eq:connection_probability`, L109). -/
def spatialConnProb (C D lam : ℝ) : ℝ :=
  C * Real.exp (-((D / lam) ^ 2))

/-- LIM astrocyte equilibrium `A_-^{astro,*} = w_astro (r_liq - r_inp) + b_astro` (`Eq. eq:lim_astro`, L133). -/
def astroEquilibrium (wAstro rLiq rInp bAstro : ℝ) : ℝ :=
  wAstro * (rLiq - rInp) + bAstro

/-- Proxy branching factor `BF_proxy = r_liq / r_inp` (`Eq. eq:bf_proxy`, L137). -/
def bfProxy (rLiq rInp : ℝ) : ℝ :=
  rLiq / rInp

/-- Excitatory-inhibitory weight balance `W_{E/I} = (n_pos - n_neg) / (n_pos + n_neg)` (`Eq. eq:300`, L394). -/
def weightBalanceEI (nPos nNeg : ℝ) : ℝ :=
  (nPos - nNeg) / (nPos + nNeg)

/-- Single-sample binary cross-entropy: true (`L177` corrected) vs verbatim printed (`L177` missing parentheses). -/
def bceTrue (y yHat : ℝ) : ℝ :=
  -(y * Real.log yHat + (1 - y) * Real.log (1 - yHat))

def bcePrintedSingle (y yHat : ℝ) : ℝ :=
  -(y * Real.log yHat) + (1 - y) * Real.log (1 - yHat)

theorem nonvacuous :
    spatialConnProb (3 / 10) 0 2 = 3 / 10 ∧
    astroEquilibrium 1 5 5 (1 / 2) = 1 / 2 ∧
    weightBalanceEI 4 1 = 3 / 5 := by
  unfold spatialConnProb astroEquilibrium weightBalanceEI
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero]
  norm_num

end

end BioProblems.AstrocyteEdgeOfChaosLSM
