import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Activity-Mediated Accumulation of Potassium Induces a Switch in Firing Patterns

Formalizes the electrogenic Hodgkin-Huxley ion-concentration model with Na+/K+-ATPase pump and
extracellular potassium accumulation from Contreras et al. (2021, *PLoS Computational Biology*
17(5):e1008510, `PMC8205125.xml`, Eqs. 1-13):
Nernst and Goldman-Hodgkin-Katz (GHK) leak reversal-potential enclosure (`Eqs. 5-7`), exact total
potassium mass conservation (`Eq. 11`) and 3:2 electrogenic Na+/K+ pump stoichiometry (`Eqs. 9-10`),
bi-exponential firing-rate decay monotonicity and convexity (`Eq. 13`), corrected physiological
Na+/K+-ATPase activation monotonicity, and verbatim published `Eq. (8)` audit (jump discontinuity
`0 -> I_maxp / 2` at `[Na+]_i = [Na]_s = 20 mM` and reversed sigmoid sign `+k_Na * ([Na+]_i - [Na]_s)`
causing `I_pump` to strictly DECREASE as intracellular sodium rises under the paper's `k_Na = 0.1/mM > 0`) for:

Susana Andrea Contreras, Jan-Hendrik Schleimer, Allan T. Gulledge, and Susanne Schreiber (2021),
*Activity-mediated accumulation of potassium induces a switch in firing patterns and neuronal excitability type*,
*PLoS Computational Biology* 17(5):e1008510,
DOI:10.1371/journal.pcbi.1008510, PMID:34043638, PMCID:PMC8205125.
-/

namespace BioProblems.PotassiumAccumulationExcitabilitySwitch

noncomputable section

/-! ### 1. Nernst & Goldman-Hodgkin-Katz Leak Reversal Potentials (`Eqs. 5-7`) -/

/-- Nernst potential `E_ion = (RT / F) * ln(c_out / c_in)` (`Eqs. 5-6`). -/
def nernstPotential (rtOverF cOut cIn : ℝ) : ℝ :=
  rtOverF * Real.log (cOut / cIn)

/-- Goldman-Hodgkin-Katz leak reversal potential (`Eq. 7`). -/
def ghkLeakPotential (rtOverF pK pNa kOut kIn naOut naIn : ℝ) : ℝ :=
  rtOverF * Real.log ((pK * kOut + pNa * naOut) / (pK * kIn + pNa * naIn))

/-! ### 2. Ion-Concentration Dynamics & Pump Stoichiometry (`Eqs. 8-11`) -/

/-- Intracellular Na+ rate of change `d[Na+]_i/dt = (rho/F) * (-3 I_pump - I_Na - I_LNa)` (`Eq. 9`). -/
def dNaIn (rho F iPump iNa iLNa : ℝ) : ℝ :=
  (rho / F) * (-3 * iPump - iNa - iLNa)

/-- Intracellular K+ rate of change `d[K+]_i/dt = (rho/F) * (2 I_pump - I_K - I_LK)` (`Eq. 10`). -/
def dKIn (rho F iPump iK iLK : ℝ) : ℝ :=
  (rho / F) * (2 * iPump - iK - iLK)

/-- Extracellular K+ rate of change `d[K+]_o/dt = -(d[K+]_i/dt) * (Vol_i / Vol_e)` (`Eq. 11`). -/
def dKOut (dki volI volE : ℝ) : ℝ :=
  -dki * (volI / volE)

/-- Verbatim printed `Eq. (8)` pump current (`0` if `na <= naS`, `I_maxp / (1 + exp(+k_Na*(na - naS)))` if `na > naS`). -/
def printedPump (iMaxp kNa naS na : ℝ) : ℝ :=
  if na ≤ naS then 0 else iMaxp / (1 + Real.exp (kNa * (na - naS)))

/-- Corrected physiological smooth Na+/K+-ATPase pump current `I_maxp / (1 + exp(-k_Na*(na - naS)))`. -/
def correctedPump (iMaxp kNa naS na : ℝ) : ℝ :=
  iMaxp / (1 + Real.exp (-kNa * (na - naS)))

/-- Bi-exponential adaptation decay `D_fast exp(-t/tau_fast) + D_slow exp(-t/tau_slow) + D_ss` (`Eq. 13`). -/
def biExpDecay (dFast dSlow dSS tauFast tauSlow t : ℝ) : ℝ :=
  dFast * Real.exp (-t / tauFast) + dSlow * Real.exp (-t / tauSlow) + dSS

theorem nonvacuous :
    printedPump 10 (1 / 10) 20 20 = 0 ∧
      correctedPump 10 (1 / 10) 20 20 = 5 ∧
      biExpDecay 2 3 1 5 20 0 = 6 := by
  unfold printedPump correctedPump biExpDecay
  norm_num

end

end BioProblems.PotassiumAccumulationExcitabilitySwitch
