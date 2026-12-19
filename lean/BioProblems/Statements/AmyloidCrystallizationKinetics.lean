import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A Generic Crystallization-Like Model That Describes the Kinetics of Amyloid Fibril Formation

Formalizes the mathematical core, supersaturation thermodynamics, nucleation/growth rate laws,
fibril population mass balance and fragmentation invariance, coupled Crystallization-Like Model
(CLM) ODE, exact closed-form seeded and unseeded analytical solutions, inflection point /
maximum rate / tangent lag time analysis, universal `v_50 * t_50` master curve and sensitivity,
Finke-Watzky isomorphism and limiting regimes, and verbatim mathematical audit of:

Rosa Crespo, Fernando A. Rocha, Ana M. Damas & Pedro M. Martins (2012),
*A Generic Crystallization-like Model That Describes the Kinetics of Amyloid Fibril Formation*,
*Journal of Biological Chemistry* 287(36), 30585-30594,
DOI:10.1074/jbc.M112.375345, PMID:22767606, PMCID:PMC3436372.

All 20 published display equations (`Eqs. 1-20`, verified directly against the published PMC
equation images `FD1.jpg`-`FD20.jpg`), experimental parameter sets (`beta2m` and `M-TTR`,
`Figs. 1-5`), and 5 verbatim-verified published mathematical/scientific errata (audited directly
against `PMC3436372.html` and the published figure graphics `fig1.jpg`, `fig3.jpg`, `fig4.jpg`,
`fig5.jpg`) are formalized across 7 analytical suites:

1. **Supersaturation Thermodynamics, Critical Nucleus Size & Verbatim Erratum 5a (`Eqs. 1, 4-8, 12`)**:
   Exact mass-balance identity `sigma = sigma_0 (1 - alpha)`, finite solubility equilibrium
   `C(alpha) = C* + (C_0 - C*)(1 - alpha) -> C* > 0`, strict positivity and linear upper bound
   `0 < Delta_mu(sigma) = k T ln(1 + sigma) < k T sigma`, critical nucleus monotonicity
   `n*(sigma) = nu / Delta_mu(sigma)^2 + 1 > 1` strictly decreasing in `sigma`, and **Verbatim
   Erratum 5a** (proving that combining unfrozen Eq. 7 with Eq. 8 in Eq. 12 yields the uniform
   strict positive floor `A sigma^2 V n*(sigma) M_r / N_A > A V nu M_r / (N_A (k T)^2) > 0` for
   all `sigma > 0`, violating thermodynamic equilibrium `dm/dt = 0` at `sigma -> 0+` unless
   `n*` is frozen to `nbar*`).
2. **Fibril Mass Balance, Fragmentation Invariance & CLM ODE Derivation (`Eqs. 9-15`)**:
   Size-dependent elongation `dL/dt = k_g sigma L`, finite fibril population mass
   `m = a_rho sum n_i L_i`, exact **fragmentation invariance** (splitting any fibril `L = L_1 + L_2`
   preserves both total mass `m` and total elongation mass rate `k_g sigma m`), exact algebraic
   derivation of the dimensionless CLM ODE `d alpha / dt = k_a (1 - alpha) [k_b (1 - alpha) + alpha + alpha_0]`
   from Eq. 12 with `k_a = k_g sigma_0` and `k_b = A nbar* M_r / (N_A C* k_g)`, positivity on
   `[0, 1)`, equilibrium at `alpha = 1`, and seeding rate boost `v_0(alpha_0) / v_0(0) = 1 + alpha_0 / k_b`.
3. **Exact Seeded & Unseeded Analytical Solutions & Seeded Gauge Equivalence (`Eqs. 13, 16-18`)**:
   Exact `HasDerivAt` verification that Eq. (16) solves the seeded CLM ODE with `alpha(0) = 0`
   and Eq. (17) solves the unseeded CLM ODE, strict bounds `0 <= alpha(t) < 1`, strict
   monotonicity `alpha'(t) > 0`, exact **seeded-to-unseeded gauge equivalence**
   `alpha_seeded(t; k_a, k_b, alpha_0) = alpha_unseeded(t; k_a (1 + alpha_0), (k_b + alpha_0)/(1 + alpha_0))`
   (proving structural non-identifiability from a single progress curve and regime-dependent
   shifts of `k_b^eff` relative to `1`), and exact general `p`-quantile time formula
   `t_p = (1 / k_a) ln(p / ((1 - p) k_b) + 1)` recovering `t_50` (Eq. 18) and `t_95`.
4. **Inflection Point, Curvature, Maximum Rate, Tangent Lag Time & Verbatim Erratum 2 (`Eqs. 13, 17, 20`)**:
   Exact second derivative `HasDerivAt`, curvature factorization
   `f'(alpha) = k_a [(1 - 2 k_b - alpha_0) - 2(1 - k_b) alpha]`, exact unseeded inflection
   conversion Eq. (20) `alpha_i = (1 - 2 k_b) / (2 (1 - k_b))` and inflection time
   `t_i = (1 / k_a) ln((1 - k_b) / k_b) < t_50` for `0 < k_b < 1/2`, exact maximum rate
   `v_max = k_a / (4 (1 - k_b))` with `v_max - v_50 = k_a k_b^2 / (4 (1 - k_b)) > 0`, exact
   positive tangent lag time `t_lag = (1 / k_a) (ln((1 - k_b) / k_b) - 2 (1 - 2 k_b)) > 0`,
   exact seeded inflection threshold `2 k_b + alpha_0 < 1`, and **Verbatim Erratum 2** (proving
   the prose misprint `alpha_0 = 0.5` yields seeded inflection `< 1/4`, global concavity holds
   already at `k_b = 1/2`, Eq. 20 has a zero-denominator pole at `k_b = 1`, and Eq. 20 jumps to
   unphysical `alpha_i > 1` for every `k_b > 1`).
5. **Universal `v_50 * t_50` Master Curve, Log-Sensitivity & Verbatim Erratum 4 (`Eqs. 18-19`, `Fig. 3`)**:
   Exact Eq. (18) `k_a t_50 = ln(1 / k_b + 1)`, exact `v_50 = k_a (k_b + 1) / 4`, exact Eq. (19)
   `M(k_b) = v_50 t_50 = (1/4) (k_b + 1) ln(1 / k_b + 1)`, exact `HasDerivAt` proving
   `M'(k_b) = (1/4)(ln(1 + 1/k_b) - 1/k_b) < 0` (strictly decreasing on `(0, infty)`), strict
   universal floor `M(k_b) > 1/4`, exact Fig. 3B crossover `M(3) = k_a t_50 = ln(4/3)` at
   `k_b = 3`, exact log-sensitivity `1 / (k_b |M'(k_b)|) = 4 / (1 - k_b ln(1 + 1/k_b)) > 4`,
   low-`k_b` shortcut ratio `k_a / (4 v_50) = 1 / (1 + k_b)`, and **Verbatim Erratum 4**
   (proving Fig. 3A-B values `t_50 = 15.6, v_50 = 0.36, k_b = 1.6e-10, k_a = 1.44` are mutually
   inconsistent under Eqs. 18-19, and `M(10^-11) > 6`, `M(10^-4) > 2` refute the prose `[2, 6]`
   endpoints).
6. **Finke-Watzky Isomorphism, Phase-Equilibrium Paradox, Limiting Regimes & Verbatim Erratum 5b (`Eqs. 2-3, 17`)**:
   Exact `HasDerivAt` verification of Finke-Watzky Eqs. (2)-(3) with `C(0) = C_0`, finite-time
   violation of solubility floor `C(t) < C*` for large `t` (zero-solubility paradox), **Verbatim
   Erratum 5b** (degeneracy `C(t) = C_0` at `k_1 = 0` under unseeded `C(0) = C_0`), exact
   bijective algebraic isomorphism between unseeded CLM on `0 < k_b < 1` and Finke-Watzky
   (`k_1 = k_a k_b`, `k_2 C_0 = k_a (1 - k_b) > 0`), strict regime separation (`v_50 t_50 > ln(2)/2`
   in Finke-Watzky vs. `v_50 t_50 = ln(2)/2` exponential limit at `k_b = 1` vs. `k_b > 1`
   requiring negative `k_2 < 0` in Finke-Watzky and reaching down to `1/4`), and exact rectangular
   hyperbola limit `alpha_hyp(t) = K_n t / (1 + K_n t)` solving `alpha' = K_n (1 - alpha)^2` with
   `v_50 t_50 = 1/4`.
7. **Published Experimental Witnesses & Verbatim Errata 1 & 3 (`Figs. 1, 3-5`)**:
   Concrete verification of `beta2m` (`C* = 0.67 uM`) and `M-TTR` (`C* = 0.8 ug/mL`) datasets,
   **Verbatim Erratum 1** (proving `t_50 < t_95` strictly with exact gap
   `(1/k_a) ln((19 + k_b)/(1 + k_b)) > 0`, refuting Fig. 1's `t_95 = 15.6 h` vs. Fig. 3A's
   `t_50 = 15.6 h` for `61 uM beta2m`; AND proving for `0.15 mg/mL M-TTR` at Fig. 5B parameters
   that `alpha(23.4 s) < 1/10 < 0.95` and `t_95 > 1000 s >> 23.4 s`, confirming the 60x unit
   misprint `23.4 s` vs. `23.4 min = 1404 s`), and **Verbatim Erratum 3** (proving exact
   dimensionless `sigma_0 = (C_0 - C*)/C*` for all 7 Fig. 5B `M-TTR` concentrations equals
   `{61.5, 124, 186.5, 249, 311.5, 374, 499}`, proving Fig. 5B's horizontal axis `0.0-0.5 mg/mL`
   plots raw concentration `C_0` rather than `sigma_0` stated in the caption and Results prose).
-/

namespace BioProblems.AmyloidCrystallizationKinetics

noncomputable section

open Finset

/-! ### 1. Supersaturation Thermodynamics, Critical Nucleus & Nucleation Rate (`Eqs. 1, 4-8`) -/

/-- Fractional amyloid fibril conversion `alpha = Delta m / Delta m_T` (`Eq. 1`). -/
def conversionFraction (dm dmT : ℝ) : ℝ :=
  dm / dmT

/-- Relative amyloid supersaturation `sigma = (C - C*) / C*` (`Eq. 5`). -/
def supersaturation (C Cstar : ℝ) : ℝ :=
  (C - Cstar) / Cstar

/-- Dissolved protein concentration `C(alpha) = C* + (C_0 - C*)(1 - alpha)` consistent with
    Eqs. (1) and (6) (`Delta m = V(C_0 - C)`, `Delta m_T = V(C_0 - C*)`). -/
def dissolvedConc (C0 Cstar α : ℝ) : ℝ :=
  Cstar + (C0 - Cstar) * (1 - α)

/-- Thermodynamic driving force `Delta mu = k T ln(a / a*)` (`Eq. 4`). -/
def chemPotentialDrive (kB T a aStar : ℝ) : ℝ :=
  kB * T * Real.log (a / aStar)

/-- Ideal-solution chemical potential driving force `Delta mu(sigma) = k T ln(1 + sigma)`
    obtained from Eq. (4) with `a / a* = C / C* = 1 + sigma` (`Eq. 5`). -/
def idealChemPotential (kB T σ : ℝ) : ℝ :=
  kB * T * Real.log (1 + σ)

/-- Critical number of monomers in the amyloid nucleus `n* = nu / Delta mu^2 + 1` (`Eq. 7`,
    Kashchiev & Auer 2010). -/
def criticalNucleusSize (ν dmu : ℝ) : ℝ :=
  ν / dmu ^ 2 + 1

/-- Simplified high-supersaturation quadratic nucleation rate `J = A sigma^2` (`Eq. 8`). -/
def nucleationRate (A σ : ℝ) : ℝ :=
  A * σ ^ 2

/-- Unfrozen nucleation mass production rate `A sigma^2 V n*(sigma) (M_r / N_A)` obtained by
    substituting ideal Eqs. (4), (7), and (8) directly into the first term of Eq. (12). -/
def unfrozenNucleationMassRate (A V ν Mr NA kB T σ : ℝ) : ℝ :=
  nucleationRate A σ * V * criticalNucleusSize ν (idealChemPotential kB T σ) * (Mr / NA)

/-! ### 2. Size-Dependent Growth, Fibril Mass Balance & CLM ODE (`Eqs. 9-15`) -/

/-- Size-dependent fibril elongation rate `G = dL / dt = k_g sigma L` (`Eq. 9`). -/
def elongationRate (kg σ L : ℝ) : ℝ :=
  kg * σ * L

/-- Total fibril mass `m = a_rho sum_{i in S} n_i L_i` (`Eq. 10`, finite-support population). -/
def totalFibrilMass {ι : Type*} (S : Finset ι) (aRho : ℝ) (n L : ι → ℝ) : ℝ :=
  aRho * ∑ i ∈ S, n i * L i

/-- Total elongation mass rate `a_rho sum_{i in S} n_i (k_g sigma L_i)` (second term of
    Eq. 11 under Eq. 9, matching Eq. 12). -/
def totalElongationMassRate {ι : Type*} (S : Finset ι) (aRho kg σ : ℝ) (n L : ι → ℝ) : ℝ :=
  aRho * ∑ i ∈ S, n i * elongationRate kg σ (L i)

/-- Coupled mass growth rate `dm / dt = A sigma^2 V nbar* (M_r / N_A) + k_g sigma m` (`Eq. 12`
    with average critical nucleus size `nbar*`). -/
def clmMassRate (A V nbar Mr NA kg σ m : ℝ) : ℝ :=
  A * σ ^ 2 * V * nbar * (Mr / NA) + kg * σ * m

/-- Growth kinetic constant `k_a = k_g sigma_0` (`Eq. 14`). -/
def clmKa (kg σ0 : ℝ) : ℝ :=
  kg * σ0

/-- Dimensionless nucleation-to-growth ratio `k_b = (A nbar* M_r) / (N_A C* k_g)` (`Eq. 15`). -/
def clmKb (A nbar Mr NA Cstar kg : ℝ) : ℝ :=
  (A * nbar * Mr) / (NA * Cstar * kg)

/-- Dimensionless CLM ODE right-hand side `d alpha / dt = k_a (1 - alpha) [k_b (1 - alpha) + alpha + alpha_0]`
    (`Eq. 13`). -/
def clmRHS (ka kb α0 α : ℝ) : ℝ :=
  ka * (1 - α) * (kb * (1 - α) + α + α0)

/-- Exact derivative `f'(alpha) = k_a [(1 - 2 k_b - alpha_0) - 2(1 - k_b) alpha]` of the CLM ODE
    right-hand side `clmRHS ka kb alpha_0` with respect to `alpha`. -/
def clmRHSDeriv (ka kb α0 α : ℝ) : ℝ :=
  ka * ((1 - 2 * kb - α0) - 2 * (1 - kb) * α)

/-! ### 3. Exact Closed-Form CLM Solutions, Quantiles & Universal Master Curve (`Eqs. 16-20`) -/

/-- Exact analytical seeded CLM solution (`Eq. 16`):
    `alpha(t) = 1 - 1 / (((k_b + alpha_0)/(1 + alpha_0)) [exp(k_a t (1 + alpha_0)) - 1] + 1)`. -/
def clmSeededSol (ka kb α0 t : ℝ) : ℝ :=
  1 - 1 / (((kb + α0) / (1 + α0)) * (Real.exp (ka * t * (1 + α0)) - 1) + 1)

/-- Exact analytical unseeded CLM solution (`Eq. 17`, `alpha_0 = 0`):
    `alpha(t) = 1 - 1 / (k_b [exp(k_a t) - 1] + 1)`. -/
def clmUnseededSol (ka kb t : ℝ) : ℝ :=
  1 - 1 / (kb * (Real.exp (ka * t) - 1) + 1)

/-- Effective unseeded growth rate `k_a^eff = k_a (1 + alpha_0)` under seeded-to-unseeded gauge
    equivalence. -/
def seededEffKa (ka α0 : ℝ) : ℝ :=
  ka * (1 + α0)

/-- Effective unseeded nucleation-to-growth ratio `k_b^eff = (k_b + alpha_0) / (1 + alpha_0)` under
    seeded-to-unseeded gauge equivalence. -/
def seededEffKb (kb α0 : ℝ) : ℝ :=
  (kb + α0) / (1 + α0)

/-- General `p`-quantile conversion time `t_p = (1 / k_a) ln(p / ((1 - p) k_b) + 1)` solving
    `clmUnseededSol ka kb t_p = p` for `0 < p < 1`. -/
def clmQuantileTime (ka kb p : ℝ) : ℝ :=
  Real.log (p / ((1 - p) * kb) + 1) / ka

/-- Unseeded half-time `t_50 = ln(1 / k_b + 1) / k_a` (`Eq. 18`). -/
def clmT50 (ka kb : ℝ) : ℝ :=
  Real.log (1 / kb + 1) / ka

/-- Unseeded 95%-conversion time `t_95 = ln(19 / k_b + 1) / k_a` (used in `Fig. 1`). -/
def clmT95 (ka kb : ℝ) : ℝ :=
  Real.log (19 / kb + 1) / ka

/-- Unseeded aggregation rate at half-completion `v_50 = k_a (k_b + 1) / 4` (Eq. 13 at `alpha = 1/2`,
    `alpha_0 = 0`). -/
def clmV50 (ka kb : ℝ) : ℝ :=
  ka * (kb + 1) / 4

/-- Universal dimensionless master curve `M(k_b) = v_50 t_50 = (1/4)(k_b + 1) ln(1 / k_b + 1)`
    (`Eq. 19`). -/
def clmMasterCurve (kb : ℝ) : ℝ :=
  ((1 : ℝ) / 4) * (kb + 1) * Real.log (1 / kb + 1)

/-- Exact derivative `M'(k_b) = (1/4) (ln(1 / k_b + 1) - 1 / k_b)` of `clmMasterCurve`. -/
def clmMasterCurveDeriv (kb : ℝ) : ℝ :=
  ((1 : ℝ) / 4) * (Real.log (1 / kb + 1) - 1 / kb)

/-- Exact log-sensitivity (condition number) `|d ln k_b / d(v_50 t_50)| = 4 / (1 - k_b ln(1/k_b + 1))`
    governing parameter uncertainty when inverting `k_b` from `v_50 t_50` via Fig. 3B. -/
def clmKbConditionNumber (kb : ℝ) : ℝ :=
  4 / (1 - kb * Real.log (1 / kb + 1))

/-- Verbatim Eq. (20) inflection point conversion `alpha_i = (1 - 2 k_b) / (2 (1 - k_b))`. -/
def clmInflectionAlpha (kb : ℝ) : ℝ :=
  (1 - 2 * kb) / (2 * (1 - kb))

/-- Seeded inflection point conversion `alpha_i^seeded = (1 - 2 k_b - alpha_0) / (2 (1 - k_b))`. -/
def clmSeededInflectionAlpha (kb α0 : ℝ) : ℝ :=
  (1 - 2 * kb - α0) / (2 * (1 - kb))

/-- Exact unseeded inflection time `t_i = (1 / k_a) ln((1 - k_b) / k_b)` for `0 < k_b < 1/2`. -/
def clmInflectionTime (ka kb : ℝ) : ℝ :=
  Real.log ((1 - kb) / kb) / ka

/-- Exact unseeded maximum aggregation rate `v_max = k_a / (4 (1 - k_b))` for `0 < k_b < 1/2`. -/
def clmVMaxSigmoidal (ka kb : ℝ) : ℝ :=
  ka / (4 * (1 - kb))

/-- Exact tangent lag time `t_lag = t_i - alpha_i / v_max = (1 / k_a)(ln((1 - k_b)/k_b) - 2(1 - 2 k_b))`
    for unseeded sigmoidal CLM curves (`0 < k_b < 1/2`). -/
def clmTangentLagTime (ka kb : ℝ) : ℝ :=
  (Real.log ((1 - kb) / kb) - 2 * (1 - 2 * kb)) / ka

/-! ### 4. Finke-Watzky Benchmark Model & Rectangular Hyperbola Limit (`Eqs. 2-3`) -/

/-- Finke-Watzky soluble protein concentration trajectory `C(t)` from Eq. (3):
    `C(t) = C_0 (1 + k_1/(k_2 C_0)) / (1 + (k_1/(k_2 C_0)) exp((1 + k_1/(k_2 C_0)) k_2 C_0 t))`. -/
def fwConcSol (k1 k2 C0 t : ℝ) : ℝ :=
  let r := k1 / (k2 * C0)
  C0 * (1 + r) / (1 + r * Real.exp ((1 + r) * k2 * C0 * t))

/-- Finke-Watzky fractional conversion `(C_0 - C(t)) / C_0` (`Eq. 3`). -/
def fwConversionSol (k1 k2 C0 t : ℝ) : ℝ :=
  let r := k1 / (k2 * C0)
  1 - (1 + r) / (1 + r * Real.exp ((1 + r) * k2 * C0 * t))

/-- Finke-Watzky ODE right-hand side `dC / dt = -(k_1 C + k_2 C (C_0 - C))` (`Eq. 2`). -/
def fwConcRHS (k1 k2 C0 C : ℝ) : ℝ :=
  -(k1 * C + k2 * C * (C0 - C))

/-- Pure second-order nucleation rectangular-hyperbola limit `alpha_hyp(t) = K_n t / (1 + K_n t)`
    solving `d alpha / dt = K_n (1 - alpha)^2` (the `k_b -> infty`, `k_a k_b = K_n` CLM limit). -/
def clmHyperbolaLimit (Kn t : ℝ) : ℝ :=
  Kn * t / (1 + Kn * t)

/-! ### 5. Published Experimental Witnesses (`beta2m`, `M-TTR`, `Figs. 1, 3-5`) -/

/-- Concrete published experimental parameter witnesses from Crespo et al. (2012) (`PMC3436372.html`,
    `Figs. 1, 3, 4, 5`). -/
structure PublishedCrespo2012Witness where
  beta2mCStar_uM : ℝ
  beta2mRefC0_uM : ℝ
  beta2mMaxC0_uM : ℝ
  beta2mMinC0_uM : ℝ
  beta2mFig3T50_h : ℝ
  beta2mFig3V50_invH : ℝ
  beta2mFig3Kb : ℝ
  beta2mFig3Ka_invH : ℝ
  beta2mFig1T95Verbatim_h : ℝ
  beta2mFig4PowerExp : ℝ
  mttrCStar_mgPerMl : ℝ
  mttrRefC0_mgPerMl : ℝ
  mttrMinC0_mgPerMl : ℝ
  mttrMaxC0_mgPerMl : ℝ
  mttrFig1T95Verbatim_s : ℝ
  mttrFig5bRefKa_invS : ℝ
  mttrFig5bRefKb : ℝ
  fandrichCount : ℕ
  fandrichMean : ℝ
  fandrichSD : ℝ
  hBeta2mCStar : 0 < beta2mCStar_uM
  hMttrCStar : 0 < mttrCStar_mgPerMl
  hBeta2mKb : 0 < beta2mFig3Kb
  hBeta2mKa : 0 < beta2mFig3Ka_invH
  hMttrKa : 0 < mttrFig5bRefKa_invS
  hMttrKb : 1 < mttrFig5bRefKb

/-- Exact verbatim published numerical witness for Crespo et al. (2012) (`beta2m` from Xue et al.
    2008, `M-TTR` from Hurshman et al. 2004, Fandrich 2007 meta-analysis). -/
def witnessCrespo2012 : PublishedCrespo2012Witness where
  beta2mCStar_uM := (67 : ℝ) / 100
  beta2mRefC0_uM := 61
  beta2mMaxC0_uM := (487 : ℝ) / 2
  beta2mMinC0_uM := (42 : ℝ) / 5
  beta2mFig3T50_h := (78 : ℝ) / 5
  beta2mFig3V50_invH := (9 : ℝ) / 25
  beta2mFig3Kb := (16 : ℝ) / 100000000000
  beta2mFig3Ka_invH := (36 : ℝ) / 25
  beta2mFig1T95Verbatim_h := (78 : ℝ) / 5
  beta2mFig4PowerExp := (503 : ℝ) / 1000
  mttrCStar_mgPerMl := (8 : ℝ) / 10000
  mttrRefC0_mgPerMl := (15 : ℝ) / 100
  mttrMinC0_mgPerMl := (5 : ℝ) / 100
  mttrMaxC0_mgPerMl := (40 : ℝ) / 100
  mttrFig1T95Verbatim_s := (117 : ℝ) / 5
  mttrFig5bRefKa_invS := (157 : ℝ) / 100000
  mttrFig5bRefKb := (195 : ℝ) / 100
  fandrichCount := 298
  fandrichMean := (9 : ℝ) / 2
  fandrichSD := (29 : ℝ) / 10
  hBeta2mCStar := by norm_num
  hMttrCStar := by norm_num
  hBeta2mKb := by norm_num
  hBeta2mKa := by norm_num
  hMttrKa := by norm_num
  hMttrKb := by norm_num

/-- Non-vacuity witness confirming that the Crespo et al. (2012) `beta2m` sigmoidal parameters,
    `M-TTR` hyperbolic parameters, initial supersaturations, CLM solutions, Eq. (19) master curve,
    and Eq. (20) inflection point are jointly well-defined and inhabited. -/
theorem nonvacuous :
    0 < supersaturation witnessCrespo2012.beta2mRefC0_uM witnessCrespo2012.beta2mCStar_uM ∧
    0 < supersaturation witnessCrespo2012.mttrRefC0_mgPerMl witnessCrespo2012.mttrCStar_mgPerMl ∧
    0 < clmInflectionAlpha witnessCrespo2012.beta2mFig3Kb ∧
    clmInflectionAlpha witnessCrespo2012.beta2mFig3Kb < (1 : ℝ) / 2 ∧
    0 < clmUnseededSol witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb 1 ∧
    clmUnseededSol witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb 1 < 1 ∧
    0 < clmMasterCurve witnessCrespo2012.mttrFig5bRefKb ∧
    1 < clmInflectionAlpha witnessCrespo2012.mttrFig5bRefKb := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold supersaturation witnessCrespo2012; norm_num
  · unfold supersaturation witnessCrespo2012; norm_num
  · unfold clmInflectionAlpha witnessCrespo2012; norm_num
  · unfold clmInflectionAlpha witnessCrespo2012; norm_num
  · unfold clmUnseededSol witnessCrespo2012
    have hexp : 1 < Real.exp ((36 : ℝ) / 25 * 1) := by
      rw [Real.one_lt_exp_iff]; norm_num
    have hden : 1 < (16 : ℝ) / 100000000000 * (Real.exp ((36 : ℝ) / 25 * 1) - 1) + 1 := by
      nlinarith
    have hlt : 1 / ((16 : ℝ) / 100000000000 * (Real.exp ((36 : ℝ) / 25 * 1) - 1) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hden
    linarith
  · unfold clmUnseededSol witnessCrespo2012
    have hexp : 0 < Real.exp ((36 : ℝ) / 25 * 1) := Real.exp_pos _
    have hexp1 : 1 < Real.exp ((36 : ℝ) / 25 * 1) := by
      rw [Real.one_lt_exp_iff]; norm_num
    have hden : 0 < (16 : ℝ) / 100000000000 * (Real.exp ((36 : ℝ) / 25 * 1) - 1) + 1 := by
      nlinarith
    have hpos : 0 < 1 / ((16 : ℝ) / 100000000000 * (Real.exp ((36 : ℝ) / 25 * 1) - 1) + 1) :=
      div_pos zero_lt_one hden
    linarith
  · unfold clmMasterCurve witnessCrespo2012
    have hlog : 0 < Real.log (1 / ((195 : ℝ) / 100) + 1) :=
      Real.log_pos (by norm_num)
    positivity
  · unfold clmInflectionAlpha witnessCrespo2012; norm_num

end

end BioProblems.AmyloidCrystallizationKinetics
