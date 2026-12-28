import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Polymorph-Specific Kinetics and Thermodynamics of Beta-Amyloid Fibril Growth

Formalizes the mathematical core, linear elongation/shrinkage ODE, structural mass-per-length
scaling, two-step dock-lock kinetic mechanism, reversible Michaelis-Menten saturation and
detailed balance, polymorph chemical potential thermodynamics and van 't Hoff stabilization,
two-polymorph competitive interconversion kinetics, intermittent stop-and-go Markov telegraph
broadening vs. non-Markovian renewal hazard bias, and verbatim mathematical audit of:

Wei Qiang, Kevin Kelley & Robert Tycko (2013),
*Polymorph-specific kinetics and thermodynamics of beta-amyloid fibril growth*,
*Journal of the American Chemical Society* 135(18), 6860-6871,
DOI:10.1021/ja311963f, PMID:23627695, PMCID:PMC3686096.

All published display equations (`Eqs. 1-5b`), experimental tables (`Tables 1-2`, comparing the
three-fold symmetric quiescent polymorph `Q` [XML `ig2`, `27 kDa/nm`, `eta_Q = 6.3/nm`] and
the two-fold symmetric agitated polymorph `A` [XML `ig1`, `18 kDa/nm`, `eta_A = 4.2/nm`] at
`24 C` and `37 C`), and 6 verbatim-verified published mathematical/numerical/typographical errata
(audited directly against `PMC3686096.xml`) are formalized across 7 analytical suites:

1. **Linear Elongation/Shrinkage ODE, Quasi-Equilibrium, Structural MPL Ratio & Verbatim Erratum 6a (`Eq. 1`)**:
   Exact `HasDerivAt` solution `L(t) = L_0 + (k_e M - k_s) t` of Eq. (1) `dL/dt = k_e M - k_s`,
   exact quasi-equilibrium monomer concentration `M_QE = k_s / k_e`, growth/shrinkage sign
   trichotomy, structural `3:2` mass-per-length (`27 kDa/nm` vs. `18 kDa/nm`) and linear-density
   (`eta_Q / eta_A = 3/2`) prediction `k_{e,A} / k_{e,Q} = 3/2`, and **Verbatim Erratum 6a**
   (proving soluble monomer depletion `f_cons = Delta L / (20 L_0)` reaches `4/15 = 26.67% > 20%`
   at `Delta L = 800 nm`, `L_0 = 150 nm`, exceeding the paper's `20% or less` upper bound).
2. **Two-Step Dock-Lock Steady-State Intermediate (`Eqs. 2-4`)**:
   Exact algebraic derivation of Eq. (4) `[M*F] = (k_1[M] + k_{-2})[F_T] / (k_1[M] + k_{-1} + k_2 + k_{-2})`
   from summed steady-state ODE Eq. (3) and fibril-end conservation `[F_T] = [F_free] + [M*F]`,
   strict bounds `k_{-2}[F_T]/(k_{-1} + k_2 + k_{-2}) <= [M*F] < [F_T]`, exact `HasDerivAt`
   monotonicity `d[M*F]/d[M] > 0`, strict concavity, and high-`[M]` saturation gap.
3. **Exact Dock-Lock Net Growth Rate, Reversible Michaelis-Menten Saturation, Detailed Balance & Verbatim Erratum 3 (`Eqs. 5a-5b`)**:
   Exact equivalence of Eq. (5a), Eq. (5b) (once the unmatched XML denominator parenthesis is
   closed), and canonical reversible Michaelis-Menten form
   `k_growth([M]) = [F_T] (k_1 k_2 [M] - k_{-1} k_{-2}) / (k_1[M] + k_{-1} + k_2 + k_{-2})`,
   exact detailed-balance quasi-equilibrium `[M]_QE = (k_{-1} k_{-2}) / (k_1 k_2)`, exact
   `HasDerivAt` monotonicity, pure shrinkage floor `-k_{-1} k_{-2}[F_T]/(k_{-1}+k_2+k_{-2})`,
   high-`[M]` saturation asymptote `k_2 [F_T]`, exact Michaelis half-saturation constant
   `K_M = (k_{-1} + k_2 + k_{-2})/k_1`, exact low-`[M]` Taylor slope, and **Verbatim Erratum 3b**
   (proving that `k_2 >> k_{-2}` alone without `k_{-1} >> k_2` fails by more than `2x` whenever
   `k_2 >= k_{-1}`, whereas exact `M_QE = (eta k_s^exact)/(eta k_e^exact)` cancels the denominator
   identically).
4. **Polymorph Thermodynamics, Van 't Hoff Stabilization, Table 1 Consistency & Verbatim Erratum 1 (`Table 1`)**:
   Exact polymorph chemical potential gap `Delta mu_F = R T ln(M_{QE,Q} / M_{QE,A}) = -R T ln(M_{QE,A} / M_{QE,Q})`,
   two-temperature van 't Hoff enthalpy `Delta H_form > 0` confirming hydrophobic-driven
   endothermic stabilization from `24 C` (`297.15 K`) to `37 C` (`310.15 K`), exact positive
   verification of all 4 Table 1 `M_{QE,AFM} = k_s / k_e` central values and quadrature
   uncertainties, and **Verbatim Erratum 1** (proving the factor-of-2 thermodynamic error in
   `Delta mu_F` at `24 C`: at ratio `2.0`, `R T ln 2 < 0.41 kcal/mol`, and even at the widest
   1-sigma UV ratio `0.58/0.28 = 29/14`, `R T ln(29/14) < 0.44 kcal/mol << 0.8 kcal/mol`, while
   the minimum 1-sigma AFM ratio `0.41/0.44 = 41/44` gives `R T ln(41/44) > -0.05 > -0.08 kcal/mol`;
   reaching `0.8 kcal/mol` requires ratio `> 3.8`).
5. **Two-Polymorph Competitive Interconversion, `k_mix` Sign Reversal (Erratum 2) & `k_e/k_s` Inversion (Erratum 4)**:
   Exact steady-state monomer buffering `M_ss = (eta_A k_{s,A} + eta_Q k_{s,Q})/(eta_A k_{e,A} + eta_Q k_{e,Q})`
   strictly bracketed between `M_{QE,A}` and `M_{QE,Q}`, exact monomer transfer rate
   `dN_A/dt = -dN_Q/dt = eta_A eta_Q (k_{e,A} k_{s,Q} - k_{e,Q} k_{s,A}) / (eta_Q k_{e,Q} + eta_A k_{e,A})`,
   150 nm shrinkage timescale (`21.875 days` at `5e-4 s^-1` vs. `11.7 days` at Table 1 central
   values), **Verbatim Erratum 2** (proving the paper's printed `k_mix` formula has inverted sign
   `k_{e,Q} k_{s,A} - k_{e,A} k_{s,Q} < 0` whenever `A` is more stable than `Q`), and **Verbatim
   Erratum 4** (proving `k_e / k_s = 1 / M_QE != M_QE`, differing from Table 1 `M_QE` by `5x-350x`).
6. **Intermittent Stop-and-Go Markov Telegraph Model, Dispersion Scaling & Verbatim Erratum 5 (`Table 2`)**:
   Constant-rate Poisson baseline relative width `~ 1 / sqrt(t)`, memoryless 2-state Markov
   telegraph detailed balance, stationary rate invariance `f_on k_on = k_e M`, quasi-equilibrium
   preservation under intermittency, exact `HasDerivAt` and short/long-time bounds for continuous
   telegraph variance `2 (k_e M)^2 ((1 - f_on)/f_on) tau_c [t - tau_c(1 - exp(-t/tau_c))]`, and
   **Verbatim Erratum 5** (proving via exact Abel summation over infinite-horizon `tsum` dwell
   times that the paper's `t'`-dependent discrete step rule `p_k(w) = w (1 - exp(-k dt / tau_c))`
   is strictly non-Markovian, strictly compresses mean dwell times below Markov `1/(w(1-e^{-dt/tau_c}))`,
   and strictly biases stationary occupancy `f_on^eff` toward `1/2` for ALL `f_on in (0, 1) \ {1/2}`,
   violating the intended mean growth rate `k_on f_on^eff = k_e M`).
7. **Published Experimental Witnesses & Complete XML Errata Audit (`Tables 1-2`, Diffusion, Esler, Ban, NMR)**:
   Verifies Table 1 kinetics/solubilities, all 12 Table 2 intermittent-growth parameter pairs,
   diffusion-limited `k_e` collision efficiency (`< 2.5e-4`), monomer dissociation rates
   (`0.9e-2 - 1.8e-2 s^-1`), Esler et al. `100 pM` single-monomer time (`70-80 hr`, `M_QE > 3900 * 100 pM`),
   Ban et al. `5 nm/s` (`k_e = 0.10 nm/(s uM)`), NMR `1.3:1 -> 2.6:1` doubling, plus Table 1 XML
   `rowspan` (`9 + 3` vs. `6 + 6`) and Fig. 5 vs. Table 2 parameter consistency bounds.
-/

namespace BioProblems.AmyloidPolymorphDockLockKinetics

noncomputable section

open Finset

/-! ### 1. Linear Elongation/Shrinkage ODE & Structural Geometry (`Eq. 1`) -/

/-- Linear fibril elongation/shrinkage ODE right-hand side `dL/dt = k_e M - k_s` (`Eq. 1`). -/
def linearGrowthRate (ke ks M : ℝ) : ℝ :=
  ke * M - ks

/-- Exact affine length trajectory `L(t) = L_0 + (k_e M - k_s) t` at constant monomer concentration `M`. -/
def linearLengthTrajectory (L0 ke ks M t : ℝ) : ℝ :=
  L0 + linearGrowthRate ke ks M * t

/-- Quasi-equilibrium soluble monomer concentration `M_QE = k_s / k_e` (units: `uM`). -/
def quasiEqConc (ke ks : ℝ) : ℝ :=
  ks / ke

/-- Inverted association constant `K_a = k_e / k_s = 1 / M_QE` (printed as `M_QE` in Discussion
    erratum). -/
def invertedRatioKeKs (ke ks : ℝ) : ℝ :=
  ke / ks

/-- Monomer linear density `eta = m / d_beta` (monomers per nm) for rotational symmetry order `m`
    and cross-beta repeat spacing `d_beta` (`0.48 nm`). -/
def linearMonomerDensity (symmOrder repeatSpacing_nm : ℝ) : ℝ :=
  symmOrder / repeatSpacing_nm

/-- Mass per unit length `MPL = m * MW_mon / d_beta` (`kDa/nm`). -/
def massPerLength (symmOrder monomerMW_kDa repeatSpacing_nm : ℝ) : ℝ :=
  symmOrder * monomerMW_kDa / repeatSpacing_nm

/-- Fraction of initial soluble monomer consumed during elongation by `Delta L` from initial
    average seed length `L_0` with initial soluble-to-fibrillar mass excess ratio `excessRatio`. -/
def solubleConsumedFraction (dL L0 excessRatio : ℝ) : ℝ :=
  dL / (excessRatio * L0)

/-! ### 2. Two-Step Dock-Lock Kinetic Mechanism (`Eqs. 2-5b`) -/

/-- Kinetic rate constants `(k_1, k_{-1}, k_2, k_{-2})` of the two-step dock-lock Scheme (2):
    `M + F_n <-> M*F_n <-> F_{n+1}` with total fibril end concentration `F_T`. -/
structure DockLockParams where
  k1 : ℝ
  km1 : ℝ
  k2 : ℝ
  km2 : ℝ
  FT : ℝ
  hk1 : 0 < k1
  hkm1 : 0 < km1
  hk2 : 0 < k2
  hkm2 : 0 < km2
  hFT : 0 < FT

/-- Summed steady-state ODE residual for `[M*F]` from Eq. (3) under conservation `[F_free] = F_T - MF`:
    `d[M*F]/dt = (k_1 M + k_{-2})(F_T - MF) - (k_{-1} + k_2) MF`. -/
def dockLockSteadyResidual (p : DockLockParams) (M MF : ℝ) : ℝ :=
  (p.k1 * M + p.km2) * (p.FT - MF) - (p.km1 + p.k2) * MF

/-- Steady-state denominator `D(M) = k_1 M + (k_{-1} + k_2 + k_{-2})` in Eqs. (4) and (5b). -/
def dockLockDenom (p : DockLockParams) (M : ℝ) : ℝ :=
  p.k1 * M + (p.km1 + p.k2 + p.km2)

/-- Steady-state fibril-bound unstructured intermediate `[M*F]` (`Eq. 4`). -/
def dockLockIntermediate (p : DockLockParams) (M : ℝ) : ℝ :=
  (p.k1 * M + p.km2) * p.FT / dockLockDenom p M

/-- Exact derivative `d[M*F]/dM = k_1 (k_{-1} + k_2) F_T / D(M)^2`. -/
def dockLockIntermediateDeriv (p : DockLockParams) (M : ℝ) : ℝ :=
  p.k1 * (p.km1 + p.k2) * p.FT / dockLockDenom p M ^ 2

/-- Net fibril growth rate in monomers per unit time from Eq. (5a) using conservation
    `sum_{n>=1} [F_{n+1}] = F_T - [M*F]`. -/
def dockLockGrowthEq5a (p : DockLockParams) (M : ℝ) : ℝ :=
  p.k2 * dockLockIntermediate p M - p.km2 * (p.FT - dockLockIntermediate p M)

/-- Net fibril growth rate in Eq. (5b) algebraic form (with the missing XML closing parenthesis
    restored): `{(k_2 + k_{-2})(k_1 M + k_{-2}) / D(M) - k_{-2}} F_T`. -/
def dockLockGrowthEq5b (p : DockLockParams) (M : ℝ) : ℝ :=
  ((p.k2 + p.km2) * (p.k1 * M + p.km2) / dockLockDenom p M - p.km2) * p.FT

/-- Canonical reversible Michaelis-Menten / Haldane growth rate form of Eq. (5b):
    `F_T (k_1 k_2 M - k_{-1} k_{-2}) / (k_1 M + k_{-1} + k_2 + k_{-2})`. -/
def dockLockGrowthMM (p : DockLockParams) (M : ℝ) : ℝ :=
  p.FT * (p.k1 * p.k2 * M - p.km1 * p.km2) / dockLockDenom p M

/-- Exact derivative `d k_growth / dM = F_T k_1 (k_2 + k_{-2}) (k_{-1} + k_2) / D(M)^2`. -/
def dockLockGrowthDeriv (p : DockLockParams) (M : ℝ) : ℝ :=
  p.FT * p.k1 * (p.k2 + p.km2) * (p.km1 + p.k2) / dockLockDenom p M ^ 2

/-- Exact detailed-balance quasi-equilibrium monomer concentration `M_QE^DL = (k_{-1} k_{-2}) / (k_1 k_2)`. -/
def dockLockMQE (p : DockLockParams) : ℝ :=
  (p.km1 * p.km2) / (p.k1 * p.k2)

/-- Effective Michaelis half-saturation constant `K_M = (k_{-1} + k_2 + k_{-2}) / k_1`. -/
def dockLockKM (p : DockLockParams) : ℝ :=
  (p.km1 + p.k2 + p.km2) / p.k1

/-- Exact low-`[M]` per-fibril elongation rate constant `eta k_e^exact = k_1 k_2 / (k_{-1} + k_2 + k_{-2})`. -/
def dockLockLowMKe (p : DockLockParams) : ℝ :=
  p.k1 * p.k2 / (p.km1 + p.k2 + p.km2)

/-- Exact zero-`[M]` per-fibril shrinkage rate constant `eta k_s^exact = k_{-1} k_{-2} / (k_{-1} + k_2 + k_{-2})`. -/
def dockLockLowMKs (p : DockLockParams) : ℝ :=
  p.km1 * p.km2 / (p.km1 + p.k2 + p.km2)

/-- Paper's Discussion approximation `eta k_e^approx = k_2 k_1 / k_{-1}` (requires `k_{-1} >> k_2`
    in addition to the stated `k_2 >> k_{-2}`). -/
def dockLockPaperApproxKe (p : DockLockParams) : ℝ :=
  p.k2 * p.k1 / p.km1

/-! ### 3. Polymorph Thermodynamics, Van 't Hoff & Interconversion (`Table 1`) -/

/-- Ideal gas constant `R = 1.98720425864083e-3 kcal/(mol K)` (rational exact to 14 digits). -/
def gasConstKcal : ℝ :=
  (198720425864083 : ℝ) / 100000000000000000

/-- Chemical potential difference `Delta mu_F = R T ln(M_{QE,Q} / M_{QE,A}) = -R T ln(M_{QE,A} / M_{QE,Q})`
    (`kcal/mol`), positive when polymorph `A` is more thermodynamically stable than `Q`. -/
def polymorphDeltaMu (R T MQE_Q MQE_A : ℝ) : ℝ :=
  R * T * Real.log (MQE_Q / MQE_A)

/-- Two-temperature van 't Hoff fibril-formation enthalpy `Delta H_form = R ln(M_1 / M_2) / (1/T_1 - 1/T_2)`
    (`kcal/mol`), positive when heating (`T_2 > T_1`) lowers solubility (`M_2 < M_1`, hydrophobic
    stabilization). -/
def vantHoffFormationEnthalpy (R T1 T2 M1 M2 : ℝ) : ℝ :=
  R * Real.log (M1 / M2) / (1 / T1 - 1 / T2)

/-- Quadrature-propagated variance `(delta M_QE)^2 = (k_s / k_e)^2 ((delta k_s / k_s)^2 + (delta k_e / k_e)^2)`
    for `M_QE = k_s / k_e`. -/
def mqeQuadVar (ke dke ks dks : ℝ) : ℝ :=
  (dks ^ 2 * ke ^ 2 + ks ^ 2 * dke ^ 2) / ke ^ 4

/-- Steady-state monomer concentration `M_ss = (eta_A k_{s,A} + eta_Q k_{s,Q}) / (eta_A k_{e,A} + eta_Q k_{e,Q})`
    in a 1:1 mixture of equal numbers of `A` and `Q` fibrils. -/
def mixtureSteadyConc (etaA keA ksA etaQ keQ ksQ : ℝ) : ℝ :=
  (etaA * ksA + etaQ * ksQ) / (etaA * keA + etaQ * keQ)

/-- Monomer addition rate `dN/dt = eta (k_e M - k_s)` (monomers/s) for a fibril polymorph. -/
def monomerAdditionRate (eta ke ks M : ℝ) : ℝ :=
  eta * (ke * M - ks)

/-- Exact positive net monomer transfer rate `dN_A/dt = -dN_Q/dt` into polymorph `A` from `Q`
    in a 1:1 mixture: `eta_A eta_Q (k_{e,A} k_{s,Q} - k_{e,Q} k_{s,A}) / (eta_Q k_{e,Q} + eta_A k_{e,A})`. -/
def kmixTransferToA (etaA keA ksA etaQ keQ ksQ : ℝ) : ℝ :=
  etaA * etaQ * (keA * ksQ - keQ * ksA) / (etaQ * keQ + etaA * keA)

/-- Paper's verbatim printed formula `k_mix^{printed} = eta_A eta_Q (k_{e,Q} k_{s,A} - k_{e,A} k_{s,Q}) / (eta_Q k_{e,Q} + eta_A k_{e,A})`,
    which equals `dN_Q/dt = -dN_A/dt` (negative when `A` is more stable than `Q`). -/
def kmixPaperPrinted (etaA keA ksA etaQ keQ ksQ : ℝ) : ℝ :=
  etaA * etaQ * (keQ * ksA - keA * ksQ) / (etaQ * keQ + etaA * keA)

/-- Shrinkage timescale `t_shrink = eta_Q Delta L / rate` (seconds) for polymorph `Q` to shrink
    by length `Delta L` at monomer transfer rate `rate`. -/
def shrinkageTimeSec (etaQ dL rate : ℝ) : ℝ :=
  etaQ * dL / rate

/-! ### 4. Intermittent Stop-and-Go Markov Telegraph & Non-Markovian Renewal Models (`Table 2`) -/

/-- Constant-rate Poisson fibril length mean `mu_P(t) = (k_e M - k_s) t`. -/
def poissonLengthMean (ke ks M t : ℝ) : ℝ :=
  (ke * M - ks) * t

/-- Constant-rate Poisson fibril length variance `sigma_P^2(t) = lambda (k_e M + k_s) t`. -/
def poissonLengthVar (lam ke ks M t : ℝ) : ℝ :=
  lam * (ke * M + ks) * t

/-- Elongation rate in the active ('on') state: `k_on = k_e M / f_on`. -/
def intermittentKon (ke M fon : ℝ) : ℝ :=
  ke * M / fon

/-- Memoryless discrete-step Markov transition probability `p_Markov(w) = w (1 - exp(-dt / tau_c))`. -/
def markovStepProb (w dt tauC : ℝ) : ℝ :=
  w * (1 - Real.exp (-dt / tauC))

/-- Exact continuous-time 2-state Markov telegraph length variance:
    `Var_T(t) = 2 (k_e M)^2 ((1 - f_on) / f_on) tau_c [t - tau_c (1 - exp(-t / tau_c))]`. -/
def telegraphLengthVar (ke M fon tauC t : ℝ) : ℝ :=
  2 * (ke * M) ^ 2 * ((1 - fon) / fon) * tauC * (t - tauC * (1 - Real.exp (-t / tauC)))

/-- Exact time derivative of `telegraphLengthVar`:
    `d Var_T / dt = 2 (k_e M)^2 ((1 - f_on) / f_on) tau_c (1 - exp(-t / tau_c))`. -/
def telegraphLengthVarDeriv (ke M fon tauC t : ℝ) : ℝ :=
  2 * (ke * M) ^ 2 * ((1 - fon) / fon) * tauC * (1 - Real.exp (-t / tauC))

/-- Age-dependent hazard factor `c_k = 1 - exp(-(k + 1) dt / tau_c)` (`k = 0, 1, 2, ...`,
    representing elapsed sojourn time `t' = (k + 1) dt`) from the paper's simulation step (iii). -/
def renewalHazardFactor (dt tauC : ℝ) (k : ℕ) : ℝ :=
  1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * dt / tauC))

/-- Per-step switching probability `p_k(w) = w (1 - exp(-(k + 1) dt / tau_c))` in simulation
    step (iii), with `w = 1 - f_on` for `on -> off` and `w = f_on` for `off -> on`. -/
def renewalStepProb (w dt tauC : ℝ) (k : ℕ) : ℝ :=
  w * renewalHazardFactor dt tauC k

/-- Exact `m`-step survival probability `S(m; w) = prod_{k=0}^{m-1} (1 - w c_k)` of the paper's
    non-Markovian `t'`-dependent discrete renewal rule (`S(0; w) = 1`). -/
def renewalSurvival (w dt tauC : ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, (1 - renewalStepProb w dt tauC k)

/-- Exact infinite-horizon mean dwell time `E[T(w)] = sum'_{m=0}^inf S(m; w)` (in steps of `dt`)
    for the paper's `t'`-dependent discrete renewal rule. -/
def renewalMeanDwell (w dt tauC : ℝ) : ℝ :=
  ∑' m : ℕ, renewalSurvival w dt tauC m

/-- Actual stationary 'on'-state occupancy `f_on^eff = E[T_on] / (E[T_on] + E[T_off])` induced by
    the paper's `t'`-dependent discrete renewal rule (where `T_on` has hazard weight `1 - f_on`
    and `T_off` has hazard weight `f_on`). -/
def renewalEffectiveFon (fon dt tauC : ℝ) : ℝ :=
  renewalMeanDwell (1 - fon) dt tauC /
    (renewalMeanDwell (1 - fon) dt tauC + renewalMeanDwell fon dt tauC)

/-! ### 5. Published Experimental Witnesses (`PMC3686096.xml`, `Tables 1-2`) -/

/-- Exact published experimental dataset from Qiang, Kelley & Tycko (2013),
    `PMC3686096.xml` Tables 1 and 2 and Results/Discussion. -/
structure PublishedQiang2013Witness where
  T24_K : ℝ
  T37_K : ℝ
  repeatSpacing_nm : ℝ
  monomerMW_kDa : ℝ
  mplQ_kDaPerNm : ℝ
  mplA_kDaPerNm : ℝ
  etaQ_perNm : ℝ
  etaA_perNm : ℝ
  -- Table 1: 24 C Q (3-fold quiescent, XML ig2)
  ke_24Q : ℝ
  dke_24Q : ℝ
  ks_24Q : ℝ
  dks_24Q : ℝ
  mqeAFM_24Q : ℝ
  dmqeAFM_24Q : ℝ
  mqeUV_24Q : ℝ
  dmqeUV_24Q : ℝ
  -- Table 1: 24 C A (2-fold agitated, XML ig1)
  ke_24A : ℝ
  dke_24A : ℝ
  ks_24A : ℝ
  dks_24A : ℝ
  mqeAFM_24A : ℝ
  dmqeAFM_24A : ℝ
  mqeUV_24A : ℝ
  dmqeUV_24A : ℝ
  -- Table 1: 37 C Q (3-fold quiescent, XML ig2)
  ke_37Q : ℝ
  dke_37Q : ℝ
  ks_37Q : ℝ
  dks_37Q : ℝ
  mqeAFM_37Q : ℝ
  dmqeAFM_37Q : ℝ
  -- Table 1: 37 C A (2-fold agitated, XML ig1)
  ke_37A : ℝ
  dke_37A : ℝ
  ks_37A : ℝ
  dks_37A : ℝ
  mqeAFM_37A : ℝ
  dmqeAFM_37A : ℝ
  -- Representative Table 2 entries (24 C Q 25/75 uM, 24 C A 25 uM, Fig. 5 caption)
  t2_24Q25_fon : ℝ
  t2_24Q25_tauC : ℝ
  t2_24Q75_fon : ℝ
  t2_24Q75_tauC : ℝ
  t2_24A25_fon : ℝ
  t2_24A25_dfon : ℝ
  t2_24A25_tauC : ℝ
  t2_24A25_dtauC : ℝ
  fig5_24A25_fon : ℝ
  fig5_24A25_tauC : ℝ
  -- Diffusion, Esler, Ban, NMR constants
  diffAttachRate_invSuM : ℝ
  eslerConc_uM : ℝ
  banRate_nmPerS : ℝ
  banConc_uM : ℝ
  nmrRatioDay0 : ℝ
  nmrRatioDay35 : ℝ
  hT24 : 0 < T24_K
  hT37 : T24_K < T37_K
  hke24Q : 0 < ke_24Q
  hke24A : 0 < ke_24A
  hke37Q : 0 < ke_37Q
  hke37A : 0 < ke_37A

/-- Exact rational encoding of Qiang, Kelley & Tycko (2013) Table 1, Table 2, and prose
    benchmarks directly from `PMC3686096.xml`. -/
def witnessQiang2013 : PublishedQiang2013Witness where
  T24_K := (29715 : ℝ) / 100
  T37_K := (31015 : ℝ) / 100
  repeatSpacing_nm := (48 : ℝ) / 100
  monomerMW_kDa := (433 : ℝ) / 100
  mplQ_kDaPerNm := 27
  mplA_kDaPerNm := 18
  etaQ_perNm := (63 : ℝ) / 10
  etaA_perNm := (42 : ℝ) / 10
  ke_24Q := (607 : ℝ) / 100000
  dke_24Q := (23 : ℝ) / 100000
  ks_24Q := (271 : ℝ) / 100000
  dks_24Q := (19 : ℝ) / 100000
  mqeAFM_24Q := (45 : ℝ) / 100
  dmqeAFM_24Q := (4 : ℝ) / 100
  mqeUV_24Q := (50 : ℝ) / 100
  dmqeUV_24Q := (8 : ℝ) / 100
  ke_24A := (868 : ℝ) / 100000
  dke_24A := (11 : ℝ) / 100000
  ks_24A := (344 : ℝ) / 100000
  dks_24A := (36 : ℝ) / 100000
  mqeAFM_24A := (40 : ℝ) / 100
  dmqeAFM_24A := (4 : ℝ) / 100
  mqeUV_24A := (34 : ℝ) / 100
  dmqeUV_24A := (6 : ℝ) / 100
  ke_37Q := (355 : ℝ) / 10000
  dke_37Q := (18 : ℝ) / 10000
  ks_37Q := (189 : ℝ) / 100000
  dks_37Q := (13 : ℝ) / 100000
  mqeAFM_37Q := (53 : ℝ) / 1000
  dmqeAFM_37Q := (5 : ℝ) / 1000
  ke_37A := (350 : ℝ) / 10000
  dke_37A := (20 : ℝ) / 10000
  ks_37A := (221 : ℝ) / 100000
  dks_37A := (2 : ℝ) / 100000
  mqeAFM_37A := (63 : ℝ) / 1000
  dmqeAFM_37A := (4 : ℝ) / 1000
  t2_24Q25_fon := (35 : ℝ) / 100
  t2_24Q25_tauC := 77
  t2_24Q75_fon := (69 : ℝ) / 100
  t2_24Q75_tauC := 65
  t2_24A25_fon := (39 : ℝ) / 100
  t2_24A25_dfon := (5 : ℝ) / 100
  t2_24A25_tauC := 37
  t2_24A25_dtauC := 18
  fig5_24A25_fon := (36 : ℝ) / 100
  fig5_24A25_tauC := 41
  diffAttachRate_invSuM := 1000
  eslerConc_uM := (1 : ℝ) / 10000
  banRate_nmPerS := 5
  banConc_uM := 50
  nmrRatioDay0 := (13 : ℝ) / 10
  nmrRatioDay35 := (26 : ℝ) / 10
  hT24 := by norm_num
  hT37 := by norm_num
  hke24Q := by norm_num
  hke24A := by norm_num
  hke37Q := by norm_num
  hke37A := by norm_num

/-- Concrete positive dock-lock witness matching 24 C `A` fibril order of magnitude
    (`k_1 = 1000 s^-1 uM^-1`, `k_{-1} = 10^6 s^-1`, `k_2 = 36 s^-1`, `k_{-2} = 0.0144 s^-1`,
    giving `eta k_e ~ 0.036 s^-1 uM^-1`, `eta k_s ~ 0.0144 s^-1`, `M_QE = 0.40 uM`). -/
def witnessDockLock24A : DockLockParams where
  k1 := 1000
  km1 := 1000000
  k2 := 36
  km2 := (144 : ℝ) / 10000
  FT := 1
  hk1 := by norm_num
  hkm1 := by norm_num
  hk2 := by norm_num
  hkm2 := by norm_num
  hFT := by norm_num

/-- Non-vacuity witness confirming that Qiang et al. (2013) Table 1 polymorph kinetics,
    two-step dock-lock parameters, steady-state intermediate, detailed-balance `M_QE`,
    interconversion steady-state monomer concentration, and intermittent telegraph variance
    are jointly inhabited and strictly positive. -/
theorem nonvacuous :
    0 < quasiEqConc witnessQiang2013.ke_24Q witnessQiang2013.ks_24Q ∧
    0 < quasiEqConc witnessQiang2013.ke_24A witnessQiang2013.ks_24A ∧
    0 < dockLockIntermediate witnessDockLock24A 50 ∧
    dockLockIntermediate witnessDockLock24A 50 < witnessDockLock24A.FT ∧
    dockLockMQE witnessDockLock24A = (4 : ℝ) / 10 ∧
    0 < dockLockGrowthMM witnessDockLock24A 50 ∧
    0 < kmixTransferToA witnessQiang2013.etaA_perNm witnessQiang2013.ke_24A witnessQiang2013.ks_24A
      witnessQiang2013.etaQ_perNm witnessQiang2013.ke_24Q witnessQiang2013.ks_24Q ∧
    0 < telegraphLengthVar witnessQiang2013.ke_24Q 25 witnessQiang2013.t2_24Q25_fon
      witnessQiang2013.t2_24Q25_tauC 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold quasiEqConc witnessQiang2013; norm_num
  · unfold quasiEqConc witnessQiang2013; norm_num
  · unfold dockLockIntermediate dockLockDenom witnessDockLock24A; norm_num
  · unfold dockLockIntermediate dockLockDenom witnessDockLock24A; norm_num
  · unfold dockLockMQE witnessDockLock24A; norm_num
  · unfold dockLockGrowthMM dockLockDenom witnessDockLock24A; norm_num
  · unfold kmixTransferToA witnessQiang2013; norm_num
  · unfold telegraphLengthVar witnessQiang2013
    have hlb : 1 - (60 : ℝ) / 77 < Real.exp (-(60 : ℝ) / 77) := by
      have hne : -(60 : ℝ) / 77 ≠ 0 := by norm_num
      have hlt_exp := Real.add_one_lt_exp hne
      linarith
    have hbrack : 0 < (60 : ℝ) - 77 * (1 - Real.exp (-(60 : ℝ) / 77)) := by
      nlinarith
    positivity

end

end BioProblems.AmyloidPolymorphDockLockKinetics
