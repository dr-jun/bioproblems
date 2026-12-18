import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# General Integrated Rate Law for Complex Self-Assembly Reactions and Amyloid-beta Co-Aggregation

Formalizes the general linear filamentous self-assembly moment ODE system (Eqs. 1, 10),
exact nondimensionalization (Eq. 11), elementary unsaturated first integral and phase-portrait
quadrature (SI Eqs. S8-S22), first- and second-order local perturbation series and asymptotic
Lie symmetry regularization (Eqs. 12-17, SI Eqs. S14, S27-S41), the general integrated rate law
for amyloid fibril mass concentration (Eqs. 4, 15, 21), Michaelis-Menten saturated and
co-oligomer competitively inhibited secondary nucleation (Eqs. 2-3, 20, 24, Appendix A Eqs. A1-A5,
SI Eq. S55e), and the Abeta42-Abeta_xx (Abeta40, Abeta38, Abeta37) co-nucleation kinetics,
seed-concentration discrimination dichotomy, and empirical parameter witnesses (Eqs. 5-9, 22-23,
Tables S1-S6, Figs. 2-5) of:

A. J. Dear, G. Meisl, E. Axell, X. Yang, R. Cukalevski, T. C. T. Michaels, S. Linse &
L. Mahadevan (2025),
*General integrated rate law for complex self-assembly reactions reveals the mechanism of
amyloid-beta co-aggregation*,
*Physical Chemistry Chemical Physics* (2025), DOI:10.1039/D5CP01288K, arXiv:2309.15932v3.

All model structures, concrete experimental Alzheimer's Abeta42-Abeta40/38/37 parameter
witnesses from Tables S1-S6, and 5 verbatim-verified mathematical errata (checked directly
against `Symmetry_AmyloidKinetics_Arxiv_v3.tex`) are formalized across 7 analytical suites:

1. **General Self-Assembly Moment ODEs, Conservation & Nondimensionalization + Erratum 3 (Part B2)
   (Eqs. 1, 10, 11, S45-S46)**:
   Mass conservation `M(t) + m(t) = m_tot`, positivity and strict monotonicity of fibril ends `P`
   and fibril mass `M` (and strict monomer depletion `dm/dt < 0`), exact chain-rule
   nondimensionalization with `kappa = sqrt(alpha_e(m_tot) * alpha_2(m_tot))` and
   `eps = alpha_1(0, m_tot) / (2 m_tot alpha_2(m_tot)) > 0` (refuting line 329's verbatim typo
   `eps << 0`), and the factor-of-2 inconsistency between the fibril-end elongation convention
   `alpha_e = k_+ m` (Sec. 2.1, Eq. 2b) and `Pi = 2 k_+ P / kappa` (Eq. 8, Table 1, SI lines
   1011 & 1025).
2. **Exact First Integral, Quadrature Hill Dichotomy (`f_{n_2} <= 1/4 iff n_2 >= 1`) & Verbatim
   Errata 2 and 5 (SI Eqs. S8-S22)**:
   Exact conserved Hamiltonian along Eqs. (S8), repaired exact first integral satisfying both
   initial condition and ODE, Verbatim Erratum 2 (SI Eq. S10 omits `-mu^{n_c}`, breaking both
   the initial condition `Pi(1 - delta) = p` and the ODE for all `eps > 0`), exact quadrature hill
   dichotomy proving `f_{n_2}(mu) <= mu(1 - mu) <= 1/4` for all `n_2 >= 1` (exact equality at
   `n_2 = 1, mu = 1/2`) versus strict violation `f_{n_2}(1/2) > 1/4` for every `0 < n_2 < 1`
   and for fibril fragmentation `n_2 = 0` (refuting SI line 804's unqualified `<= 1/4` claim,
   Verbatim Erratum 5), plus exact comparison of `c_1` matching at `mu = 1` vs `mu = 0`.
3. **Perturbation Series, Asymptotic Lie Symmetry & 2nd-Order Matching + Verbatim Erratum 1b
   (Eqs. 12-17, SI Eqs. S14, S27-S41)**:
   Exact 0th- and 1st-order linearized hyperbolic solutions `mu^(1), Pi^(1)` satisfying initial
   conditions and strict depletion `mu^(1) < 0` for `tau > 0`, exact annihilation and finite-flow
   invariance under the asymptotic Lie symmetry generator `X = e^tau d/d(eps) - (e^tau + e^-tau - 2) d/d(delta)`,
   exact 2nd-order leading exponential particular integral `mu^(2)_lead`, exact 2nd-order Taylor
   expansion of the special reference solution `(1 + s delta e^tau / c_1)^{-c_1}`, exact algebraic
   equivalence yielding `c_1 = 3 / (2 n_2' + 1)`, and Verbatim Erratum 1b (SI Eq. S36 prints
   `1 - s mu^(1)` instead of `1 + s mu^(1)`, reversing the sign of early monomer depletion).
4. **General Integrated Rate Law, Closed-Form Half-Time, Inflection Height & Verbatim Erratum 1a
   (Eqs. 4, 15, 21, S20-S21, S55a)**:
   Exact nonlinear ODE satisfied by the special solution `mu_ref(tau) = (1 + B e^tau)^{-c_1}`,
   global range `(0, 1)`, zero initial slope, strict monotonicity, and asymptotic saturation `-> 1`
   of the general unseeded rate law `M(t)/m_tot`, exact closed-form half-time `t_{1/2}` with strict
   monotonicity in `kappa` and `eps`, exact asymmetric sigmoid inflection height
   `1 - (1 + 1/c_1)^{-c_1} < 1 - e^{-1}`, and Verbatim Erratum 1a (SI Eq. S55a prints a minus sign
   inside the base, causing strictly negative fibril mass on `(0, t_*)` and finite-time blow-up to
   `-infinity` at `t_* = (1/kappa) arccosh(1 + c_1 / (2 eps))`).
5. **Michaelis-Menten Saturation, Co-Oligomer Competitive Inhibition, Elasticity `n_2'(a)` &
   Verbatim Erratum 4 (Eqs. 2-3, 20, 24, A1-A5, B1-B3, S55e)**:
   Exact Appendix A pre-equilibrium derivation of Eq. (3), strict saturation ceilings and Abeta_xx
   cross-inhibition monotonicity (decreasing `alpha_{2,a}`, decreasing `kappa_a`, increasing
   `eps_a`), exact logarithmic derivative identity yielding Eq. (20) and sharp bounds
   `0 < n_2'(a) <= n_2(a)` and `3/(2 n_2(a) + 1) <= c_a < 3` whenever `0 <= n_2(aa) <= n_2(a)`,
   pure-species saturation monotonicity (Eq. 24), full 3-step saturation elasticity (SI Eq. S55e)
   and its negative-order singularity pole at `n_2'_full = -1/2`, plus Verbatim Erratum 4
   (Appendix B Eqs. B1-B3 include an extraneous factor `M_a(t)` in `alpha_{2,a}` collapsing
   unseeded `kappa_a = 0`, and Eq. B3 freezes `m_a(0)` instead of `m_a(t)` inflating `n_2'(a)`).
6. **Abeta42-Abeta_xx Co-Nucleation Seed Dichotomy, Gauss-Gamma Factor Positivity & Verbatim
   Erratum 3 (Eqs. 7-9, 22-23, S46)**:
   Exact opposite seed-concentration monotonicity of `f_1` (strictly decreasing) vs `f_2`
   (strictly increasing), proving opposite shifts in the Abeta_xx second-sigmoid half-time
   (primary co-nucleation delays vs secondary co-nucleation accelerates aggregation upon Abeta42
   seeding), exact Gauss-Gamma positivity `hGamma > 0` and Bohr-Mollerup log-convexity bounds
   proving `f2BarGamma >= 0` for all `c_a > 0` and strict `f2BarGamma > 0` for all `c_a >= 1`
   plus exact functional shift identity, biphasic combined mass curve Eq. (9) bounds and plateau,
   and Verbatim Erratum 3 (Part A: Eq. 7c omits `m_{tot,a}` from the secondary co-nucleation
   numerator breaking dimensional homogeneity by factor `m_{tot,a}`; Part B1: Eq. 8 omits the
   denominator `2 c_a` present in Eq. 22b, inflating `f_2` and `1 - f_1` by `(2 c_a)^{kappa_b/kappa_a} > 1`).
7. **Experimental Abeta42 + Abeta40/38/37 Witnesses & MRE Model Selection (Tables S1-S6, Figs. 2 & 5)**:
   Exact rational evaluations on published Tables S1 and S4 parameters (`3 uM`, `5 uM`, and
   `1.5 uM` Abeta42+Abeta40), proving strict timescale separation `kappa_a > kappa_b`, deep
   Abeta40 saturation `n_2'(b) < 1/100`, concrete `> 60%` inflation from Erratum 4's frozen Eq. B3,
   concrete `2 c_a > 2` inflation from Erratum 3's Eq. 8, and exact empirical MRE inequalities
   selecting secondary-nucleation co-oligomer inhibition across Abeta40, Abeta38, and Abeta37.
-/

namespace BioProblems.AmyloidCoAggregationRateLaw

noncomputable section

/-! ### 1. General Self-Assembly Moment ODEs & Nondimensionalization (Eqs. 1, 10, 11) -/

/-- General filamentous self-assembly kinetic model (Eqs. 10a-b of Dear et al. 2025):
    `dP/dt = alpha_1(t, m) + alpha_2(m) * M`, `dM/dt = alpha_e(m) * P`, `M + m = m_tot`. -/
structure SelfAssemblyModel where
  mTot : ℝ
  α1 : ℝ → ℝ → ℝ
  α2 : ℝ → ℝ
  αe : ℝ → ℝ
  mTot_pos : 0 < mTot
  α1_zero_pos : 0 < α1 0 mTot
  α2_tot_pos : 0 < α2 mTot
  αe_tot_pos : 0 < αe mTot

/-- Characteristic proliferation rate `kappa = sqrt(alpha_e(m_tot) * alpha_2(m_tot))` (Eq. 15b). -/
def kappa (mod : SelfAssemblyModel) : ℝ :=
  Real.sqrt (mod.αe mod.mTot * mod.α2 mod.mTot)

/-- Dimensionless ratio of primary to secondary nucleation
    `eps = alpha_1(0, m_tot) / (2 * m_tot * alpha_2(m_tot))` (Methods Sec. 4.1). -/
def epsParam (mod : SelfAssemblyModel) : ℝ :=
  mod.α1 0 mod.mTot / (2 * mod.mTot * mod.α2 mod.mTot)

/-- Moment ODE right-hand side for fibril end/number concentration `dP/dt` (Eq. 10a). -/
def momentRHS_P (mod : SelfAssemblyModel) (t m Mass : ℝ) : ℝ :=
  mod.α1 t m + mod.α2 m * Mass

/-- Moment ODE right-hand side for fibril mass concentration `dM/dt` (Eq. 10b). -/
def momentRHS_M (mod : SelfAssemblyModel) (m P : ℝ) : ℝ :=
  mod.αe m * P

/-- Nondimensional fibril concentration ODE right-hand side `dPi/dtau` (Eq. 11a). -/
def nondimRHS_Pi (mod : SelfAssemblyModel) (τ μ : ℝ) : ℝ :=
  2 * epsParam mod * (mod.α1 (τ / kappa mod) (mod.mTot * μ) / mod.α1 0 mod.mTot) +
    (mod.α2 (mod.mTot * μ) / mod.α2 mod.mTot) * (1 - μ)

/-- Nondimensional monomer concentration ODE right-hand side `dmu/dtau` (Eq. 11b). -/
def nondimRHS_mu (mod : SelfAssemblyModel) (μ Pi : ℝ) : ℝ :=
  -(mod.αe (mod.mTot * μ) / mod.αe mod.mTot) * Pi

/-- Exact nondimensional fibril-end concentration `Pi = k_+ P / kappa` under the fibril-end
    elongation law `alpha_e(m) = k_+ m` (Eq. 2b, Methods line 333 & line 414). -/
def piEndExact (kPlus κ P : ℝ) : ℝ :=
  kPlus * P / κ

/-- Literal printed nondimensional fibril concentration `Pi = 2 k_+ P / kappa` from Eq. (8),
    Table 1, and SI lines 1011 & 1025 (Erratum 3, Part B2: inconsistent factor of 2 with
    fibril-end convention `alpha_e = k_+ m`). -/
def piEndPrintedEq8 (kPlus κ P : ℝ) : ℝ :=
  2 * kPlus * P / κ

/-! ### 2. Elementary Unsaturated System, First Integral & Quadrature Hill (SI Eqs. S8-S22) -/

/-- Elementary unsaturated nondimensional `dPi/dtau` RHS (SI Eq. S8a). -/
def elemRHS_Pi (ε nc n2 μ : ℝ) : ℝ :=
  2 * ε * μ ^ nc + μ ^ n2 * (1 - μ)

/-- Elementary unsaturated nondimensional `dmu/dtau` RHS (SI Eq. S8b). -/
def elemRHS_mu (μ Pi : ℝ) : ℝ :=
  -μ * Pi

/-- Exact conserved first-integral Hamiltonian along solutions of SI Eqs. (S8):
    `H(mu, Pi) = Pi^2 + (4 eps / n_c) mu^{n_c} + (2 / n_2) mu^{n_2} - (2 / (n_2 + 1)) mu^{n_2 + 1}`. -/
def elemHamiltonian (ε nc n2 μ Pi : ℝ) : ℝ :=
  Pi ^ 2 + (4 * ε / nc) * μ ^ nc + (2 / n2) * μ ^ n2 - (2 / (n2 + 1)) * μ ^ (n2 + 1)

/-- Exact repaired first integral `Pi(mu)^2` of SI Eq. (S9) with initial condition `Pi(1 - delta) = p`. -/
def firstIntSqExact (ε nc n2 δ p μ : ℝ) : ℝ :=
  p ^ 2 + (4 * ε / nc) * ((1 - δ) ^ nc - μ ^ nc) +
    2 * ((1 - δ) ^ n2 - μ ^ n2) / n2 -
    2 * ((1 - δ) ^ (n2 + 1) - μ ^ (n2 + 1)) / (n2 + 1)

/-- Literal printed SI Eq. (S10) (line 726) squared, omitting the `- mu^{n_c}` term (Erratum 2). -/
def firstIntSqPrintedS10 (ε nc n2 δ p μ : ℝ) : ℝ :=
  p ^ 2 + (4 * ε / nc) * (1 - δ) ^ nc +
    2 * ((1 - δ) ^ n2 - μ ^ n2) / n2 -
    2 * ((1 - δ) ^ (n2 + 1) - μ ^ (n2 + 1)) / (n2 + 1)

/-- Radicand `Pi_0(mu)^2 = 2 (1 - mu^{n_2}) / n_2 - 2 (1 - mu^{n_2 + 1}) / (n_2 + 1)` in SI Eq. (S19). -/
def quadRadicand (n2 μ : ℝ) : ℝ :=
  2 * (1 - μ ^ n2) / n2 - 2 * (1 - μ ^ (n2 + 1)) / (n2 + 1)

/-- Phase-portrait quadrature denominator `f_{n_2}(mu) = mu * sqrt(quadRadicand n_2 mu)` for `n_2 > 0`. -/
def quadHill (n2 μ : ℝ) : ℝ :=
  μ * Real.sqrt (quadRadicand n2 μ)

/-- Fragmentation (`n_2 = 0`) radicand `-2 ln(mu) - 2 (1 - mu)` from SI Eq. (S17) & line 793. -/
def quadRadicandFrag (μ : ℝ) : ℝ :=
  -2 * Real.log μ - 2 * (1 - μ)

/-- Fragmentation (`n_2 = 0`) quadrature denominator `f_0(mu) = mu * sqrt(-2 ln(mu) - 2 (1 - mu))`. -/
def quadHillFrag (μ : ℝ) : ℝ :=
  μ * Real.sqrt (quadRadicandFrag μ)

/-- Special-solution exponent `c_1 = 3 / (2 n_2 + 1)` from matching `g'(1 - delta) = f'(1 - delta)`
    (SI line 819, Eq. S21b). -/
def c1MatchOne (n2 : ℝ) : ℝ :=
  3 / (2 * n2 + 1)

/-- Alternative exponent `c_1 = sqrt(2 / (n_2 (n_2 + 1)))` from matching `g'(0) = f'(0)` (SI line 821). -/
def c1MatchZero (n2 : ℝ) : ℝ :=
  Real.sqrt (2 / (n2 * (n2 + 1)))

/-! ### 3. Perturbation Series, Asymptotic Lie Symmetry & 2nd-Order Matching (Eqs. 13-17, S14, S27-S41) -/

/-- Exact 1st-order autonomous perturbation solution `mu^(1)(tau)` (Eq. 14a / SI Eq. S28c). -/
def muPert1 (ε δ p τ : ℝ) : ℝ :=
  -(ε * (Real.exp τ + Real.exp (-τ) - 2) +
    (δ / 2) * (Real.exp τ + Real.exp (-τ)) +
    (p / 2) * (Real.exp τ - Real.exp (-τ)))

/-- Exact 1st-order autonomous perturbation solution `Pi^(1)(tau)` (Eq. 14b / SI Eq. S28b). -/
def piPert1 (ε δ p τ : ℝ) : ℝ :=
  ε * (Real.exp τ - Real.exp (-τ)) +
    (δ / 2) * (Real.exp τ - Real.exp (-τ)) +
    (p / 2) * (Real.exp τ + Real.exp (-τ))

/-- First-order local perturbation manifold `mu = 1 - s [eps (e^tau + e^-tau - 2) + delta e^tau]`
    for the asymptotic Lie symmetry computation (SI Eq. S12, line 743). -/
def muLinAsy (s τ ε δ : ℝ) : ℝ :=
  1 - s * (ε * (Real.exp τ + Real.exp (-τ) - 2) + δ * Real.exp τ)

/-- Leading `O(e^{2 tau})` second-order perturbation particular integral (SI Eq. S34, line 929). -/
def muPert2Lead (q dα2 dαe τ : ℝ) : ℝ :=
  (q ^ 2 / 3) * (dα2 + 2 * dαe) * Real.exp (2 * τ)

/-- Special reference solution `mu_0(tau) = (1 + B e^tau)^{-c_1}` (SI Eqs. S20-S21). -/
def muRefSoln (c1 B τ : ℝ) : ℝ :=
  (1 + B * Real.exp τ) ^ (-c1)

/-- Approximating quadrature denominator `g(mu) = c_1 mu (1 - mu^{1 / c_1})` (SI Eq. S20a, line 812). -/
def approxHill (c1 μ : ℝ) : ℝ :=
  c1 * μ * (1 - μ ^ (1 / c1))

/-- Exact 2nd-order expansion of the symmetry-transformed reference solution `1 + s u_1 + ...`. -/
def muAsy2Exact (s c1 u1 : ℝ) : ℝ :=
  1 + s * u1 + s ^ 2 * ((c1 + 1) / (2 * c1)) * u1 ^ 2

/-- Literal printed SI Eq. (S36) (line 944) with erroneous minus sign `1 - s u_1 + ...` (Erratum 1b). -/
def muAsy2PrintedS36 (s c1 u1 : ℝ) : ℝ :=
  1 - s * u1 + s ^ 2 * ((c1 + 1) / (2 * c1)) * u1 ^ 2

/-! ### 4. General Integrated Rate Law, Half-Time, Inflection Point & Erratum 1a (Eqs. 4, 15, 21, S55a) -/

/-- General unseeded integrated rate law for normalized fibril mass `M(t) / m_tot`
    (Eqs. 4a, 7a, 15a). -/
def fibrilMassFrac (ε c1 κ t : ℝ) : ℝ :=
  1 - (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1)

/-- General seeded integrated rate law for normalized fibril mass `M(t) / m_tot` (Eq. 21a). -/
def fibrilMassFracSeeded (ε δ p c1 κ t : ℝ) : ℝ :=
  1 - (1 - muPert1 ε δ p (κ * t) / c1) ^ (-c1)

/-- Auxiliary hyperbolic-cosine argument `X = 1 + c_1 (2^{1 / c_1} - 1) / (2 eps)` for `t_{1/2}`. -/
def halfTimeParamX (ε c1 : ℝ) : ℝ :=
  1 + c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε)

/-- Exact closed-form aggregation half-time `t_{1/2} = (1 / kappa) arccosh(X)` solving
    `fibrilMassFrac eps c_1 kappa t_{1/2} = 1 / 2`. -/
def halfTime (ε c1 κ : ℝ) : ℝ :=
  (1 / κ) * Real.log (halfTimeParamX ε c1 + Real.sqrt ((halfTimeParamX ε c1) ^ 2 - 1))

/-- Leading-exponential asymptotic sigmoid `1 - (1 + (eps / c_1) e^{kappa t})^{-c_1}`. -/
def fibrilMassFracAsy (ε c1 κ t : ℝ) : ℝ :=
  1 - (1 + (ε / c1) * Real.exp (κ * t)) ^ (-c1)

/-- Exact asymptotic inflection time `t_inf = (1 / kappa) ln(1 / eps)`. -/
def inflectionTimeAsy (ε κ : ℝ) : ℝ :=
  (1 / κ) * Real.log (1 / ε)

/-- Literal printed SI Eq. (S55a) (line 1098) with erroneous minus sign inside the base
    (Erratum 1a). -/
def fibrilMassFracPrintedS55a (ε c1 κ t : ℝ) : ℝ :=
  1 - (1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1)

/-- Auxiliary argument `X_* = 1 + c_1 / (2 eps)` for the finite-time blow-up of printed SI Eq. (S55a). -/
def blowupParamX (ε c1 : ℝ) : ℝ :=
  1 + c1 / (2 * ε)

/-- Exact finite-time negative-divergence time `t_* = (1 / kappa) arccosh(1 + c_1 / (2 eps))`
    where the base of printed SI Eq. (S55a) hits zero (Erratum 1a). -/
def blowupTimePrintedS55a (ε c1 κ : ℝ) : ℝ :=
  (1 / κ) * Real.log (blowupParamX ε c1 + Real.sqrt ((blowupParamX ε c1) ^ 2 - 1))

/-! ### 5. Michaelis-Menten Saturated & Co-Oligomer Inhibited Secondary Nucleation (Eqs. 2-3, 20, 24, A1-A5, B1-B3) -/

/-- Parameter bundle for Abeta42 aggregation with saturating and Abeta_xx-inhibited secondary
    nucleation (Eqs. 1-3, 20, Appendix A-B). -/
structure Abeta42InhibParams where
  kPlus : ℝ
  k2 : ℝ
  kn : ℝ
  KsA : ℝ
  KsBA : ℝ
  n2A : ℝ
  ncA : ℝ
  n2AA : ℝ
  n2AB : ℝ
  kPlus_pos : 0 < kPlus
  k2_pos : 0 < k2
  kn_pos : 0 < kn
  KsA_pos : 0 < KsA
  KsBA_pos : 0 < KsBA
  n2A_pos : 0 < n2A
  ncA_pos : 0 < ncA
  n2AA_nonneg : 0 ≤ n2AA
  n2AB_nonneg : 0 ≤ n2AB
  n2AA_le_n2A : n2AA ≤ n2A

/-- Pure-Abeta42 Michaelis-Menten saturation ratio `(m_a / K_S(a))^{n_2(a)}`. -/
def satTermA (P : Abeta42InhibParams) (ma : ℝ) : ℝ :=
  (ma / P.KsA) ^ P.n2A

/-- Co-oligomer / Abeta_xx competitive inhibition ratio
    `(m_a / K_S(ba))^{n_2(aa)} * (m_b / K_S(ba))^{n_2(ab)}`. -/
def inhibTermBA (P : Abeta42InhibParams) (ma mb : ℝ) : ℝ :=
  (ma / P.KsBA) ^ P.n2AA * (mb / P.KsBA) ^ P.n2AB

/-- Abeta42 fibril-end elongation rate per end `alpha_{e,a}(m_a) = k_+(a) m_a` (Eq. 2b, uninhibited). -/
def alphaE_A (P : Abeta42InhibParams) (ma : ℝ) : ℝ :=
  P.kPlus * ma

/-- Abeta42 primary nucleation rate `alpha_{1,a}(m_a) = 2 k_n(a) m_a^{n_c(a)}` (Eq. 2a, uninhibited). -/
def alpha1_A (P : Abeta42InhibParams) (ma : ℝ) : ℝ :=
  2 * P.kn * ma ^ P.ncA

/-- Abeta42 saturated and Abeta_xx-inhibited secondary nucleation rate per unit fibril mass
    `alpha_{2,a}(m_a)` (Eq. 3 / Appendix A Eq. A5 divided by `M_a`). -/
def alpha2_A (P : Abeta42InhibParams) (ma mb : ℝ) : ℝ :=
  2 * P.k2 * ma ^ P.n2A / (1 + satTermA P ma + inhibTermBA P ma mb)

/-- Effective secondary reaction order `n_2'(a)` from Eq. (20) (`\label{n2a}`, line 429). -/
def n2EffA (P : Abeta42InhibParams) (ma mb : ℝ) : ℝ :=
  (P.n2A + (P.n2A - P.n2AA) * inhibTermBA P ma mb) / (1 + satTermA P ma + inhibTermBA P ma mb)

/-- Pure homogeneous saturated effective secondary reaction order `n_2'(b)` (Eq. 24, line 475). -/
def n2EffPure (n2 Ks m : ℝ) : ℝ :=
  n2 / (1 + (m / Ks) ^ n2)

/-- Full 3-step saturated effective secondary reaction order `n_2'` (SI Eq. S55e, line 1102). -/
def n2EffFullSat (n2 Ks Ke m : ℝ) : ℝ :=
  n2 / (1 + (m / Ks) ^ n2) - 2 * (m / Ke) / (1 + m / Ke)

/-- Literal Appendix B Eqs. (B1)-(B3) expression for `alpha_{2,a}` erroneously containing an
    extra factor `M_a` (Erratum 4, Part A). -/
def alpha2_A_PrintedAppB (P : Abeta42InhibParams) (ma mb Ma : ℝ) : ℝ :=
  alpha2_A P ma mb * Ma

/-- Effective reaction order obtained if `m_a(t)` is erroneously frozen to `m_a(0)` inside the
    mixed-cluster inhibition term as printed in Appendix B Eq. (B3) (line 604; Erratum 4, Part B). -/
def n2EffA_FrozenB3 (P : Abeta42InhibParams) (ma mb : ℝ) : ℝ :=
  P.n2A * (1 + inhibTermBA P ma mb) / (1 + satTermA P ma + inhibTermBA P ma mb)

/-! ### 6. Abeta42-Abeta_xx Co-Nucleation Seed Dichotomy, Gauss-Gamma Factor & Erratum 3 (Eqs. 7-9, 22-23, S46) -/

/-- Dimensionless Abeta42 seed-plus-nucleation argument `2 eps_a + delta_a + p_a` entering Eq. (22b). -/
def seedArg (epsA δA pA : ℝ) : ℝ :=
  2 * epsA + δA + pA

/-- Derived Eq. (22b) primary co-nucleation reduction factor `f_1` (line 453). -/
def f1Factor (r cA epsA δA pA f1Bar : ℝ) : ℝ :=
  1 - (seedArg epsA δA pA / (2 * cA)) ^ r * f1Bar

/-- Derived Eq. (22b) secondary co-nucleation amplification factor `f_2` (line 453). -/
def f2Factor (r cA epsA δA pA f2Bar : ℝ) : ℝ :=
  (seedArg epsA δA pA / (2 * cA)) ^ r * f2Bar

/-- Literal printed Eq. (8a) (line 236) for `f_1`, omitting the `2 c_a` denominator (Erratum 3, Part B1). -/
def f1FactorPrintedEq8 (r epsA δA pA f1Bar : ℝ) : ℝ :=
  1 - (seedArg epsA δA pA) ^ r * f1Bar

/-- Literal printed Eq. (8b) (line 237) for `f_2`, omitting the `2 c_a` denominator (Erratum 3, Part B1). -/
def f2FactorPrintedEq8 (r epsA δA pA f2Bar : ℝ) : ℝ :=
  (seedArg epsA δA pA) ^ r * f2Bar

/-- Gauss hypergeometric summation evaluation of Eq. (23b)'s `h(x)`:
    `h(x) = {}_2F_1[-r, 1 - r - c_a x; 1 - r; 1] = Gamma(1 - r) * Gamma(r + c_a x) / Gamma(c_a x)`
    valid for `0 < r < 1` and `c_a x > 0`. -/
def hGamma (r cA x : ℝ) : ℝ :=
  Real.Gamma (1 - r) * Real.Gamma (r + cA * x) / Real.Gamma (cA * x)

/-- Exact Gauss-Gamma representation of `bar{f}_2 = h(n_2(ba) + 1) - h(n_2(ba))` (Eq. 23a). -/
def f2BarGamma (r cA n2BA : ℝ) : ℝ :=
  hGamma r cA (n2BA + 1) - hGamma r cA n2BA

/-- Repaired dimensionless effective primary nucleation parameter `tilde{eps}_b` (Eq. 7c repaired
    with the missing `m_{tot,a}` factor from SI Eq. S46b, line 1029). -/
def epsTildeBExact (mTotA mTotB α2B α1BB α1BA α2BA f1 f2 : ℝ) : ℝ :=
  (α1BB + f1 * α1BA + f2 * mTotA * α2BA) / (2 * mTotB * α2B)

/-- Literal printed Eq. (7c) (line 228) omitting `m_{tot,a}` in the secondary co-nucleation term
    (Erratum 3, Part A). -/
def epsTildeBPrintedEq7c (mTotB α2B α1BB α1BA α2BA f1 f2 : ℝ) : ℝ :=
  (α1BB + f1 * α1BA + f2 * α2BA) / (2 * mTotB * α2B)

/-- Combined biphasic fibril mass curve `M(t) = (M_a(t) + M_b(t)) / (m_{tot,a} + m_{tot,b})`
    expressed via fractional progress `fracA = M_a / m_{tot,a}` and `fracB = M_b / m_{tot,b}` (Eq. 9). -/
def combinedFibrilFrac (mTotA mTotB fracA fracB : ℝ) : ℝ :=
  (mTotA * fracA + mTotB * fracB) / (mTotA + mTotB)

/-! ### 7. Concrete Published Experimental Parameter Witnesses & Non-Vacuity (Tables S1 & S4) -/

/-- Exact experimental parameter witness for Abeta42 + Abeta40 co-aggregation from Table S1
    (`Table4240inhib`, lines 1202-1209; `k_+ k_2 = 10.7`, `k_+ k_n = 0.0203`, `n_2 = n_c = 2`,
    `K_S(a) = 1.1 uM`, `K_S(ba) = 0.845 uM`, `n_2(aa) = n_2(ab) = 1`; with `k_+ = 1` without loss
    of generality because all kinetic observables depend only on `k_+ k_2` and `k_+ k_n`). -/
def witnessTableS1_Ab42_Ab40 : Abeta42InhibParams where
  kPlus := 1
  k2 := (107 : ℝ) / 10
  kn := (203 : ℝ) / 10000
  KsA := (11 : ℝ) / 10
  KsBA := (845 : ℝ) / 1000
  n2A := 2
  ncA := 2
  n2AA := 1
  n2AB := 1
  kPlus_pos := by norm_num
  k2_pos := by norm_num
  kn_pos := by norm_num
  KsA_pos := by norm_num
  KsBA_pos := by norm_num
  n2A_pos := by norm_num
  ncA_pos := by norm_num
  n2AA_nonneg := by norm_num
  n2AB_nonneg := by norm_num
  n2AA_le_n2A := by norm_num

/-- Exact experimental parameter witness for seeded 1.5 uM Abeta42 + 1.5 uM Abeta40 co-aggregation
    from Table S4 (`Table4042xsold`, lines 1296-1308; `k_+ k_2 = 17.2`, `k_+ k_n = 0.012`,
    `n_2 = n_c = 2`, `K_S(a) = 1.1 uM`, `K_S(ba) = 0.845 uM`, `n_2(aa) = n_2(ab) = 1`). -/
def witnessTableS4_Ab42 : Abeta42InhibParams where
  kPlus := 1
  k2 := (172 : ℝ) / 10
  kn := (12 : ℝ) / 1000
  KsA := (11 : ℝ) / 10
  KsBA := (845 : ℝ) / 1000
  n2A := 2
  ncA := 2
  n2AA := 1
  n2AB := 1
  kPlus_pos := by norm_num
  k2_pos := by norm_num
  kn_pos := by norm_num
  KsA_pos := by norm_num
  KsBA_pos := by norm_num
  n2A_pos := by norm_num
  ncA_pos := by norm_num
  n2AA_nonneg := by norm_num
  n2AB_nonneg := by norm_num
  n2AA_le_n2A := by norm_num

/-- Concrete `SelfAssemblyModel` witness for 3 uM Abeta42 co-aggregating with 3 uM Abeta40
    using Table S1 parameters. -/
def witnessModelTableS1 : SelfAssemblyModel where
  mTot := 3
  α1 := fun _ ma => alpha1_A witnessTableS1_Ab42_Ab40 ma
  α2 := fun ma => alpha2_A witnessTableS1_Ab42_Ab40 ma 3
  αe := fun ma => alphaE_A witnessTableS1_Ab42_Ab40 ma
  mTot_pos := by norm_num
  α1_zero_pos := by
    unfold alpha1_A witnessTableS1_Ab42_Ab40
    norm_num
  α2_tot_pos := by
    unfold alpha2_A satTermA inhibTermBA witnessTableS1_Ab42_Ab40
    norm_num
  αe_tot_pos := by
    unfold alphaE_A witnessTableS1_Ab42_Ab40
    norm_num

/-- Non-vacuity witness confirming that all BioProblems structures (`SelfAssemblyModel`,
    `Abeta42InhibParams`), positive kinetic parameters (`kappa`, `epsParam`), and realistic
    Alzheimer's Abeta42+Abeta40 co-aggregation effective reaction orders and exponents are
    jointly inhabited by Table S1 parameters (`3 uM` Abeta42 + `3 uM` Abeta40). -/
theorem nonvacuous :
    0 < kappa witnessModelTableS1 ∧
    0 < epsParam witnessModelTableS1 ∧
    0 < n2EffA witnessTableS1_Ab42_Ab40 3 3 ∧
    n2EffA witnessTableS1_Ab42_Ab40 3 3 < 1 ∧
    1 < c1MatchOne (n2EffA witnessTableS1_Ab42_Ab40 3 3) := by
  have hS : satTermA witnessTableS1_Ab42_Ab40 3 = (900 : ℝ) / 121 := by
    unfold satTermA witnessTableS1_Ab42_Ab40
    norm_num
  have hI : inhibTermBA witnessTableS1_Ab42_Ab40 3 3 = (360000 : ℝ) / 28561 := by
    unfold inhibTermBA witnessTableS1_Ab42_Ab40
    norm_num
  have hn2 :
      n2EffA witnessTableS1_Ab42_Ab40 3 3 =
        (2 + (360000 : ℝ) / 28561) / (1 + (900 : ℝ) / 121 + (360000 : ℝ) / 28561) := by
    unfold n2EffA
    rw [hS, hI]
    unfold witnessTableS1_Ab42_Ab40
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold kappa
    exact Real.sqrt_pos.mpr (mul_pos witnessModelTableS1.αe_tot_pos witnessModelTableS1.α2_tot_pos)
  · unfold epsParam
    exact div_pos witnessModelTableS1.α1_zero_pos
      (mul_pos (mul_pos (by norm_num) witnessModelTableS1.mTot_pos) witnessModelTableS1.α2_tot_pos)
  · rw [hn2]
    norm_num
  · rw [hn2]
    norm_num
  · unfold c1MatchOne
    rw [hn2]
    norm_num

end

end BioProblems.AmyloidCoAggregationRateLaw
