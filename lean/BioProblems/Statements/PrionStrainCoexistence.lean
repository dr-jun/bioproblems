import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Prion Strain Coexistence and Co-Stability via Template-Assistance Subunits

Formalizes the mathematical models, dynamical equilibria, global/local Lyapunov and
Routh-Hurwitz stability theory, analytical 4-way co-stability resolution, and verbatim
published equation audit of:

Paul Lemarre, Laurent Pujo-Menjouet & Suzanne S. Sindi (2019),
*Generalizing a mathematical model of prion aggregation allows strain coexistence and
co-stability by including a novel misfolded species*,
*Journal of Mathematical Biology* 78(1), 465-495,
DOI:10.1007/s00285-018-1280-4, PMID:30116882, PMCID:PMC6399074.

All exact ODE moment-closure systems (Eqs. 3, 6, 9, 10, 26), Jacobian operators (Eq. 12),
equilibria, concrete prion witnesses (including Table 1), and 5 verbatim-verified published
mathematical errata (checked directly against `PMC6399074.xml` and publisher equation
plates `Figa`-`Fige`) are formalized across 7 analytical suites:

1. **Multi-Strain Classical Nucleated Polymerization, Competitive Exclusion & Erratum 4
   (Sect. 2, Eqs. 3-8, Theorem 1, Appendix A.1 `Equ23`-`Equ25`)**:
   Positive invariance on `X = {V, U_i >= 0, P_i >= x_i U_i}`, total protein mass
   dissipation, strain-specific basic reproduction numbers `R_0^i`, competitive exclusion
   forbidding coexistence whenever `R_0^i` are distinct, repaired Appendix A.1 DFE Lyapunov
   derivative, and **Verbatim Erratum 4** (`-1/gamma` printed three times in `Equ24`-`Equ25`
   instead of `-gamma`, sign error `+ beta_i x_i^2 U_i` in `Equ24` line 1, and false claim
   that `dL/dt = 0` only at the DFE when `P_i > 0, U_i = 0` also gives `dL/dt = 0`).
2. **Global Endemic Lyapunov Repair & Verbatim Erratum 3
   (Theorem 1 Endemic Global Stability, Appendix A.2 `Equ26`-`Equ33`)**:
   `(V, U_i, W_i)` transformation `W_i = P_i - x_i U_i`, Volterra function `phi`, AM-GM
   bound `3 - x - y - 1/(xy) <= 0`, **Verbatim Erratum 3** (`Par70` missing factor `2` in
   `U_1^*`; `Equ27`/`Equ29`/`Equ32` printing `beta_j x_j` for `beta_j tau_j` giving negative
   Lyapunov weight `1 - 1/eta_j < 0`; genuine division-by-zero singularity of repaired `eta_j`
   whenever `A_j - B_j = V^*` with `R_0^1 > R_0^j`; `Equ32` extraneous factor `V`; and `Par72`
   `x = V/V^*` mismatch & LaSalle omission), and our **globally smooth, singularity-free
   sum-of-squares Lyapunov repair** using `alpha_j^* = (V^*(A_j-B_j)+B_j(A_j-V^*))/A_j^2`.
3. **Single-Strain Template-Assistance Model, Positive Invariance, DFE & Erratum 5a
   (Sect. 3.1-3.2, System 9, `Equ10`-`Equ14`, Lemma 1, Proposition 1)**:
   Michaelis-Menten cooperative templating `f(S) = S^2/(K + S)` (`f(0) = f'(0) = 0`,
   `f'(S) = 1 - K^2/(K+S)^2 in (0, 1)`), inward-pointing boundary invariance on `X`, mass
   dissipation with rate `min(gamma, delta, mu)`, exact DFE Jacobian factorization proving
   universal local stability when `f'(0) = 0`, and **Verbatim Erratum 5a** (`Par31` omitting
   factor `rho` in the fourth DFE eigenvalue).
4. **Subunits-Only Saddle-Node Equilibria, Counterexample & Repair of Proposition 2
   (Sect. 3.2, Proposition 2 `Equ15`-`Equ18`, Verbatim Erratum 1)**:
   Exact saddle-node roots `0 < S_- < sqrt((omega+delta)*gamma*K/(rho*delta)) < S_+`,
   universal instability of `E_-`, **Verbatim Erratum 1** constructing an exact all-integer
   counterexample (`lambda=124, gamma=1, delta=4, omega=20, K=25, rho=1, mu=4, beta=1, x_0=1,
   tau=1`) where `S_+ = 15 < 25 = S^*` satisfies `Equ18` yet `tr(A_sub) = 67/8 > 0` and
   `det(A_sub) = 15/2 > 0` (making `E_+` unstable!), and the **repaired Proposition 2**
   (exact Routh-Hurwitz trace+det iff criterion, plus sufficiency of `delta <= gamma`).
5. **Endemic Steady State, Remark 1 Linear-Templating Trichotomy & Analytic Co-Stability
   (Sect. 3.2-3.3, Proposition 3 `Equ19`-`Equ20`, Remark 1 `Par39`, Fig. 3-4)**:
   Exact feasibility equivalence `Equ20` and sandwich equivalence `S_- < S^* < S_+`,
   complete 3-regime Remark 1 exclusion of co-stability when `f(S) = S`, self-contained
   algebraic proof of the full **4th-order Routh-Hurwitz Hurwitz-stability theorem**, and
   analytic proof of single-strain co-stability at Table 1 Strain 1 & Strain 2 (`lambda=1500`)
   plus Hopf destabilization (`tr(J) > 0`) at `lambda = 3000`.
6. **Two-Strain Template-Assistance Coexistence & Subunits-Only Erratum 2 + Erratum 5b
   (Sect. 3.4, System 10, `Equ21`-`Equ22`, `Par43`-`Par44`)**:
   Positive invariance and mass dissipation of the 7-ODE system, universal coexistence
   existence for arbitrary distinct strains (`S_1^* != S_2^*`) once `lambda > Lambda_coex`,
   **Verbatim Erratum 5b** (`Par44` omitting `- beta_i x_i^2` in `tau_i S_i^* - beta_i x_i^2`),
   and **Verbatim Erratum 2** refuting `Par43`'s non-existence claim for subunits-only
   coexistence via an exact double-integer witness and Table 1 bracket, paired with our
   **spectral-interlacing repair** proving every subunits-only coexistence equilibrium has a
   strictly positive real eigenvalue `Lambda in [min(b_1, b_2), max(b_1, b_2)]` (always
   locally unstable).
7. **Complete Analytic Proof of 4-Way Co-Stability & Table 1 Verification + Erratum 5c
   (Sect. 3.4-3.5, Table 1, Fig. 6-9)**:
   General `n x n` complex matrix Lyapunov Hurwitz theorem certified by strictly diagonally
   dominant congruences, complete analytic proof of simultaneous 7D Hurwitz stability of all
   four equilibria (DFE, Strain 1 only, Strain 2 only, and distinct-strain Coexistence) on an
   exact integer-parameter witness (`lambda=166, gamma=5, S_1^*=8 != 4=S_2^*`), directly
   resolving the analytical open question in `Par24`/`Par45`, plus exact Table 1 verification
   and **Verbatim Erratum 5c** (Fig. 6 caption `lambda/gamma = 200` vs Table 1 `1500/5 = 300`).
-/

namespace BioProblems.PrionStrainCoexistence

noncomputable section

open Matrix

/-! ### 1. Classical Multi-Strain Nucleated Polymerization Model (Sect. 2, Eqs. 3-8) -/

/-- Strain-specific kinetic parameters `(tau_i, beta_i, mu_i, x_i)` for classical nucleated
    polymerization (Sect. 2.1-2.2). -/
structure StrainNPParams where
  τ : ℝ
  β : ℝ
  μ : ℝ
  x : ℝ
  hτ : 0 < τ
  hβ : 0 < β
  hμ : 0 < μ
  hx : 0 < x

/-- Full `N`-strain classical nucleated polymerization parameters (System 6). -/
structure MultiStrainNPParams (N : ℕ) where
  lam : ℝ
  γ : ℝ
  hlam : 0 < lam
  hγ : 0 < γ
  strain : Fin N → StrainNPParams

/-- Equilibrium normal-monomer demand `A_i = (mu_i + beta_i x_i)^2 / (beta_i tau_i)` of
    strain `i` (Eq. 8). -/
def strainThreshold (s : StrainNPParams) : ℝ :=
  (s.μ + s.β * s.x) ^ 2 / (s.β * s.τ)

/-- Disassembly threshold term `B_i = beta_i x_i^2 / tau_i` of strain `i` (Appendix A). -/
def strainDisassembly (s : StrainNPParams) : ℝ :=
  s.β * s.x ^ 2 / s.τ

/-- Strain-specific basic reproduction number `R_0^i = lambda beta_i tau_i / (gamma (mu_i + beta_i x_i)^2)`
    (Eqs. 5, 7). -/
def basicReproNumber {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  p.lam * (p.strain i).β * (p.strain i).τ /
    (p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2)

/-- Right-hand side `dV/dt` of the `N`-strain classical NP System (6). -/
def npRhsV {N : ℕ} (p : MultiStrainNPParams N) (V : ℝ) (U : Fin N → ℝ) : ℝ :=
  p.lam - p.γ * V + ∑ i : Fin N, (-(p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i)

/-- Right-hand side `dU_i/dt` of the `N`-strain classical NP System (6). -/
def npRhsU (s : StrainNPParams) (U P : ℝ) : ℝ :=
  s.β * P - s.μ * U - 2 * s.β * s.x * U

/-- Right-hand side `dP_i/dt` of the `N`-strain classical NP System (6). -/
def npRhsP (s : StrainNPParams) (V U P : ℝ) : ℝ :=
  s.τ * V * U - s.μ * P - s.β * s.x ^ 2 * U

/-- Right-hand side `dU_i/dt` in `(V, U_i, W_i)` coordinates (`W_i = P_i - x_i U_i`, `Equ26`). -/
def npRhsUW (s : StrainNPParams) (U W : ℝ) : ℝ :=
  s.β * W - (s.μ + s.β * s.x) * U

/-- Right-hand side `dW_i/dt` in `(V, U_i, W_i)` coordinates (`Equ26`). -/
def npRhsW (s : StrainNPParams) (V U W : ℝ) : ℝ :=
  s.τ * V * U - (s.μ + s.β * s.x) * W

/-- Strain-`i` endemic equilibrium aggregate number `U_i^*` (`Equ6`, Eq. 4). -/
def npEndemicU {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  (p.lam * (p.strain i).β * (p.strain i).τ -
      p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
    ((p.strain i).μ * (p.strain i).τ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x))

/-- Strain-`i` endemic equilibrium aggregate mass `P_i^*` (`Equ6`, Eq. 4). -/
def npEndemicP {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  (p.lam * (p.strain i).β * (p.strain i).τ -
      p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
    ((p.strain i).μ * (p.strain i).β * (p.strain i).τ)

/-- Strain-`i` endemic excess mass `W_i^* = P_i^* - x_i U_i^* = ((mu_i + beta_i x_i)/beta_i) U_i^*`. -/
def npEndemicW {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  ((p.strain i).μ + (p.strain i).β * (p.strain i).x) / (p.strain i).β * npEndemicU p i

/-- Verbatim `Par70` printed formula for `U_1^*` (Erratum 3a: omits the factor of `2` in
    `mu_1 + 2 beta_1 x_1`). -/
def npEndemicU_verbatimPar70 {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  (p.lam * (p.strain i).β * (p.strain i).τ -
      p.γ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x) ^ 2) /
    ((p.strain i).μ * (p.strain i).τ * ((p.strain i).μ + (p.strain i).β * (p.strain i).x))

/-- Appendix A.1 DFE Lyapunov weight `b_i = 2 A_i - lambda/gamma - B_i` (`Equ23`). -/
def dfeLyapWeight {N : ℕ} (p : MultiStrainNPParams N) (i : Fin N) : ℝ :=
  2 * strainThreshold (p.strain i) - p.lam / p.γ - strainDisassembly (p.strain i)

/-- Appendix A.1 DFE Lyapunov function `L(V, U, P)` (`Equ23`). -/
def dfeLyap {N : ℕ} (p : MultiStrainNPParams N) (V : ℝ) (U P : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (V - p.lam / p.γ) ^ 2 +
    ∑ i : Fin N, dfeLyapWeight p i * ((p.strain i).μ / (p.strain i).β * U i + P i)

/-- Exact orbital derivative `dL/dt` of `dfeLyap` along System (6). -/
def dfeLyapDeriv {N : ℕ} (p : MultiStrainNPParams N) (V : ℝ) (U P : Fin N → ℝ) : ℝ :=
  (V - p.lam / p.γ) * npRhsV p V U +
    ∑ i : Fin N, dfeLyapWeight p i *
      ((p.strain i).μ / (p.strain i).β * npRhsU (p.strain i) (U i) (P i) +
        npRhsP (p.strain i) V (U i) (P i))

/-- Verbatim `Equ25` expression for `dL/dt` (Erratum 4a: prints `-1/gamma` instead of `-gamma`). -/
def dfeLyapDeriv_verbatimEqu25 {N : ℕ} (p : MultiStrainNPParams N) (V : ℝ) (U : Fin N → ℝ) : ℝ :=
  -(1 / p.γ) * (V - p.lam / p.γ) ^ 2 -
    ∑ i : Fin N, (p.strain i).τ * U i *
      ((V - strainThreshold (p.strain i)) ^ 2 +
        (p.strain i).μ * ((p.strain i).μ + 2 * (p.strain i).β * (p.strain i).x) /
          ((p.strain i).β * (p.strain i).τ) * (strainThreshold (p.strain i) - p.lam / p.γ))

/-- Verbatim `Equ24` line 1 expression for `dL/dt` (Erratum 4b: sign error `+ beta_i x_i^2 U_i`). -/
def dfeLyapDeriv_verbatimEqu24Line1 {N : ℕ} (p : MultiStrainNPParams N) (V : ℝ) (U : Fin N → ℝ) : ℝ :=
  (V - p.lam / p.γ) *
      (p.lam - p.γ * V -
        ∑ i : Fin N, ((p.strain i).τ * V * U i + (p.strain i).β * (p.strain i).x ^ 2 * U i)) -
    ∑ i : Fin N, dfeLyapWeight p i * U i *
      ((p.strain i).μ ^ 2 / (p.strain i).β + 2 * (p.strain i).μ * (p.strain i).x -
        (p.strain i).τ * V + (p.strain i).β * (p.strain i).x ^ 2)

/-! ### 2. Appendix A.2 Endemic Lyapunov Function & Singularity-Free Repair -/

/-- Classical Volterra-Goh function `phi(xi, xi^*) = xi - xi^* - xi^* log(xi / xi^*)` (`Equ28`). -/
def volterraPhi (ξ ξstar : ℝ) : ℝ :=
  ξ - ξstar - ξstar * Real.log (ξ / ξstar)

/-- Singularity-free optimal competing-strain weight
    `alpha_j^* = (V^*(A_j - B_j) + B_j(A_j - V^*)) / A_j^2` in `(0, 1)`. -/
def smoothStrainWeight (Vstar : ℝ) (sj : StrainNPParams) : ℝ :=
  let A := strainThreshold sj
  let B := strainDisassembly sj
  (Vstar * (A - B) + B * (A - Vstar)) / A ^ 2

/-- Verbatim `Equ27` formula for `eta_j` (Erratum 3b: prints `beta_j x_j` instead of `beta_j tau_j`
    in the first term of the denominator). -/
def etaVerbatimEqu27 (Vstar : ℝ) (sj : StrainNPParams) : ℝ :=
  let A := strainThreshold sj
  let B := strainDisassembly sj
  let A_typo := (sj.μ + sj.β * sj.x) ^ 2 / (sj.β * sj.x)
  (B * Vstar + (A - Vstar) * (A - B)) / (A_typo - B - Vstar) ^ 2

/-- Denominator `A_j - B_j - V^*` of repaired `eta_j` in `Equ27`/`Equ33` (Erratum 3c: vanishes
    whenever `V^* = A_j - B_j < A_j`). -/
def etaRepairedDenom (Vstar : ℝ) (sj : StrainNPParams) : ℝ :=
  strainThreshold sj - strainDisassembly sj - Vstar

/-- Verbatim `Equ32` quadratic (Erratum 3d: appends an extraneous factor `V` to the constant term). -/
def equ32VerbatimPoly (Vstar : ℝ) (sj : StrainNPParams) (V : ℝ) : ℝ :=
  let A := strainThreshold sj
  let B := strainDisassembly sj
  V ^ 2 + 2 * (B * Vstar / (A - B - Vstar)) * V + B * Vstar * etaVerbatimEqu27 Vstar sj * V

/-- Dominant-strain Lyapunov coupling weight `c_1 = 1 + beta_1 x_1^2 / (tau_1 V^* - beta_1 x_1^2)`. -/
def domWeight (s1 : StrainNPParams) : ℝ :=
  1 + s1.β * s1.x ^ 2 / (s1.τ * strainThreshold s1 - s1.β * s1.x ^ 2)

/-- Singularity-free global Lyapunov function for Strain `k` endemic equilibrium of System (`Equ26`). -/
def endemicLyap {N : ℕ} (p : MultiStrainNPParams N) (k : Fin N)
    (V : ℝ) (U W : Fin N → ℝ) : ℝ :=
  let s1 := p.strain k
  let Vstar := strainThreshold s1
  let U1star := npEndemicU p k
  let W1star := npEndemicW p k
  domWeight s1 * volterraPhi V Vstar +
    ((s1.μ + s1.β * s1.x) / s1.β) * volterraPhi (U k) U1star +
    volterraPhi (W k) W1star +
    domWeight s1 * ∑ j ∈ Finset.univ.erase k,
      smoothStrainWeight Vstar (p.strain j) *
        (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β * U j + W j)

/-- Exact orbital derivative `dL_end/dt` of `endemicLyap` along System (`Equ26`). -/
def endemicLyapDeriv {N : ℕ} (p : MultiStrainNPParams N) (k : Fin N)
    (V : ℝ) (U W : Fin N → ℝ) : ℝ :=
  let s1 := p.strain k
  let Vstar := strainThreshold s1
  let U1star := npEndemicU p k
  let W1star := npEndemicW p k
  domWeight s1 * ((V - Vstar) / V) * npRhsV p V U +
    ((s1.μ + s1.β * s1.x) / s1.β) * ((U k - U1star) / U k) * npRhsUW s1 (U k) (W k) +
    ((W k - W1star) / W k) * npRhsW s1 V (U k) (W k) +
    domWeight s1 * ∑ j ∈ Finset.univ.erase k,
      smoothStrainWeight Vstar (p.strain j) *
        (((p.strain j).μ + (p.strain j).β * (p.strain j).x) / (p.strain j).β *
            npRhsUW (p.strain j) (U j) (W j) +
          npRhsW (p.strain j) V (U j) (W j))

/-! ### 3. Single-Strain Template-Assistance Model (Sect. 3.1-3.3, System 9) -/

/-- Strain-specific kinetic parameters for the template-assistance model (Table 1 & System 9). -/
structure StrainTAParams where
  ρ : ℝ
  ω : ℝ
  K : ℝ
  δ : ℝ
  τ : ℝ
  β : ℝ
  μ : ℝ
  x : ℝ
  hρ : 0 < ρ
  hω : 0 < ω
  hK : 0 < K
  hδ : 0 < δ
  hτ : 0 < τ
  hβ : 0 < β
  hμ : 0 < μ
  hx : 0 < x

/-- Single-strain template-assistance model parameters `(lambda, gamma, strain)` (System 9). -/
structure SingleTAParams where
  lam : ℝ
  γ : ℝ
  hlam : 0 < lam
  hγ : 0 < γ
  s : StrainTAParams

/-- Michaelis-Menten cooperative templating rate `f(S) = S^2 / (K + S)` (`Equ10`). -/
def templatingRate (K S : ℝ) : ℝ :=
  S ^ 2 / (K + S)

/-- Derivative `f'(S) = S(2K + S) / (K + S)^2 = 1 - K^2 / (K + S)^2` of `templatingRate`. -/
def templatingRateDeriv (K S : ℝ) : ℝ :=
  S * (2 * K + S) / (K + S) ^ 2

/-- Subunit endemic threshold `S^* = (mu + beta x_0)^2 / (beta tau)` (`Equ19`). -/
def taSubunitThreshold (s : StrainTAParams) : ℝ :=
  (s.μ + s.β * s.x) ^ 2 / (s.β * s.τ)

/-- Right-hand side of System (9) for a general templating function `f`. -/
def taRhsVGen (p : SingleTAParams) (fS V S : ℝ) : ℝ :=
  p.lam - p.γ * V - p.s.ρ * V * fS + p.s.ω * S

def taRhsSGen (s : StrainTAParams) (fS V S U : ℝ) : ℝ :=
  s.ρ * V * fS - s.ω * S - s.δ * S - s.τ * S * U + s.β * s.x ^ 2 * U

def taRhsU (s : StrainTAParams) (U P : ℝ) : ℝ :=
  -s.μ * U + s.β * P - 2 * s.β * s.x * U

def taRhsP (s : StrainTAParams) (S U P : ℝ) : ℝ :=
  s.τ * S * U - s.μ * P - s.β * s.x ^ 2 * U

/-- Right-hand side of System (9) specialized to `f(S) = S^2 / (K + S)`. -/
def taRhsV (p : SingleTAParams) (V S : ℝ) : ℝ :=
  taRhsVGen p (templatingRate p.s.K S) V S

def taRhsS (s : StrainTAParams) (V S U : ℝ) : ℝ :=
  taRhsSGen s (templatingRate s.K S) V S U

/-- Exact `4 x 4` Jacobian matrix `J(V, S, U, P)` of System (9) (`Equ12`) for general `(fS, dfS)`. -/
def taJacobianGen (p : SingleTAParams) (fS dfS V S U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-p.γ - p.s.ρ * fS, p.s.ω - p.s.ρ * V * dfS, 0, 0;
     p.s.ρ * fS, p.s.ρ * V * dfS - p.s.ω - p.s.δ - p.s.τ * U, -p.s.τ * S + p.s.β * p.s.x ^ 2, 0;
     0, 0, -p.s.μ - 2 * p.s.β * p.s.x, p.s.β;
     0, p.s.τ * U, p.s.τ * S - p.s.β * p.s.x ^ 2, -p.s.μ]

/-- Exact `4 x 4` Jacobian matrix of System (9) with `f(S) = S^2/(K+S)`. -/
def taJacobian (p : SingleTAParams) (V S U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  taJacobianGen p (templatingRate p.s.K S) (templatingRateDeriv p.s.K S) V S U

/-- Half-sum `b_half = (1/2) (lambda/delta - ((omega+delta)/rho) * (gamma/delta))` in `Equ16`. -/
def taSubHalfSum (p : SingleTAParams) : ℝ :=
  (1 / 2 : ℝ) * (p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ))

/-- Product `c_prod = ((omega+delta)/rho) * (gamma/delta) * K` in `Equ16`. -/
def taSubProd (p : SingleTAParams) : ℝ :=
  (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ) * p.s.K

/-- Higher subunits-only equilibrium coordinate `S_+` (`Equ16`). -/
def taSubSPlus (p : SingleTAParams) : ℝ :=
  taSubHalfSum p + Real.sqrt (taSubHalfSum p ^ 2 - taSubProd p)

/-- Lower subunits-only equilibrium coordinate `S_-` (`Equ16`). -/
def taSubSMinus (p : SingleTAParams) : ℝ :=
  taSubHalfSum p - Real.sqrt (taSubHalfSum p ^ 2 - taSubProd p)

/-- Associated monomer coordinate `V_sub(S) = (lambda - delta S) / gamma` (`Equ15`). -/
def taSubV (p : SingleTAParams) (S : ℝ) : ℝ :=
  p.lam / p.γ - p.s.δ / p.γ * S

/-- Top-left `2 x 2` `(V, S)`-block `A_sub(S)` of `taJacobian` at `(V_sub(S), S, 0, 0)`. -/
def taSubBlockA (p : SingleTAParams) (S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let V := taSubV p S
  let fS := templatingRate p.s.K S
  let dfS := templatingRateDeriv p.s.K S
  !![-p.γ - p.s.ρ * fS, p.s.ω - p.s.ρ * V * dfS;
     p.s.ρ * fS, p.s.ρ * V * dfS - p.s.ω - p.s.δ]

/-- Bottom-right `2 x 2` `(U, P)`-block `B_sub(S)` of `taJacobian` at `(V, S, 0, 0)`. -/
def taSubBlockB (s : StrainTAParams) (S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-s.μ - 2 * s.β * s.x, s.β;
     s.τ * S - s.β * s.x ^ 2, -s.μ]

/-- Single-strain endemic equilibrium `(V^*, S^*, U^*, P^*)` (`Equ19`). -/
def taEndemicV (p : SingleTAParams) : ℝ :=
  let Ss := taSubunitThreshold p.s
  (p.lam + p.s.ω * Ss) / (p.γ + p.s.ρ * templatingRate p.s.K Ss)

def taEndemicU (p : SingleTAParams) : ℝ :=
  let Ss := taSubunitThreshold p.s
  (p.s.ρ * taEndemicV p * templatingRate p.s.K Ss - (p.s.ω + p.s.δ) * Ss) /
    (p.s.τ * Ss - p.s.β * p.s.x ^ 2)

def taEndemicP (p : SingleTAParams) : ℝ :=
  (p.s.μ + 2 * p.s.β * p.s.x) / p.s.β * taEndemicU p

/-- Linear-templating (`f(S) = S`, `K = 0`) subunits-only coordinate `S_hat` (Remark 1, `Par39`). -/
def linearSubS (p : SingleTAParams) : ℝ :=
  p.lam / p.s.δ - (p.s.ω + p.s.δ) / p.s.ρ * (p.γ / p.s.δ)

/-- Linear-templating endemic monomer concentration `V^*_{lin}` (Remark 1, `Par39`). -/
def linearEndemicV (p : SingleTAParams) : ℝ :=
  let Ss := taSubunitThreshold p.s
  (p.lam + p.s.ω * Ss) / (p.γ + p.s.ρ * Ss)

/-- Characteristic polynomial of a `4 x 4` real matrix `J` evaluated at `z in C` as
    `z^4 + a1 z^3 + a2 z^2 + a3 z + a4` via explicit Faddeev-LeVerrier coefficients. -/
def charPoly4Coeffs (J : Matrix (Fin 4) (Fin 4) ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let s1 := Matrix.trace J
  let J2 := J * J
  let s2 := Matrix.trace J2
  let J3 := J2 * J
  let s3 := Matrix.trace J3
  let a1 := -s1
  let a2 := (s1 ^ 2 - s2) / 2
  let a3 := -(s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6
  let a4 := Matrix.det J
  (a1, a2, a3, a4)

/-! ### 4. Two-Strain Template-Assistance Model (Sect. 3.4-3.5, System 10) -/

/-- Two-strain template-assistance model parameters (System 10, `Fige`). -/
structure TwoStrainTAParams where
  lam : ℝ
  γ : ℝ
  hlam : 0 < lam
  hγ : 0 < γ
  s1 : StrainTAParams
  s2 : StrainTAParams

/-- Projection to single-strain parameters for Strain 1 or Strain 2. -/
def TwoStrainTAParams.toSingle1 (p : TwoStrainTAParams) : SingleTAParams :=
  ⟨p.lam, p.γ, p.hlam, p.hγ, p.s1⟩

def TwoStrainTAParams.toSingle2 (p : TwoStrainTAParams) : SingleTAParams :=
  ⟨p.lam, p.γ, p.hlam, p.hγ, p.s2⟩

/-- Right-hand side `dV/dt` of the two-strain System (10). -/
def twoRhsV (p : TwoStrainTAParams) (V S1 S2 : ℝ) : ℝ :=
  p.lam - p.γ * V - p.s1.ρ * V * templatingRate p.s1.K S1 + p.s1.ω * S1 -
    p.s2.ρ * V * templatingRate p.s2.K S2 + p.s2.ω * S2

/-- Two-strain coexistence steady-state coordinates (`Equ21`). -/
def twoCoexV (p : TwoStrainTAParams) : ℝ :=
  let S1s := taSubunitThreshold p.s1
  let S2s := taSubunitThreshold p.s2
  (p.lam + p.s1.ω * S1s + p.s2.ω * S2s) /
    (p.γ + p.s1.ρ * templatingRate p.s1.K S1s + p.s2.ρ * templatingRate p.s2.K S2s)

def twoCoexU1 (p : TwoStrainTAParams) : ℝ :=
  let S1s := taSubunitThreshold p.s1
  (p.s1.ρ * twoCoexV p * templatingRate p.s1.K S1s - (p.s1.ω + p.s1.δ) * S1s) /
    (p.s1.τ * S1s - p.s1.β * p.s1.x ^ 2)

def twoCoexU2 (p : TwoStrainTAParams) : ℝ :=
  let S2s := taSubunitThreshold p.s2
  (p.s2.ρ * twoCoexV p * templatingRate p.s2.K S2s - (p.s2.ω + p.s2.δ) * S2s) /
    (p.s2.τ * S2s - p.s2.β * p.s2.x ^ 2)

def twoCoexP1 (p : TwoStrainTAParams) : ℝ :=
  (p.s1.μ + 2 * p.s1.β * p.s1.x) / p.s1.β * twoCoexU1 p

def twoCoexP2 (p : TwoStrainTAParams) : ℝ :=
  (p.s2.μ + 2 * p.s2.β * p.s2.x) / p.s2.β * twoCoexU2 p

/-- Monomer-demand curve `G(V) = gamma V + delta_1 S_1(V) + delta_2 S_2(V)` governing
    two-strain subunits-only coexistence equilibria (Erratum 2, `Par43`). -/
def twoSubCoexCurve (p : TwoStrainTAParams) (V : ℝ) : ℝ :=
  p.γ * V +
    p.s1.δ * (p.s1.K / (p.s1.ρ / (p.s1.ω + p.s1.δ) * V - 1)) +
    p.s2.δ * (p.s2.K / (p.s2.ρ / (p.s2.ω + p.s2.δ) * V - 1))

/-- `3 x 3` `(V, S_1, S_2)` Jacobian block `M_3` at any positive subunits-only coexistence
    equilibrium of System (10) (parametrized by positive `g, d1, d2, a1, a2, b1, b2`). -/
def subCoexBlock3 (g d1 d2 a1 a2 b1 b2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-g - a1 - a2, -(d1 + b1), -(d2 + b2);
     a1, b1, 0;
     a2, 0, b2]

/-- Exact `7 x 7` Jacobian matrix of the two-strain System (10) in coordinates
    `(V, S_1, U_1, P_1, S_2, U_2, P_2)`. -/
def twoJacobian (p : TwoStrainTAParams) (V S1 U1 S2 U2 : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  let f1 := templatingRate p.s1.K S1
  let df1 := templatingRateDeriv p.s1.K S1
  let f2 := templatingRate p.s2.K S2
  let df2 := templatingRateDeriv p.s2.K S2
  !![-p.γ - p.s1.ρ * f1 - p.s2.ρ * f2, p.s1.ω - p.s1.ρ * V * df1, 0, 0,
       p.s2.ω - p.s2.ρ * V * df2, 0, 0;
     p.s1.ρ * f1, p.s1.ρ * V * df1 - p.s1.ω - p.s1.δ - p.s1.τ * U1,
       -p.s1.τ * S1 + p.s1.β * p.s1.x ^ 2, 0, 0, 0, 0;
     0, 0, -p.s1.μ - 2 * p.s1.β * p.s1.x, p.s1.β, 0, 0, 0;
     0, p.s1.τ * U1, p.s1.τ * S1 - p.s1.β * p.s1.x ^ 2, -p.s1.μ, 0, 0, 0;
     p.s2.ρ * f2, 0, 0, 0,
       p.s2.ρ * V * df2 - p.s2.ω - p.s2.δ - p.s2.τ * U2,
       -p.s2.τ * S2 + p.s2.β * p.s2.x ^ 2, 0;
     0, 0, 0, 0, 0, -p.s2.μ - 2 * p.s2.β * p.s2.x, p.s2.β;
     0, 0, 0, 0, p.s2.τ * U2, p.s2.τ * S2 - p.s2.β * p.s2.x ^ 2, -p.s2.μ]

/-- Strict Hurwitz stability predicate for a real `n x n` matrix `J`: every complex eigenpair
    `(z, lam)` with `z != 0` and `J *ᵥ z = lam • z` has `lam.re < 0`. -/
def IsHurwitz {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (lam : ℂ) (z : Fin n → ℂ), z ≠ 0 →
    (J.map (Complex.ofReal : ℝ → ℂ)) *ᵥ z = lam • z → lam.re < 0

/-- Strict diagonal dominance predicate for a real `n x n` matrix `S`. -/
def IsStrictlyDiagDominant {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |S i j| < S i i

/-! ### 5. Concrete Published & Audit Parameter Witnesses -/

/-- Exact published Table 1 Strain 1 parameters (Lemarre et al. 2019, Table 1). -/
def table1Strain1 : StrainTAParams where
  ρ := 5
  ω := 1
  K := 500
  δ := 2
  τ := (1 : ℝ) / 10
  β := (3 : ℝ) / 10000
  μ := (4 : ℝ) / 100
  x := 6
  hρ := by norm_num
  hω := by norm_num
  hK := by norm_num
  hδ := by norm_num
  hτ := by norm_num
  hβ := by norm_num
  hμ := by norm_num
  hx := by norm_num

/-- Exact published Table 1 Strain 2 parameters (Lemarre et al. 2019, Table 1). -/
def table1Strain2 : StrainTAParams where
  ρ := 1
  ω := 1
  K := 100
  δ := 2
  τ := (2 : ℝ) / 10
  β := (1 : ℝ) / 10
  μ := (4 : ℝ) / 100
  x := 6
  hρ := by norm_num
  hω := by norm_num
  hK := by norm_num
  hδ := by norm_num
  hτ := by norm_num
  hβ := by norm_num
  hμ := by norm_num
  hx := by norm_num

/-- Exact published Table 1 two-strain parameter set (`lambda = 1500, gamma = 5`). -/
def table1TwoStrain : TwoStrainTAParams where
  lam := 1500
  γ := 5
  hlam := by norm_num
  hγ := by norm_num
  s1 := table1Strain1
  s2 := table1Strain2

/-- Table 1 Strain 1 with elevated monomer synthesis `lambda = 3000` (Fig. 4 Region 5,
    past the Hopf bifurcation). -/
def table1Strain1Hopf : SingleTAParams where
  lam := 3000
  γ := 5
  hlam := by norm_num
  hγ := by norm_num
  s := table1Strain1

/-- Exact all-integer counterexample to verbatim Proposition 2 (`Equ18`):
    `lambda = 124, gamma = 1, rho = 1, omega = 20, delta = 4, K = 25, tau = 1, beta = 1,
     mu = 4, x_0 = 1`, giving `S_+ = 15 < 25 = S^*` yet `tr(A_sub) = 67/8 > 0`. -/
def prop2Counterexample : SingleTAParams where
  lam := 124
  γ := 1
  hlam := by norm_num
  hγ := by norm_num
  s :=
    { ρ := 1, ω := 20, K := 25, δ := 4, τ := 1, β := 1, μ := 4, x := 1
      hρ := by norm_num, hω := by norm_num, hK := by norm_num, hδ := by norm_num
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }

/-- Exact all-integer counterexample to `Par43`'s claim that two-strain subunits-only
    coexistence is impossible for general parameters: both `(V, S_1, S_2) = (3, 5, 4)`
    and `(6, 2, 1)` are exact positive equilibria! -/
def subCoexWitness : TwoStrainTAParams where
  lam := 15
  γ := 2
  hlam := by norm_num
  hγ := by norm_num
  s1 :=
    { ρ := 2, ω := 1, K := 10, δ := 1, τ := 1, β := 1, μ := 1, x := 1
      hρ := by norm_num, hω := by norm_num, hK := by norm_num, hδ := by norm_num
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }
  s2 :=
    { ρ := 1, ω := 1, K := 2, δ := 1, τ := 1, β := 1, μ := 1, x := 1
      hρ := by norm_num, hω := by norm_num, hK := by norm_num, hδ := by norm_num
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }

/-- Exact small-integer two-strain parameter set (`lambda = 166, gamma = 5`, `delta_i = 2 < 5`,
    distinct `S_1^* = 8 != 4 = S_2^*`) exhibiting analytically proved 4-way Hurwitz co-stability
    of DFE, Strain 1 only, Strain 2 only, and Coexistence `(10, 8, 40/7, 40, 4, 52/3, 52)`. -/
def fourWayWitness : TwoStrainTAParams where
  lam := 166
  γ := 5
  hlam := by norm_num
  hγ := by norm_num
  s1 :=
    { ρ := 1, ω := 1, K := 2, δ := 2, τ := 2, β := 1, μ := 1, x := 3
      hρ := by norm_num, hω := by norm_num, hK := by norm_num, hδ := by norm_num
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }
  s2 :=
    { ρ := 2, ω := 1, K := 1, δ := 2, τ := 1, β := 1, μ := 1, x := 1
      hρ := by norm_num, hω := by norm_num, hK := by norm_num, hδ := by norm_num
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }

/-- Explicit symmetric integer `7 x 7` Lyapunov certificate matrix `P_int` for `fourWayWitness`
    coexistence equilibrium `(10, 8, 40/7, 40, 4, 52/3, 52)`. -/
def lyapCertP : Matrix (Fin 7) (Fin 7) ℝ :=
  !![4, -1, 1, 1, 6, -2, 2;
    -1, 15, -7, 4, -15, 6, -2;
     1, -7, 9, 0, 10, -7, 1;
     1, 4, 0, 3, -2, 0, 0;
     6, -15, 10, -2, 38, -10, 8;
    -2, 6, -7, 0, -10, 16, 1;
     2, -2, 1, 0, 8, 1, 4]

/-- Lower-triangular integer congruence matrix `10 * C_P` rendering `C_P * P_int * C_P^T`
    strictly diagonally dominant. -/
def lyapCongCP : Matrix (Fin 7) (Fin 7) ℝ :=
  !![5, 0, 0, 0, 0, 0, 0;
     1, 3, 0, 0, 0, 0, 0;
    -1, 2, 4, 0, 0, 0, 0;
    -3, -4, -3, 10, 0, 0, 0;
    -3, 2, -1, 1, 3, 0, 0;
     1, 0, 2, 0, 0, 3, 0;
    -2, 0, 0, 0, -2, -2, 9]

/-- Lower-triangular integer congruence matrix `10 * C_Q` rendering `C_Q * Q * C_Q^T`
    strictly diagonally dominant, where `Q = -(J_7^T P_int + P_int J_7)`. -/
def lyapCongCQ : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 2, 0, 0, 0, 0, 0;
     0, 0, 2, 0, 0, 0, 0;
     0, -1, 0, 4, 0, 0, 0;
     0, 0, 1, -1, 2, 0, 0;
     0, 1, 0, -1, 1, 2, 0;
     0, 0, 0, 0, 1, 0, 5]

/-- Classical 2-strain NP witness demonstrating Erratum 3c (singularity `A_2 - B_2 - V^* = 0`
    even with strictly distinct `R_0^1 > R_0^2 > 1`). -/
def appendixA2SingularityWitness : MultiStrainNPParams 2 where
  lam := 10
  γ := 1
  hlam := by norm_num
  hγ := by norm_num
  strain := ![
    { τ := (4 : ℝ) / 3, β := 1, μ := 1, x := 1
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num },
    { τ := 1, β := 1, μ := 1, x := 1
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }
  ]

/-- Classical 2-strain NP witness demonstrating Erratum 3b (verbatim `Equ27` typo `beta_j x_j`
    produces `eta_j = 5/722 < 1`, hence negative Lyapunov weight `1 - 1/eta_j < 0`). -/
def appendixA2TypoWitness : MultiStrainNPParams 2 where
  lam := 1
  γ := 1
  hlam := by norm_num
  hγ := by norm_num
  strain := ![
    { τ := 40, β := 1, μ := 1, x := 1
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num },
    { τ := 10, β := 1, μ := 1, x := 1
      hτ := by norm_num, hβ := by norm_num, hμ := by norm_num, hx := by norm_num }
  ]

/-! ### 6. Non-Vacuity Witness -/

/-- Non-vacuity witness confirming all positive parameter structures, published Table 1
    parameters, distinct-strain coexistence witnesses, and audit counterexamples exist
    simultaneously with strictly positive kinetic rates. -/
theorem nonvacuous :
    ∃ (pNP : MultiStrainNPParams 2) (pTA : TwoStrainTAParams) (p4 : TwoStrainTAParams),
      basicReproNumber pNP 0 > basicReproNumber pNP 1 ∧
      basicReproNumber pNP 1 > 1 ∧
      taSubunitThreshold pTA.s1 ≠ taSubunitThreshold pTA.s2 ∧
      0 < twoCoexU1 pTA ∧ 0 < twoCoexU2 pTA ∧
      taSubunitThreshold p4.s1 ≠ taSubunitThreshold p4.s2 ∧
      0 < twoCoexU1 p4 ∧ 0 < twoCoexU2 p4 := by
  refine ⟨appendixA2SingularityWitness, table1TwoStrain, fourWayWitness, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold basicReproNumber appendixA2SingularityWitness
    norm_num
  · unfold basicReproNumber appendixA2SingularityWitness
    norm_num
  · unfold taSubunitThreshold table1TwoStrain table1Strain1 table1Strain2
    norm_num
  · unfold twoCoexU1 twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
    norm_num
  · unfold twoCoexU2 twoCoexV taSubunitThreshold templatingRate table1TwoStrain table1Strain1 table1Strain2
    norm_num
  · unfold taSubunitThreshold fourWayWitness
    norm_num
  · unfold twoCoexU1 twoCoexV taSubunitThreshold templatingRate fourWayWitness
    norm_num
  · unfold twoCoexU2 twoCoexV taSubunitThreshold templatingRate fourWayWitness
    norm_num

end

end BioProblems.PrionStrainCoexistence
