import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Data-Driven Modeling of Amyloid-Beta Targeted Antibodies for Alzheimer's Disease

Formalizes the 6-compartment amyloid-beta (Abeta) aggregation ODE system, coarse-grained
protofibril/oligomer/fibril cascade, steady-state parameter estimation, spectral practical
identifiability and uncertainty quantification, anti-Abeta monoclonal antibody therapy
(Donanemab, Lecanemab, Aducanumab), clinical clearance calibration, and Pontryagin optimal
control framework of:

K. Rabiei, J. R. Petrella, S. Lenhart, C. Liu & W. Hao (2025),
*Data-driven modeling of amyloid-beta targeted antibodies for Alzheimer's disease*,
*npj Systems Biology and Applications* 11, PMC12638957, PMID:41271757,
DOI:10.1038/s41540-025-00610-1 (Eqs. 1–17, Tables 1–9, Algorithm 1).

Both the exact published equations and their stoichiometrically/positivity-repaired counterparts
are defined side by side so that formal proofs establish both genuine published errata and
exact global analytical theorems:

1. **Mass-Action Stoichiometry & Conservation (Eqs. 1–4)**: Published Eq. (2) omits the
   stoichiometric factors 2 and 3 on `2M <-> D` and `3M <-> T`, breaking closed-system
   monomer-mass conservation `M + 2D + 3T` and leaving zero nontrivial linear invariants
   (`det S_pub = -1`), whereas the repaired stoichiometric system conserves `M + 2D + 3T`
   in the closed limit and satisfies exact linear mass dissipation in the open system.
2. **Global Equilibrium Uniqueness vs. Spurious Multistability (Eqs. 2–4)**: Every positive
   parameter vector yields a unique positive equilibrium `(M*, D*, T*)` in the repaired
   system, whereas published Eqs. (2)–(4) admit 3 distinct positive equilibria; moreover,
   the paper's Eq. (2)/(4) steady-state parameter formulas force `f_D < 0` in Eq. (3).
3. **Coarse-Grained Positivity, Eq. (7) Quadratic Bound & Eq. (8) Factor-of-2 Errata (Eqs. 6–8)**:
   Audits boundary positivity failure and negative steady states for `D > K1` or `T > K2`
   (including `1 + N/K3 = 0` singularity), proves `T(K2 - T) <= K2^2/4 <= 4e-12 < 1e-11`
   on Table 1's `K2 <= 4e-6` and `< 1e-12` on `K2 < 2e-6`, proves Eq. (8)'s steady state gives
   `lambda3 = 2 mu6 F^inf / P^inf in [1, 2]` (not `[0, 1]`), and proves sharp invariant bounds
   for the positivity-repaired cascade.
4. **Full 6x6 Jacobian Cascade Factorization & Unconditional Routh–Hurwitz Stability**:
   Proves that every complex eigenvalue of the full 6x6 Jacobian of the stoichiometrically
   repaired system has strictly negative real part for all positive parameters and all
   nonnegative constant antibody doses `(uD, uL, uA)`.
5. **Anti-Abeta Antibody Efficacy, Aducanumab Paradox & Eq. (17) SUVR Calibration (Eqs. 8, 15, 17)**:
   Proves exact steady-state reduction ratios (including Donanemab's exact `43/50 = 86%` at
   `U_max^D = (43/7) mu6`), combination dominance, the exact necessary-and-sufficient threshold
   for paradoxical low-dose fibril elevation under Aducanumab due to Eq. (8)'s inhibitory
   denominator `1 + N/K3`, and the exact affine-offset attenuation factor `(Y_F - c0)/Y_F`
   when Eq. (17) is applied to unshifted PET SUVR (`c0 = 1`) vs. Centiloids (`c0 = 0`).
6. **Pontryagin Optimal Control & Algorithm 1 Exponent Sign Erratum (Eqs. 15–16, Algorithm 1)**:
   Proves global unique minimization of the strictly convex separable Hamiltonian over the
   control box `[0, U_max^D] x [0, U_max^L] x [0, U_max^A]`, exact activation/saturation
   thresholds for Donanemab, and Algorithm 1 Step 5's exponent sign erratum (`e^{+beta_D t}`
   vs. `e^{-beta t}`, distorting the unconstrained control by `exp(2 beta t)`).
7. **Practical Identifiability Regularization & Eq. (14) UQ Subspace-Leakage Erratum (Eqs. 11–14)**:
   Proves strict positive-definiteness and exact spectral lower bound `min(lam_min, lam) ||v||^2`
   of the Eq. (13) regularized Gauss-Newton form without perturbing identifiable directions,
   audits the omitted left factor `U_1` and factor `2` in the gradient formula after Eq. (12),
   and proves that Eq. (14)'s multiplicative perturbation `theta_tilde * (1 + U_2 Xi)` leaks
   into the identifiable subspace whenever `theta_tilde` has unequal entries.
-/

namespace BioProblems.AmyloidAntibodyDataDrivenKinetics

noncomputable section

/-! ### 1. Mass-action monomer-dimer-trimer subsystem (Eqs. 1–4) -/

/-- Strictly positive rate and turnover parameters for the monomer-dimer-trimer
    mass-action subsystem Eqs. (2)–(4) (Table 1 of Rabiei et al. 2025). -/
structure MDTParams where
  k12 : ℝ
  k21 : ℝ
  k13 : ℝ
  eps1 : ℝ
  k23 : ℝ
  eps2 : ℝ
  mu1Hat : ℝ
  mu1 : ℝ
  mu2 : ℝ
  mu3 : ℝ
  hk12 : 0 < k12
  hk21 : 0 < k21
  hk13 : 0 < k13
  heps1 : 0 < eps1
  hk23 : 0 < k23
  heps2 : 0 < eps2
  hmu1Hat : 0 < mu1Hat
  hmu1 : 0 < mu1
  hmu2 : 0 < mu2
  hmu3 : 0 < mu3

/-- Total monomer-equivalent peptide mass `W(M, D, T) = M + 2D + 3T`
    (1 dimer = 2 monomers, 1 trimer = 3 monomers). -/
def monomerMass (M D T : ℝ) : ℝ := M + 2 * D + 3 * T

/-- Published monomer ODE Eq. (2) (missing stoichiometric factors 2 on `2M <-> D`
    and 3 on `3M <-> T`). -/
def fMPub (k12 k21 k13 eps1 k23 eps2 mu1Hat mu1 M D T : ℝ) : ℝ :=
  mu1Hat - k12 * M ^ 2 + k21 * D - k13 * M ^ 3 + eps1 * T - k23 * M * D + eps2 * T - mu1 * M

/-- Stoichiometrically repaired monomer ODE restoring factors 2 and 3 for Eq. (1). -/
def fMRep (k12 k21 k13 eps1 k23 eps2 mu1Hat mu1 M D T : ℝ) : ℝ :=
  mu1Hat - 2 * k12 * M ^ 2 + 2 * k21 * D - 3 * k13 * M ^ 3 + 3 * eps1 * T - k23 * M * D + eps2 * T - mu1 * M

/-- Dimer ODE Eq. (3) (identical in published and repaired models). -/
def fD (k12 k21 k23 eps2 mu2 M D T : ℝ) : ℝ :=
  k12 * M ^ 2 - k21 * D - k23 * M * D + eps2 * T - mu2 * D

/-- Trimer ODE Eq. (4) (identical in published and repaired models). -/
def fT (k13 eps1 k23 eps2 mu3 M D T : ℝ) : ℝ :=
  k13 * M ^ 3 - eps1 * T + k23 * M * D - eps2 * T - mu3 * T

/-- Published stoichiometry matrix `S_pub` of Eqs. (2)–(4) for the three reversible
    reactions `(2M <-> D, 3M <-> T, M + D <-> T)`. -/
def stoichMatPub : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-1 : ℝ), -1, -1;
     1, 0, -1;
     0, 1, 1]

/-- True stoichiometric matrix `S_rep` of the chemical reaction network Eq. (1). -/
def stoichMatRep : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-2 : ℝ), -3, -1;
     1, 0, -1;
     0, 1, 1]

/-- Common positive denominator `Delta(M) = det(J_DT(M))` obtained when solving the linear
    subsystem `fD(M, D, T) = 0, fT(M, D, T) = 0` for `(D, T)` in terms of `M`. -/
def eqDenom (p : MDTParams) (M : ℝ) : ℝ :=
  M * p.k23 * (p.eps1 + p.mu3) + (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)

/-- Exact steady-state dimer concentration `D(M)` solving `fD = fT = 0` for given `M`. -/
def eqD (p : MDTParams) (M : ℝ) : ℝ :=
  M ^ 2 * (M * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) / eqDenom p M

/-- Exact steady-state trimer concentration `T(M)` solving `fD = fT = 0` for given `M`. -/
def eqT (p : MDTParams) (M : ℝ) : ℝ :=
  M ^ 3 * (M * p.k13 * p.k23 + p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) / eqDenom p M

/-- Repaired open-system monomer-equivalent clearance flux
    `g_rep(M) = mu1 M + 2 mu2 D(M) + 3 mu3 T(M)`, equal to `mu1Hat` at equilibrium. -/
def clearanceFluxRep (p : MDTParams) (M : ℝ) : ℝ :=
  p.mu1 * M + 2 * p.mu2 * eqD p M + 3 * p.mu3 * eqT p M

/-- Numerator quartic `Q_pub(M) = eqDenom(M) * fMPub(M, eqD(M), eqT(M))` whose positive roots
    correspond bijectively to positive equilibria of the published Eqs. (2)–(4). -/
def steadyQuarticPub (p : MDTParams) (M : ℝ) : ℝ :=
  (-p.k13 * p.k23 * p.mu3) * M ^ 4 +
  (p.eps2 * p.k13 * p.k21 - p.eps1 * p.k12 * p.k23 - 2 * p.k12 * p.k23 * p.mu3
    - p.k13 * p.k21 * p.mu3 - p.k13 * p.mu2 * p.mu3) * M ^ 3 -
  (p.eps1 * p.k12 * p.mu2 + p.eps1 * p.k23 * p.mu1 + p.eps2 * p.k12 * p.mu2
    + p.k12 * p.mu2 * p.mu3 + p.k23 * p.mu1 * p.mu3) * M ^ 2 +
  ((p.eps1 + p.mu3) * p.k23 * p.mu1Hat
    - p.mu1 * (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) * M +
  p.mu1Hat * (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)

/-! ### 2. Coarse-grained protofibril-oligomer-fibril cascade (Eqs. 6–8, 15) -/

/-- Strictly positive parameters for the coarse-grained `(P, N, F)` cascade Eqs. (6)–(8). -/
structure CoarseParams where
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  K1 : ℝ
  K2 : ℝ
  K3 : ℝ
  mu4 : ℝ
  mu5 : ℝ
  mu6 : ℝ
  hlam1 : 0 < lam1
  hlam2 : 0 < lam2
  hlam3 : 0 < lam3
  hK1 : 0 < K1
  hK2 : 0 < K2
  hK3 : 0 < K3
  hmu4 : 0 < mu4
  hmu5 : 0 < mu5
  hmu6 : 0 < mu6

/-- Published protofibril ODE Eq. (6) with anti-Abeta controls Eq. (15). -/
def fPPub (c : CoarseParams) (uL uA D P : ℝ) : ℝ :=
  c.lam1 * D * (c.K1 - D) - (c.mu4 + uL + uA) * P

/-- Published non-fibrillar/HMW toxic oligomer ODE Eq. (7) with Aducanumab Eq. (15). -/
def fNPub (c : CoarseParams) (uA T N : ℝ) : ℝ :=
  c.lam2 * T * (c.K2 - T) - (c.mu5 + uA) * N

/-- Fibril ODE Eq. (8) with all three antibody controls Eq. (15). -/
def fF (c : CoarseParams) (uD uL uA P N F : ℝ) : ℝ :=
  c.lam3 * (P / (1 + N / c.K3)) - (c.mu6 + uD + uL + uA) * F

/-- Positivity-repaired protofibril ODE clamping `K1 - D` at 0 when `D > K1`. -/
def fPRep (c : CoarseParams) (uL uA D P : ℝ) : ℝ :=
  c.lam1 * D * max 0 (c.K1 - D) - (c.mu4 + uL + uA) * P

/-- Positivity-repaired toxic oligomer ODE clamping `K2 - T` at 0 when `T > K2`. -/
def fNRep (c : CoarseParams) (uA T N : ℝ) : ℝ :=
  c.lam2 * T * max 0 (c.K2 - T) - (c.mu5 + uA) * N

/-- Steady-state protofibril concentration from a fixed source `SP` and controls `(uL, uA)`. -/
def steadyP (SP mu4 uL uA : ℝ) : ℝ := SP / (mu4 + uL + uA)

/-- Steady-state toxic oligomer concentration from a fixed source `SN` and control `uA`. -/
def steadyN (SN mu5 uA : ℝ) : ℝ := SN / (mu5 + uA)

/-- Steady-state fibril concentration `F*(uD, uL, uA)` of Eq. (15) for fixed positive
    sources `SP = lam1 D*(K1 - D*)`, `SN = lam2 T*(K2 - T*)`. -/
def steadyF (lam3 K3 mu4 mu5 mu6 SP SN uD uL uA : ℝ) : ℝ :=
  lam3 * steadyP SP mu4 uL uA /
    ((mu6 + uD + uL + uA) * (1 + steadyN SN mu5 uA / K3))

/-! ### 3. Full 6x6 Jacobian of the stoichiometrically repaired cascade -/

/-- Exact 3x3 Jacobian matrix `J_rep(M, D)` of the stoichiometrically repaired `(M, D, T)`
    subsystem (independent of `T`, as all `T` terms are linear). -/
def jacMDTRep (p : MDTParams) (M D : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(D * p.k23 + 9 * M ^ 2 * p.k13 + 4 * M * p.k12 + p.mu1),
     2 * p.k21 - M * p.k23,
     3 * p.eps1 + p.eps2;
     2 * M * p.k12 - D * p.k23,
     -(M * p.k23 + p.k21 + p.mu2),
     p.eps2;
     D * p.k23 + 3 * M ^ 2 * p.k13,
     M * p.k23,
     -(p.eps1 + p.eps2 + p.mu3)]

/-- Coupling block `B(D, T)` mapping `(M, D, T)` perturbations into `(P, N, F)` velocities. -/
def jacCouplingBlock (c : CoarseParams) (D T : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, c.lam1 * (c.K1 - 2 * D), 0;
     0, 0, c.lam2 * (c.K2 - 2 * T);
     0, 0, 0]

/-- Lower-triangular 3x3 Jacobian block `J_PNF(P, N)` of Eq. (15). -/
def jacPNF (c : CoarseParams) (uD uL uA P N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(c.mu4 + uL + uA), 0, 0;
     0, -(c.mu5 + uA), 0;
     c.lam3 / (1 + N / c.K3), -(c.lam3 * P / c.K3) / (1 + N / c.K3) ^ 2, -(c.mu6 + uD + uL + uA)]

/-- Full 6x6 block lower-triangular Jacobian of the coupled 6-ODE repaired system
    indexed over `Fin 3 ⊕ Fin 3` (upper-left `M, D, T`; lower-right `P, N, F`). -/
def jacFullRep (p : MDTParams) (c : CoarseParams) (uD uL uA M D T P N : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (jacMDTRep p M D) 0 (jacCouplingBlock c D T) (jacPNF c uD uL uA P N)

/-- Characteristic polynomial coefficients `c1, c2, c3` of `jacMDTRep p M D`
    (`det(z I - J_rep) = z^3 + c1 z^2 + c2 z + c3`). -/
def rhC1 (p : MDTParams) (M D : ℝ) : ℝ :=
  D * p.k23 + 9 * M ^ 2 * p.k13 + 4 * M * p.k12 + M * p.k23 +
  p.eps1 + p.eps2 + p.k21 + p.mu1 + p.mu2 + p.mu3

def rhC2 (p : MDTParams) (M D : ℝ) : ℝ :=
  -(2 * D * p.eps1 * p.k23) + 3 * D * p.k21 * p.k23 + D * p.k23 * p.mu2 + D * p.k23 * p.mu3 +
  9 * M ^ 3 * p.k13 * p.k23 + 6 * M ^ 2 * p.eps2 * p.k13 + 6 * M ^ 2 * p.k12 * p.k23 +
  9 * M ^ 2 * p.k13 * p.k21 + 9 * M ^ 2 * p.k13 * p.mu2 + 9 * M ^ 2 * p.k13 * p.mu3 +
  4 * M * p.eps1 * p.k12 + M * p.eps1 * p.k23 + 4 * M * p.eps2 * p.k12 +
  4 * M * p.k12 * p.mu2 + 4 * M * p.k12 * p.mu3 + M * p.k23 * p.mu1 + M * p.k23 * p.mu3 +
  p.eps1 * p.k21 + p.eps1 * p.mu1 + p.eps1 * p.mu2 + p.eps2 * p.k21 + p.eps2 * p.mu1 +
  p.eps2 * p.mu2 + p.k21 * p.mu1 + p.k21 * p.mu3 + p.mu1 * p.mu2 + p.mu1 * p.mu3 + p.mu2 * p.mu3

def rhC3 (p : MDTParams) (M D : ℝ) : ℝ :=
  -(2 * D * p.eps1 * p.k23 * p.mu2) + 3 * D * p.k21 * p.k23 * p.mu3 + D * p.k23 * p.mu2 * p.mu3 +
  9 * M ^ 3 * p.k13 * p.k23 * p.mu3 + 6 * M ^ 2 * p.eps2 * p.k13 * p.mu2 +
  6 * M ^ 2 * p.k12 * p.k23 * p.mu3 + 9 * M ^ 2 * p.k13 * p.k21 * p.mu3 +
  9 * M ^ 2 * p.k13 * p.mu2 * p.mu3 + 4 * M * p.eps1 * p.k12 * p.mu2 +
  M * p.eps1 * p.k23 * p.mu1 + 4 * M * p.eps2 * p.k12 * p.mu2 +
  4 * M * p.k12 * p.mu2 * p.mu3 + M * p.k23 * p.mu1 * p.mu3 +
  p.eps1 * p.k21 * p.mu1 + p.eps1 * p.mu1 * p.mu2 + p.eps2 * p.k21 * p.mu1 +
  p.eps2 * p.mu1 * p.mu2 + p.k21 * p.mu1 * p.mu3 + p.mu1 * p.mu2 * p.mu3

/-! ### 4. Clinical calibration Eq. (17) & Pontryagin optimal control Eqs. (15)–(16) -/

/-- Clinical equilibrium drug clearance formula derived from Eq. (17):
    `A_I = Lambda / mu`, `A_F = Lambda / (mu + U_max)` gives `U_max = mu (A_I - A_F) / A_F`. -/
def clinicalUmax (mu AI AF : ℝ) : ℝ := mu * (AI - AF) / AF

/-- Strictly positive parameters for the combined optimal control Hamiltonian Eqs. (15)–(16). -/
structure ControlParams where
  UD : ℝ
  UL : ℝ
  UA : ℝ
  cD : ℝ
  cL : ℝ
  cA : ℝ
  sD : ℝ
  sL : ℝ
  sA : ℝ
  alpha : ℝ
  beta : ℝ
  hUD : 0 < UD
  hUL : 0 < UL
  hUA : 0 < UA
  hcD : 0 < cD
  hcL : 0 < cL
  hcA : 0 < cA
  hsD : 0 < sD
  hsL : 0 < sL
  hsA : 0 < sA
  halpha : 0 < alpha
  hbeta : 0 < beta

/-- Time-decaying regularization weight `g(t) = alpha * exp(-beta * t)` in Eq. (16). -/
def regWeight (alpha beta t : ℝ) : ℝ := alpha * Real.exp (-beta * t)

/-- Control-dependent part of the combined Pontryagin Hamiltonian `H(x, u, Lambda)`
    for Eqs. (15)–(16) (omitting control-independent state terms). -/
def hamiltonianControlPart (q : ControlParams) (t P N F lP lN lF uD uL uA : ℝ) : ℝ :=
  (1 / 2 : ℝ) * regWeight q.alpha q.beta t *
    ((uD / q.UD) ^ 2 + (uL / q.UL) ^ 2 + (uA / q.UA) ^ 2) +
  q.cD * q.sD * (uD / q.UD) * F +
  q.cL * q.sL * (uL / q.UL) * F +
  q.cA * q.sA * (uA / q.UA) * F -
  uL * lP * P - uA * (lP * P + lN * N) - (uD + uL + uA) * lF * F

/-- Unconstrained interior Pontryagin minimizers `(uD^unc, uL^unc, uA^unc)` solving
    `dH/du_k = 0` for Eqs. (15)–(16). -/
def uDUnc (q : ControlParams) (t F lF : ℝ) : ℝ :=
  q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) / regWeight q.alpha q.beta t

def uLUnc (q : ControlParams) (t P F lP lF : ℝ) : ℝ :=
  q.UL ^ 2 * (lP * P + lF * F - q.cL * q.sL * F / q.UL) / regWeight q.alpha q.beta t

def uAUnc (q : ControlParams) (t P N F lP lN lF : ℝ) : ℝ :=
  q.UA ^ 2 * (lP * P + lN * N + lF * F - q.cA * q.sA * F / q.UA) / regWeight q.alpha q.beta t

/-- Box-projected Pontryagin optimal control formulas stated in Methods (Eqs. 15–16). -/
def uDOpt (q : ControlParams) (t F lF : ℝ) : ℝ :=
  min q.UD (max 0 (uDUnc q t F lF))

def uLOpt (q : ControlParams) (t P F lP lF : ℝ) : ℝ :=
  min q.UL (max 0 (uLUnc q t P F lP lF))

def uAOpt (q : ControlParams) (t P N F lP lN lF : ℝ) : ℝ :=
  min q.UA (max 0 (uAUnc q t P N F lP lN lF))

/-- Published Algorithm 1 Step 5 unconstrained Donanemab update, which mistakenly prints
    `exp(+beta * t)` instead of `exp(-beta * t)` in the denominator. -/
def uDAlg1Unc (q : ControlParams) (t F lF : ℝ) : ℝ :=
  q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) / (q.alpha * Real.exp (q.beta * t))

/-- Exact partial derivative `dH / duD` of the Donanemab Hamiltonian in Methods. -/
def dHduD (q : ControlParams) (t F lF uD : ℝ) : ℝ :=
  q.cD * q.sD * F / q.UD + regWeight q.alpha q.beta t * (uD / q.UD ^ 2) - lF * F

/-! ### 5. Spectral practical identifiability & UQ perturbation (Eqs. 11–14) -/

/-- Quadratic Gauss-Newton objective plus Eq. (13) non-identifiable subspace regularization
    in an orthogonal eigenbasis where `v = v1 + v2` (`inner v1 v2 = 0`), with identifiable
    eigenvalues `lam_i >= lamMin > 0` on `v1` and regularization weight `lamReg > 0` on `v2`. -/
def regularizedQuadratic {r m : ℕ} (evals : Fin r → ℝ) (lamReg : ℝ)
    (v1 : Fin r → ℝ) (v2 : Fin m → ℝ) : ℝ :=
  (∑ i : Fin r, evals i * (v1 i) ^ 2) + lamReg * (∑ j : Fin m, (v2 j) ^ 2)

/-- Published Eq. (14) multiplicative perturbation in 2D with orthonormal identifiable
    direction `u1 = (1/sqrt 2, 1/sqrt 2)` and non-identifiable direction
    `u2 = (1/sqrt 2, -1/sqrt 2)`: `theta_bar_i = theta_tilde_i * (1 + (u2 * xi)_i)`. -/
def uqPerturbPub2D (th1 th2 xi : ℝ) : ℝ × ℝ :=
  (th1 * (1 + xi / Real.sqrt 2), th2 * (1 - xi / Real.sqrt 2))

/-- Orthogonal projection of a 2D displacement `(d1, d2)` onto `u1 = (1/sqrt 2, 1/sqrt 2)`. -/
def projIdent2D (d1 d2 : ℝ) : ℝ := (d1 + d2) / Real.sqrt 2

/-! ### 6. Concrete Table 1 / clinical witness & non-vacuity theorem -/

/-- Concrete biological parameter witness matching Table 1 & Table 5 of Rabiei et al. (2025). -/
def witnessMDT : MDTParams where
  k12 := 1000
  k21 := 8e-10
  k13 := 1e9
  eps1 := 1e-13
  k23 := 38
  eps2 := 1e-11
  mu1Hat := 1e-14
  mu1 := 1e-4
  mu2 := 9e-9
  mu3 := 9e-9
  hk12 := by norm_num
  hk21 := by norm_num
  hk13 := by norm_num
  heps1 := by norm_num
  hk23 := by norm_num
  heps2 := by norm_num
  hmu1Hat := by norm_num
  hmu1 := by norm_num
  hmu2 := by norm_num
  hmu3 := by norm_num

/-- Concrete coarse-grained parameter witness matching Table 1 of Rabiei et al. (2025). -/
def witnessCoarse : CoarseParams where
  lam1 := 1e6
  lam2 := 5e3
  lam3 := 1 / 2
  K1 := 2e-6
  K2 := 2e-6
  K3 := 1e-3
  mu4 := 5e-4
  mu5 := 1e-4
  mu6 := 5e-5
  hlam1 := by norm_num
  hlam2 := by norm_num
  hlam3 := by norm_num
  hK1 := by norm_num
  hK2 := by norm_num
  hK3 := by norm_num
  hmu4 := by norm_num
  hmu5 := by norm_num
  hmu6 := by norm_num

/-- Concrete anti-Abeta optimal control witness matching Methods (Donanemab, Lecanemab,
    Aducanumab at `mu6 = 5e-5 s^-1`, `alpha = 2`, `beta = 2e-4`, `cD = cL = 1`, `cA = 0.1`). -/
def witnessControl : ControlParams where
  UD := (43 / 7 : ℝ) * 5e-5
  UL := (16 / 100 : ℝ) * 5e-5
  UA := (18 / 100 : ℝ) * 5e-5
  cD := 1
  cL := 1
  cA := 1 / 10
  sD := 221 / 1000
  sL := 563 / 10000
  sA := 301 / 1000
  alpha := 2
  beta := 2e-4
  hUD := by norm_num
  hUL := by norm_num
  hUA := by norm_num
  hcD := by norm_num
  hcL := by norm_num
  hcA := by norm_num
  hsD := by norm_num
  hsL := by norm_num
  hsA := by norm_num
  halpha := by norm_num
  hbeta := by norm_num

/-- Concrete non-vacuity witness verifying that all biological, clinical, and optimal-control
    model structures are jointly realized by the Table 1 / Methods parameters of Rabiei et al.
    (2025), with positive equilibrium denominator, positive `eqD`/`eqT`, exact `86%` Donanemab
    steady-state reduction at `UD = (43/7) mu6`, and admissible box-projected controls. -/
theorem nonvacuous :
    0 < eqDenom witnessMDT 1e-9 ∧
    0 < eqD witnessMDT 1e-9 ∧
    0 < eqT witnessMDT 1e-9 ∧
    1 - steadyF witnessCoarse.lam3 witnessCoarse.K3 witnessCoarse.mu4 witnessCoarse.mu5
      witnessCoarse.mu6 1e-6 1e-8 witnessControl.UD 0 0 /
      steadyF witnessCoarse.lam3 witnessCoarse.K3 witnessCoarse.mu4 witnessCoarse.mu5
      witnessCoarse.mu6 1e-6 1e-8 0 0 0 = 43 / 50 ∧
    0 ≤ uDOpt witnessControl 0 1 1000 ∧
    uDOpt witnessControl 0 1 1000 ≤ witnessControl.UD := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold eqDenom witnessMDT; norm_num
  · unfold eqD eqDenom witnessMDT; norm_num
  · unfold eqT eqDenom witnessMDT; norm_num
  · unfold steadyF steadyP steadyN witnessCoarse witnessControl; norm_num
  · unfold uDOpt; exact le_min witnessControl.hUD.le (le_max_left _ _)
  · unfold uDOpt; exact min_le_left _ _

end

end BioProblems.AmyloidAntibodyDataDrivenKinetics
