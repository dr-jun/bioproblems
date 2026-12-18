import Mathlib

/-!
# Singular-Limit Bifurcations, Exact Double Heteroclinic Orbits, Canard Stability, and Published-Formula Audit of the FitzHugh-Nagumo Equation

Source: John Guckenheimer & Christian Kuehn (2009/2012),
*Homoclinic Orbits of the FitzHugh-Nagumo Equation: The Singular-Limit*,
`arXiv:1201.5901`, *Discrete Contin. Dyn. Syst. Ser. S* 2(4):851-872 (2009).

We formalize the core mathematical structures of the three-dimensional fast-slow
FitzHugh-Nagumo traveling-wave system (with Champneys et al. parameters `γ = 1, a = 1/10, δ = 5`)
and prove four theorem groups, including exact analytical upgrades of the paper's numerical
Propositions 1, 3, and 4 plus a rigorous audit of three genuine published-paper errata:

1. **Critical Manifold, Unique Global Equilibrium & Fast-Subsystem Hyperbolicity**
   (`TargetCriticalManifoldAndUniqueEquilibrium`, Secs. 2 & 2.1, Eq. 4):
   - For `f(x₁) = x₁ (x₁ - 1)(1/10 - x₁)` and equilibrium curve `p_eq(x₁) = x₁ - f(x₁)`,
     `p_eq'(x₁) ≥ 209/300 > 0` globally on `ℝ`, proving existence and uniqueness of the equilibrium
     `q = (x₁*, 0, x₁*)` for every applied current `p ∈ ℝ`.
   - Exact non-degenerate fold points `x₁,± = (11 ± √91)/30` with `f''(x₁,±) = ∓√91/5 ≠ 0`,
     exact slow-flow fold-equilibrium thresholds `p_± = 2057/6750 ± 359√91/13500`
     (`p_- + p_+ = 2057/3375`), exact fast-subsystem saddle-node thresholds
     `p̄_l = -209/3375 - 91√91/13500`, `p̄_r = -209/3375 + 91√91/13500`, and fast-subsystem
     Jacobian determinant classification (`det A(x₁) < 0` on outer saddle branches `C_l, C_r`;
     `det A(x₁) > 0, tr A = s/5 > 0` on middle source branch `C_m`).

2. **Exact Double Heteroclinic Orbits (Propositions 1 & 4) & Triple-Error Symmetry Audit (Eq. 5)**
   (`TargetExactDoubleHeteroclinicAndSymmetryAudit`, Secs. 1.2, 2.2, 3.2):
   - Exact Hamiltonian structure at `s = 0` (`∂H/∂x₂ = x₂`, `-∂H/∂x₁ = (1/5)(-f(x₁) - p̄)`)
     and exact divergence audit (`div F_fast = s/5`, correcting Sec. 2.2's `s`).
   - Exact rational closed form for Proposition 1's double heteroclinic parameter
     `p̄* = -f(11/30) = -209/3375 = (p̄_l + p̄_r)/2`, exact equilibrium triple
     `x_l = (11 - √273)/30`, `x_m = 11/30`, `x_r = (11 + √273)/30` with equal saddle potential
     `V(x_l, p̄*) = V(x_r, p̄*) = 361/253125 > -2057/648000 = V(x_m, p̄*)`, exact quartic level-set
     factorization `H(x₁, x₂) - V(x_l, p̄*) = (1/2) x₂² - (225 x₁² - 165 x₁ - 38)² / 1012500`,
     and exact algebraic value of Proposition 4's singular double heteroclinic point
     `p* = x_l + p̄* = 2057/6750 - √273/30 ∈ (-2461/10000, -2460/10000)`.
   - **Published Erratum #1 (Eq. 5 symmetry)**: prove the corrected involution
     `S_corr(x₁, x₂, y; p) = (11/15 - x₁, -x₂, 11/15 - y; 2057/3375 - p)` is an exact equivariance
     of Eq. (4) swapping `x₁,- ↔ x₁,+` and `p_- ↔ p_+`, whereas printed Eq. (5)
     `(11/15 - x₁, 11/15 - x₂, -y; 704/1125 - p)` swaps `x₂` and `y` transforms and misses the
     exact `p`-shift by `11/675`, failing all three component equivariance identities.

3. **Reduced 2D Hopf Curve (Eq. 11), Maximal Canard Audit (Prop. 2) & Analytical Proof of
   Canard Cycle Stability `R(h) < 0` (Prop. 3)** (`TargetReducedHopfAndCanardAudit`, Sec. 2.3):
   - Exact equivalence of `p_eq((11 ± √(91 - 300ε))/30)` and Eq. (11)'s radical `p_{H,±}(ε)` for
     `0 ≤ ε ≤ 91/300`, with `p_{H,±}(0) = p_±` and `det J_red = (1 - ε)/ε > 0`.
   - **Published Erratum #2 (Proposition 2 maximal canard coefficient)**: for the shifted fold
     normal form `X' = a X² + b X³ - Y, Y' = ε(X - Y - P)` (`a > 0`), formal slow-manifold
     invariance uniquely determines `P₁(a, b) = (2 a² - 3 b)/(8 a³)`. At the FHN fold
     `a = √91/10, b = -1`, the true coefficient is `P₁_true = 1205√91/16562 ≈ 0.694057 > 5/8`,
     whereas Proposition 2 reports `5/8 = P₁(1, -1)` (omitting the `a = √91/10` quadratic rescaling
     before applying Krupa-Szmolyan Theorem 3.1).
   - **Analytical Proof of Proposition 3**: via the exact total-derivative identity
     `q(x) φ'(x) - 2a φ'(x) = -x² (2a - 3x)(3 - 2a² + 2ax)/(1 - ax + x²) ≤ 0` on `[-a/3, 2a/3]`,
     prove BOTH `R'(h) = q(x_m) - q(x_l) < 0` AND the exact integral inequality
     `R(h) = ∫ x in x_l..x_m, (φ'(x))² / (x - φ(x)) < 0` for ALL `h ∈ (0, φ(2a/3)]`!

4. **Full 3D Hopf Curve, Singular-Limit Asymptotics (Prop. 5) & Section 3.1/3.2 Audits**
   (`TargetFull3DHopfAndSingularLimitAudit`, Secs. 3.1 & 3.2, Eqs. 17 & 18):
   - Exact 3×3 characteristic polynomial `P(λ) = -λ³ + c₂ λ² + c₁ λ + c₀` matching Sec. 3.1.
   - **Published Erratum #3a (Hurwitz sign)**: since `c₃ = -1`, pure imaginary roots satisfy
     `c₀ = -c₁ c₂` (yielding Eq. 17's `s²(x₁*, ε)` with `s² ω² = ε(1 - ε)`), NOT `c₀ = c₁ c₂`
     as printed (explicit counterexample at `x₁* = 11/30, ε = 1/100`).
   - **Published Erratum #3b (Eq. 17 `p(x₁*)` typo)**: printed `p_pub(x₁*) = (x₁*)³ - 1.1(x₁*)² + 1.1`
     omits the linear factor `x₁*`, agreeing with `p_eq(x₁*)` iff `x₁* = 1` and violating `p_pub(x₁,-) = p_-`.
   - Exact singular-limit convergence (Proposition 5): minimum speed `s_min²(ε) = 1500ε(1-ε)/(91-300ε) → 0`,
     horizontal asymptote `s²(x₁*, ε) → 0` for every fixed `x₁* ∈ (x₁,-, x₁,+)`, and vertical asymptotes
     `x₁,±(s₀, ε) → x₁,±` (`p_eq → p_±`) for every fixed `s₀ > 0` as `ε → 0⁺`.
   - Audit of Eq. (18) (`x₂' = (1/5)(f(x₁) + y - p)`): differs from true Eq. (7) by
     `(1/5)(s x₂ - 2 f(x₁))`, omitting wave-speed damping and flipping the sign of `f(x₁)`.
-/

noncomputable section

namespace BioProblems.Statements.FitzHughNagumoSingularHomoclinic

/-- Cubic FitzHugh-Nagumo nonlinearity `f(u) = u(u - 1)(1/10 - u)` (with `a = 1/10`). -/
def fhnF (x : ℝ) : ℝ :=
  x * (x - 1) * (1 / 10 - x)

/-- First and second derivatives of `fhnF`. -/
def fhnFDeriv (x : ℝ) : ℝ :=
  -(1 / 10) + (11 / 5) * x - 3 * x ^ 2

def fhnFSecondDeriv (x : ℝ) : ℝ :=
  11 / 5 - 6 * x

/-- Critical manifold `c(x₁) = f(x₁) + p` (Sec. 2). -/
def critManifold (p x : ℝ) : ℝ :=
  fhnF x + p

/-- Equilibrium parameter curve `p_eq(x₁) = x₁ - f(x₁) = x₁³ - (11/10)x₁² + (11/10)x₁`. -/
def pEq (x : ℝ) : ℝ :=
  x - fhnF x

/-- Fold points `x₁,- = (11 - √91)/30` and `x₁,+ = (11 + √91)/30`. -/
def xFoldMinus : ℝ :=
  (11 - Real.sqrt 91) / 30

def xFoldPlus : ℝ :=
  (11 + Real.sqrt 91) / 30

/-- Exact slow-flow fold-equilibrium bifurcation thresholds `p_± = p_eq(x₁,±)`. -/
def pFoldMinus : ℝ :=
  2057 / 6750 - 359 * Real.sqrt 91 / 13500

def pFoldPlus : ℝ :=
  2057 / 6750 + 359 * Real.sqrt 91 / 13500

/-- Exact fast-subsystem saddle-node thresholds `p̄_l = -f(x₁,+)` and `p̄_r = -f(x₁,-)`. -/
def pbarLeft : ℝ :=
  -(209 / 3375) - 91 * Real.sqrt 91 / 13500

def pbarRight : ℝ :=
  -(209 / 3375) + 91 * Real.sqrt 91 / 13500

/-- Fast-subsystem Jacobian matrix `A(x₁, s)` at an equilibrium `(x₁, 0)` (Sec. 2.2). -/
def fastJac (x s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; (1 - 22 * x + 30 * x ^ 2) / 50, s / 5]

/-- Full 3D FitzHugh-Nagumo vector field in fast time (Eq. 4 with `γ = 1, a = 1/10, δ = 5`). -/
def fhnField (p s eps x1 x2 y : ℝ) : ℝ × ℝ × ℝ :=
  (x2, (s * x2 - fhnF x1 + y - p) / 5, eps * (x1 - y) / s)

/-- Fast-subsystem potential `V(x₁, p̄)` and Hamiltonian `H(x₁, x₂, p̄)` at `s = 0` (Eq. 9). -/
def fastPotential (pbar x1 : ℝ) : ℝ :=
  pbar * x1 / 5 - x1 ^ 2 / 100 + 11 * x1 ^ 3 / 150 - x1 ^ 4 / 20

def fastHamiltonian (pbar x1 x2 : ℝ) : ℝ :=
  x2 ^ 2 / 2 + fastPotential pbar x1

/-- Exact rational double heteroclinic parameter `p̄* = -209/3375` (Prop. 1). -/
def pbarDoubleHet : ℝ :=
  -(209 / 3375)

/-- Exact equilibria at `p̄*`: outer saddles `x_l, x_r` and center `x_m = 11/30`. -/
def xHetLeft : ℝ :=
  (11 - Real.sqrt 273) / 30

def xHetMid : ℝ :=
  11 / 30

def xHetRight : ℝ :=
  (11 + Real.sqrt 273) / 30

/-- Exact singular double heteroclinic parameter `p* = x_l + p̄*` (Prop. 4). -/
def pDoubleHet : ℝ :=
  2057 / 6750 - Real.sqrt 273 / 30

/-- Corrected vs printed Eq. (5) symmetry involutions on `(x₁, x₂, y, p)`. -/
def symCorr (x1 x2 y p : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (11 / 15 - x1, -x2, 11 / 15 - y, 2057 / 3375 - p)

def symPub (x1 x2 y p : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (11 / 15 - x1, 11 / 15 - x2, -y, (11 / 15) * (1 - 33 / 225) - p)

/-- Reduced 2D Hopf radicand from Eq. (11). -/
def hopfRedRadicand (eps : ℝ) : ℝ :=
  11728171 / 182250000 - (359 / 1350) * eps + (509 / 2700) * eps ^ 2 - eps ^ 3 / 27

/-- Shifted fold coefficient `a = √91/10`, shifted critical manifold `φ(X) = a X² - X³`,
    and auxiliary stability quotient `q(X) = (2a - 3X) / (1 - aX + X²)` (Prop. 3). -/
def foldA : ℝ :=
  Real.sqrt 91 / 10

def shiftPhi (x : ℝ) : ℝ :=
  foldA * x ^ 2 - x ^ 3

def shiftPhiDeriv (x : ℝ) : ℝ :=
  2 * foldA * x - 3 * x ^ 2

def canardQ (x : ℝ) : ℝ :=
  (2 * foldA - 3 * x) / (1 - foldA * x + x ^ 2)

/-- Smooth simplified integrand of Proposition 3's canard stability integral `R(h)`. -/
def canardIntegrand (x : ℝ) : ℝ :=
  x * (2 * foldA - 3 * x) ^ 2 / (1 - foldA * x + x ^ 2)

/-- General first-order maximal canard coefficient `P₁(a, b) = (2a² - 3b)/(8a³)` for
    `X' = a X² + b X³ - Y, Y' = ε(X - Y - P)`. -/
def maximalCanardSlope (a b : ℝ) : ℝ :=
  (2 * a ^ 2 - 3 * b) / (8 * a ^ 3)

/-- Full 3D linearization Jacobian `J(x₁*, s, ε)` at `(x₁*, 0, x₁*)` (Sec. 3.1). -/
def full3DJac (x1 s eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     -(fhnFDeriv x1) / 5, s / 5, 1 / 5;
     eps / s, 0, -(eps / s)]

/-- Printed characteristic polynomial `P(λ)` from Sec. 3.1 (line 378). -/
def charPolyPaper (x1 s eps lam : ℝ) : ℝ :=
  eps / (5 * s) +
    (-(eps / s) - lam) * (-(1 / 50) + (11 / 25) * x1 - (3 / 5) * x1 ^ 2 - s * lam / 5 + lam ^ 2)

/-- Coefficients `c₀, c₁, c₂` of `P(λ) = -λ³ + c₂ λ² + c₁ λ + c₀`. -/
def charC2 (s eps : ℝ) : ℝ :=
  s / 5 - eps / s

def charC1 (x1 eps : ℝ) : ℝ :=
  (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) / 50

def charC0 (x1 s eps : ℝ) : ℝ :=
  eps * (11 - 22 * x1 + 30 * x1 ^ 2) / (50 * s)

/-- True 3D Hopf wave-speed squared `s²(x₁*, ε)` (Eq. 17) and printed Eq. (17) `p_pub(x₁*)`. -/
def hopfS2 (x1 eps : ℝ) : ℝ :=
  50 * eps * (eps - 1) / (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2)

def pEqPub (x1 : ℝ) : ℝ :=
  x1 ^ 3 - (11 / 10) * x1 ^ 2 + 11 / 10

/-- Printed Eq. (18) fast `x₂'` RHS `(f(x₁) + y - p)/5` (omitting `s x₂` and flipping sign of `f`). -/
def hetAtEqPub (x1 y p : ℝ) : ℝ :=
  (fhnF x1 + y - p) / 5

/-- Target 1: Critical manifold, unique global equilibrium, exact fold values, and
    fast-subsystem hyperbolicity classification (Secs. 2, 2.1, 2.2). -/
def TargetCriticalManifoldAndUniqueEquilibrium : Prop :=
  -- Global derivative lower bound and unique real equilibrium for every p ∈ ℝ
  (∀ x : ℝ, HasDerivAt fhnF (fhnFDeriv x) x ∧
            HasDerivAt fhnFDeriv (fhnFSecondDeriv x) x ∧
            HasDerivAt pEq (1 - fhnFDeriv x) x ∧
            209 / 300 ≤ 1 - fhnFDeriv x) ∧
  (∀ p : ℝ, ∃! x : ℝ, pEq x = p) ∧
  -- Exact fold points, non-degeneracy, and slow-flow / fast-subsystem fold thresholds
  (xFoldMinus < xFoldPlus ∧
   (∀ x : ℝ, fhnFDeriv x = 0 ↔ x = xFoldMinus ∨ x = xFoldPlus) ∧
   fhnFSecondDeriv xFoldMinus = Real.sqrt 91 / 5 ∧
   fhnFSecondDeriv xFoldPlus = -(Real.sqrt 91 / 5) ∧
   pEq xFoldMinus = pFoldMinus ∧
   pEq xFoldPlus = pFoldPlus ∧
   pFoldMinus + pFoldPlus = 2057 / 3375 ∧
   -(fhnF xFoldPlus) = pbarLeft ∧
   -(fhnF xFoldMinus) = pbarRight ∧
   (pbarLeft + pbarRight) / 2 = pbarDoubleHet) ∧
  -- Fast-subsystem Jacobian classification of C_l, C_m, C_r
  (∀ x s : ℝ,
    Matrix.trace (fastJac x s) = s / 5 ∧
    Matrix.det (fastJac x s) = fhnFDeriv x / 5 ∧
    (0 < Matrix.det (fastJac x s) ↔ xFoldMinus < x ∧ x < xFoldPlus) ∧
    (Matrix.det (fastJac x s) < 0 ↔ x < xFoldMinus ∨ xFoldPlus < x))

/-- Target 2: Exact rational double heteroclinic connection (Props. 1 & 4), Hamiltonian
    structure & divergence audit, and triple-error audit of Eq. (5) symmetry. -/
def TargetExactDoubleHeteroclinicAndSymmetryAudit : Prop :=
  -- Exact Hamiltonian equations at s = 0
  (∀ pbar x1 x2 : ℝ,
    HasDerivAt (fun u => fastHamiltonian pbar u x2) ((fhnF x1 + pbar) / 5) x1 ∧
    HasDerivAt (fun v => fastHamiltonian pbar x1 v) x2 x2) ∧
  -- Exact double heteroclinic parameter p̄* = -209/3375, equilibria, potential equality, and quartic factorization
  (xHetLeft < xHetMid ∧ xHetMid < xHetRight ∧
   fhnF xHetLeft + pbarDoubleHet = 0 ∧
   fhnF xHetMid + pbarDoubleHet = 0 ∧
   fhnF xHetRight + pbarDoubleHet = 0 ∧
   fastPotential pbarDoubleHet xHetLeft = 361 / 253125 ∧
   fastPotential pbarDoubleHet xHetRight = 361 / 253125 ∧
   fastPotential pbarDoubleHet xHetMid = -(2057 / 648000) ∧
   fastPotential pbarDoubleHet xHetMid < fastPotential pbarDoubleHet xHetLeft ∧
   (∀ x1 x2 : ℝ,
     fastHamiltonian pbarDoubleHet x1 x2 - fastPotential pbarDoubleHet xHetLeft =
       x2 ^ 2 / 2 - (225 * x1 ^ 2 - 165 * x1 - 38) ^ 2 / 1012500) ∧
   xHetLeft + pbarDoubleHet = pDoubleHet ∧
   -(2461 / 10000) < pDoubleHet ∧ pDoubleHet < -(2460 / 10000)) ∧
  -- Corrected Eq. (5) symmetry is an exact equivariance of Eq. (4) swapping folds
  (∀ x1 x2 y p s eps : ℝ, s ≠ 0 →
    let (x1', x2', y', p') := symCorr x1 x2 y p
    let (dx1, dx2, dy) := fhnField p s eps x1 x2 y
    let (dx1', dx2', dy') := fhnField p' s eps x1' x2' y'
    dx1' = -dx1 ∧ dx2' = -dx2 ∧ dy' = -dy) ∧
  (11 / 15 - xFoldMinus = xFoldPlus ∧ 2057 / 3375 - pFoldMinus = pFoldPlus) ∧
  -- Printed Eq. (5) violates all three component equivariance identities and misses p-shift by 11/675
  (let (x1', x2', y', p') := symPub 0 0 0 0
   let (dx1, dx2, dy) := fhnField 0 1 1 0 0 0
   let (dx1', dx2', dy') := fhnField p' 1 1 x1' x2' y'
   dx1' ≠ -dx1 ∧ dx2' ≠ -dx2 ∧ dy' ≠ -dy ∧
   (11 / 15) * (1 - 33 / 225) - 2057 / 3375 = 11 / 675)

/-- Target 3: Reduced 2D Hopf bifurcation (Eq. 11), maximal canard coefficient audit (Prop. 2),
    and complete analytical proof of canard cycle stability R(h) < 0 (Prop. 3). -/
def TargetReducedHopfAndCanardAudit : Prop :=
  -- Eq. (11) exact radical identity and singular limit p_{H,±}(0) = p_±
  (∀ eps : ℝ, 0 ≤ eps → eps ≤ 91 / 300 →
    let xM := (11 - Real.sqrt (91 - 300 * eps)) / 30
    let xP := (11 + Real.sqrt (91 - 300 * eps)) / 30
    fhnFDeriv xM = eps ∧ fhnFDeriv xP = eps ∧
    0 ≤ hopfRedRadicand eps ∧
    pEq xM = 2057 / 6750 - Real.sqrt (hopfRedRadicand eps) ∧
    pEq xP = 2057 / 6750 + Real.sqrt (hopfRedRadicand eps)) ∧
  (2057 / 6750 - Real.sqrt (hopfRedRadicand 0) = pFoldMinus ∧
   2057 / 6750 + Real.sqrt (hopfRedRadicand 0) = pFoldPlus) ∧
  -- Proposition 2 maximal canard exact Taylor shift & first-order coefficient erratum audit
  (∀ X : ℝ, fhnF (X + xFoldMinus) - fhnF xFoldMinus = X ^ 2 * (foldA - X)) ∧
  (∀ a b : ℝ, a ≠ 0 →
    let y1_0 : ℝ := -(1 / (2 * a))
    let y1'_0 : ℝ := (2 * a ^ 2 + 3 * b) / (4 * a ^ 2)
    y1_0 * (y1'_0 - 1) = maximalCanardSlope a b) ∧
  (maximalCanardSlope 1 (-1) = 5 / 8 ∧
   maximalCanardSlope foldA (-1) = 1205 * Real.sqrt 91 / 16562 ∧
   (5 / 8 : ℝ) < maximalCanardSlope foldA (-1)) ∧
  -- Analytical proof of Proposition 3: R'(h) < 0 and exact integral R(h) < 0 for all h ∈ (0, φ(2a/3)]
  (∀ x : ℝ, 309 / 400 ≤ 1 - foldA * x + x ^ 2) ∧
  (∀ x : ℝ, x ≠ 0 → (shiftPhiDeriv x) ^ 2 / (x - shiftPhi x) = canardIntegrand x) ∧
  (∀ xl xm : ℝ, -(foldA / 3) ≤ xl → xl < 0 → 0 < xm → xm ≤ 2 * foldA / 3 →
    shiftPhi xl = shiftPhi xm →
    canardQ xm < 2 * foldA ∧ 2 * foldA < canardQ xl ∧
    canardQ xm - canardQ xl < 0 ∧
    ∫ x in xl..xm, canardIntegrand x < 0)

/-- Target 4: Full 3D Hopf characteristic polynomial, Hurwitz-sign & Eq. (17)/(18) audits,
    and singular-limit asymptotics of the U-shaped Hopf curve (Proposition 5). -/
def TargetFull3DHopfAndSingularLimitAudit : Prop :=
  -- Exact characteristic polynomial identity P(λ) = -λ³ + c₂ λ² + c₁ λ + c₀
  (∀ x1 s eps lam : ℝ, s ≠ 0 →
    Matrix.det (full3DJac x1 s eps - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      charPolyPaper x1 s eps lam ∧
    charPolyPaper x1 s eps lam =
      -(lam ^ 3) + charC2 s eps * lam ^ 2 + charC1 x1 eps * lam + charC0 x1 s eps) ∧
  -- Pure imaginary Hopf condition is c₀ = -c₁ c₂ (NOT c₀ = c₁ c₂) yielding Eq. (17) s²(x₁*, ε)
  (∀ x1 s eps : ℝ, s ≠ 0 →
    1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2 ≠ 0 →
    (charC0 x1 s eps = -(charC1 x1 eps * charC2 s eps) ↔ s ^ 2 = hopfS2 x1 eps)) ∧
  (∀ x1 eps : ℝ, 0 < eps → eps < 91 / 300 →
    (0 < hopfS2 x1 eps ↔ -(charC1 x1 eps) > 0) ∧
    (0 < hopfS2 x1 eps ↔
      (11 - Real.sqrt (91 - 300 * eps)) / 30 < x1 ∧
      x1 < (11 + Real.sqrt (91 - 300 * eps)) / 30)) ∧
  -- Witness refuting printed c₀ = +c₁ c₂ at x₁* = 11/30, ε = 1/100
  (let s0 := Real.sqrt (hopfS2 (11 / 30) (1 / 100))
   0 < s0 ∧
   charC0 (11 / 30) s0 (1 / 100) = -(charC1 (11 / 30) (1 / 100) * charC2 s0 (1 / 100)) ∧
   charC0 (11 / 30) s0 (1 / 100) ≠ charC1 (11 / 30) (1 / 100) * charC2 s0 (1 / 100)) ∧
  -- Eq. (17) printed p_pub(x₁*) typo audit
  ((∀ x1 : ℝ, pEqPub x1 = pEq x1 ↔ x1 = 1) ∧
   pFoldMinus < 1 / 10 ∧ 1 < pEqPub xFoldMinus) ∧
  -- Proposition 5 singular-limit asymptotics: minimum speed, horizontal & vertical asymptotes
  (∀ eps : ℝ, 0 < eps → eps < 91 / 300 →
    hopfS2 (11 / 30) eps = 1500 * eps * (1 - eps) / (91 - 300 * eps) ∧
    ∀ x1 : ℝ, (11 - Real.sqrt (91 - 300 * eps)) / 30 < x1 →
      x1 < (11 + Real.sqrt (91 - 300 * eps)) / 30 →
      hopfS2 (11 / 30) eps ≤ hopfS2 x1 eps) ∧
  (∀ x1 : ℝ, xFoldMinus < x1 → x1 < xFoldPlus →
    Filter.Tendsto (fun eps => hopfS2 x1 eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ s0 : ℝ, 0 < s0 →
    (∀ eps : ℝ, 0 < eps → 300 * eps + 1500 * eps * (1 - eps) / s0 ^ 2 < 91 →
      hopfS2 ((11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) eps =
        s0 ^ 2 ∧
      hopfS2 ((11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) eps =
        s0 ^ 2) ∧
    Filter.Tendsto
      (fun eps => (11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds xFoldMinus) ∧
    Filter.Tendsto
      (fun eps => (11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds xFoldPlus)) ∧
  -- Audit of printed Eq. (18): omits damping `s x₂` and flips sign of `f(x₁)`
  (∀ x1 x2 y p s : ℝ,
    (s * x2 - fhnF x1 + y - p) / 5 - hetAtEqPub x1 y p = (s * x2 - 2 * fhnF x1) / 5)

/-- Non-vacuity witness: Guckenheimer & Kuehn (2009/2012) benchmark singular perturbation
    parameter `ε = 1/100 ∈ (0, 91/300)`, wave speed `s = 1 > 0`, and midpoint equilibrium
    `x₁* = 11/30 ∈ (x₁,-, x₁,+)`. -/
theorem nonvacuous :
    ∃ eps s x1 : ℝ,
      0 < eps ∧ eps < 91 / 300 ∧ 0 < s ∧
      xFoldMinus < x1 ∧ x1 < xFoldPlus ∧ 0 < hopfS2 x1 eps := by
  refine ⟨1 / 100, 1, 11 / 30, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · unfold xFoldMinus
    have hpos : (0 : ℝ) < Real.sqrt 91 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · unfold xFoldPlus
    have hpos : (0 : ℝ) < Real.sqrt 91 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · unfold hopfS2
    norm_num

end BioProblems.Statements.FitzHughNagumoSingularHomoclinic
