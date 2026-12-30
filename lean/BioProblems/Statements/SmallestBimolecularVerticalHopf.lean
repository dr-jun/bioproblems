import Mathlib

/-!
# The Smallest Bimolecular Mass-Action System with a Vertical Andronov-Hopf Bifurcation

Formal specification for Murad Banaji, Balazs Boros, and Josef Hofbauer (2023),
*Applied Mathematics Letters* 143:108671 (DOI:10.1016/j.aml.2023.108671), arXiv:2210.06119.
Encodes the three-species four-reaction rank-3 bimolecular mass-action system
(`1_summary.tex` L11-L16 `eq:ode`, `ivanova_rank3.tex` L3-L14), unique positive equilibrium
and Routh-Hurwitz spectral trichotomy across `k1 = k2 + k3` (`3_analysis.tex` L6-L23),
first integral `V(x,y,z)`, global analytic diffeomorphism `Psi <-> Psi^{-1}`, decoupled
Hamiltonian `(p,q)` subsystem `H(p,q)` (`3_analysis.tex` L28-L72 `thm:main`(i), `eq:Psi`,
`eq:ode_pqr`), invariant `r`-axis stable manifold and uniform exponential fiber contraction
on Hamiltonian cylinders (`3_analysis.tex` L34-L35, L72-L100 `thm:main`(ii)-(iii),
`eq:partialbound`, `eq:contraction_flow`), boundary trap `yz <= 2*k4/k3`, unique complete
Gaussian-Mills solution on the `x = 0` facet, and nonexistence of complete nonnegative
solutions on `y = 0` and `z = 0` (`3_analysis.tex` L120-L163 `thm:intersect_boundary`,
`eq:ode_yz_facet`, `eq:facet_solution`), plus comparative rank-2/rank-3 mass-action
vertical-Hopf systems (`2_context.tex` L3-L21, `lotka_ivanova.tex`, `may_leonard.tex`).
-/

open MeasureTheory

namespace BioProblems.SmallestBimolecularVerticalHopf

/-- Mass-action ODE vector field for the 3-species 4-reaction bimolecular network
    (`1_summary.tex` L11-L16, `eq:ode`; `ivanova_rank3.tex` L3-L14). -/
def odeX (k1 k2 x y z : ℝ) : ℝ := x * (k1 * z - k2 * y)
def odeY (k2 k3 x y z : ℝ) : ℝ := y * (k2 * x - k3 * z)
def odeZ (k1 k3 k4 x y z : ℝ) : ℝ := z * (-k3 * y - k1 * x) + 2 * k4

/-- Unique positive equilibrium `(x*, y*, z*)` (`3_analysis.tex` L6-L9). -/
noncomputable def eqX (k1 k2 k3 k4 : ℝ) : ℝ := Real.sqrt (k3 * k4 / (k1 * k2))
noncomputable def eqY (k1 k2 k3 k4 : ℝ) : ℝ := Real.sqrt (k1 * k4 / (k2 * k3))
noncomputable def eqZ (k1 k2 k3 k4 : ℝ) : ℝ := Real.sqrt (k2 * k4 / (k1 * k3))

/-- Jacobian matrix `J` of `eq:ode` at `(x*, y*, z*)` (`3_analysis.tex` L10-L15). -/
noncomputable def eqJacobian (k1 k2 k3 k4 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let xs := eqX k1 k2 k3 k4
  let ys := eqY k1 k2 k3 k4
  let zs := eqZ k1 k2 k3 k4
  !![0, -k2 * xs, k1 * xs;
     k2 * ys, 0, -k3 * ys;
     -k1 * zs, -k3 * zs, -k3 * ys - k1 * xs]

/-- Characteristic polynomial coefficients `a2, a1, a0` of `J` (`3_analysis.tex` L11-L14). -/
noncomputable def charA2 (k1 k2 k3 k4 : ℝ) : ℝ := 2 * Real.sqrt (k1 * k3 * k4 / k2)
def charA1 (k1 k2 k3 k4 : ℝ) : ℝ := (k1 + k2 - k3) * k4
noncomputable def charA0 (k1 k2 k3 k4 : ℝ) : ℝ := 4 * Real.sqrt (k1 * k2 * k3 * k4 ^ 3)

/-- Complex characteristic polynomial `lam^3 + a2*lam^2 + a1*lam + a0` (`3_analysis.tex` L10-L14). -/
noncomputable def charPolyC (k1 k2 k3 k4 : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 3 + (charA2 k1 k2 k3 k4 : ℂ) * lam ^ 2 +
    (charA1 k1 k2 k3 k4 : ℂ) * lam + (charA0 k1 k2 k3 k4 : ℂ)

/-- Constant of motion `V(x,y,z)` on `k1 = k2 + k3` (`3_analysis.tex` L30-L33, `thm:main`(i)). -/
noncomputable def firstIntegralV (k2 k4 x y z : ℝ) : ℝ :=
  k2 / 2 * (x - y + z) ^ 2 + 2 * k2 * x * y - 2 * k4 * Real.log (x * y)

/-- Auxiliary scale parameter `alpha = sqrt(k1*k3*k4/k2)` (`3_analysis.tex` L58). -/
noncomputable def alphaParam (k1 k2 k3 k4 : ℝ) : ℝ := Real.sqrt (k1 * k3 * k4 / k2)

/-- Analytic diffeomorphism `Psi : {(x,y,z) | x > 0, y > 0} -> R^3` (`3_analysis.tex` L45-L50, `eq:Psi`). -/
noncomputable def psiMap (k1 k2 k3 k4 x y z : ℝ) : ℝ × ℝ × ℝ :=
  (x - y + z,
   Real.log x + Real.log y - Real.log (k4 / k2),
   -Real.log x + Real.log (Real.sqrt (k3 * k4 / (k1 * k2))))

/-- Inverse diffeomorphism `Psi^{-1} : R^3 -> {(x,y,z) | x > 0, y > 0}` (`3_analysis.tex` L52-L58). -/
noncomputable def psiInv (k1 k2 k3 k4 p q r : ℝ) : ℝ × ℝ × ℝ :=
  let a := alphaParam k1 k2 k3 k4
  (a / k1 * Real.exp (-r),
   a / k3 * Real.exp (q + r),
   p - a / k1 * Real.exp (-r) + a / k3 * Real.exp (q + r))

/-- Transformed ODE vector field in `(p,q,r)` at `k1 = k2 + k3` (`3_analysis.tex` L60-L66, `eq:ode_pqr`). -/
noncomputable def pqrP (k4 q : ℝ) : ℝ := -2 * k4 * (Real.exp q - 1)
def pqrQ (k2 p : ℝ) : ℝ := k2 * p
noncomputable def pqrR (k1 k2 k3 k4 p q r : ℝ) : ℝ :=
  -k1 * p + alphaParam k1 k2 k3 k4 * (Real.exp (-r) - Real.exp (q + r))

/-- Hamiltonian `H(p,q)` of the decoupled `(p,q)` subsystem (`3_analysis.tex` L68-L70). -/
noncomputable def hamiltonianH (k2 k4 p q : ℝ) : ℝ :=
  k2 / 2 * p ^ 2 + 2 * k4 * (Real.exp q - q - 1)

/-- Closed-form flow along the invariant `r`-axis (`p = 0, q = 0`) of `eq:ode_pqr` (`3_analysis.tex` L72-L73). -/
noncomputable def rAxisFlow (a r0 t : ℝ) : ℝ :=
  let c := (Real.exp r0 - 1) / (Real.exp r0 + 1)
  Real.log ((1 + c * Real.exp (-2 * a * t)) / (1 - c * Real.exp (-2 * a * t)))

/-- Standard Gaussian density `phi(tau)` and CDF `Phi(tau) = int_{-infty}^tau phi(s) ds`
    (`3_analysis.tex` L121-L125, `thm:intersect_boundary`). -/
noncomputable def stdNormalPdf (tau : ℝ) : ℝ :=
  Real.exp (-(tau ^ 2) / 2) / Real.sqrt (2 * Real.pi)

noncomputable def stdNormalCdf (tau : ℝ) : ℝ :=
  ∫ s in Set.Iic tau, stdNormalPdf s

/-- Parametric family of solutions on the rescaled `x = 0` facet `G1` (`3_analysis.tex` L146-L151, `eq:facet_solution`). -/
noncomputable def facetSolY (C tau : ℝ) : ℝ :=
  stdNormalPdf tau / (stdNormalCdf tau + C)

noncomputable def facetSolZ (C tau : ℝ) : ℝ :=
  stdNormalPdf tau / (stdNormalCdf tau + C) + tau

/-- First three columns of the stoichiometric matrix of `eq:ntw` (`ivanova_rank3.tex` L3-L14). -/
def stoichSubmatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0;
     0, 1, -1;
     -1, 0, -1]

/-- May-Leonard 9-reaction cyclic bimolecular ODE (`2_context.tex` L14-L19, `may_leonard.tex` L25-L27). -/
def mayLeonardX (a b gam x y : ℝ) : ℝ := x * (gam - b * x - a * y)
def mayLeonardY (a b gam y z : ℝ) : ℝ := y * (gam - b * y - a * z)
def mayLeonardZ (a b gam z x : ℝ) : ℝ := z * (gam - b * z - a * x)

/-- Jacobian of the May-Leonard system at `(gam/(a+b), gam/(a+b), gam/(a+b))`. -/
noncomputable def mayLeonardJacobian (a b gam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := gam / (a + b)
  !![-b * s, -a * s, 0;
     0, -b * s, -a * s;
     -a * s, 0, -b * s]

/-- Statement 1: Unique positive equilibrium `(x*, y*, z*)`, exact Jacobian characteristic
    polynomial `lam^3 + a2*lam^2 + a1*lam + a0`, Routh-Hurwitz invariant
    `a2*a1 - a0 = 2*sqrt(k1*k3*k4^3/k2)*(k1 - k2 - k3)`, and complete complex spectral
    trichotomy across `k1 = k2 + k3` (`1_summary.tex` L11-L16, `3_analysis.tex` L6-L23). -/
def StatementEquilibriumAndRouthHurwitz : Prop :=
  ∀ k1 k2 k3 k4 : ℝ, 0 < k1 → 0 < k2 → 0 < k3 → 0 < k4 →
    let xs := eqX k1 k2 k3 k4
    let ys := eqY k1 k2 k3 k4
    let zs := eqZ k1 k2 k3 k4
    (0 < xs ∧ 0 < ys ∧ 0 < zs ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        (odeX k1 k2 x y z = 0 ∧ odeY k2 k3 x y z = 0 ∧ odeZ k1 k3 k4 x y z = 0 ↔
         x = xs ∧ y = ys ∧ z = zs)) ∧
      xs * ys = k4 / k2 ∧
      (xs - ys + zs = 0 ↔ k1 = k2 + k3)) ∧
    (∀ lam : ℝ,
      (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - eqJacobian k1 k2 k3 k4).det =
        lam ^ 3 + charA2 k1 k2 k3 k4 * lam ^ 2 + charA1 k1 k2 k3 k4 * lam + charA0 k1 k2 k3 k4) ∧
    (0 < charA2 k1 k2 k3 k4 ∧ 0 < charA0 k1 k2 k3 k4 ∧
      charA2 k1 k2 k3 k4 * charA1 k1 k2 k3 k4 - charA0 k1 k2 k3 k4 =
        2 * Real.sqrt (k1 * k3 * k4 ^ 3 / k2) * (k1 - k2 - k3)) ∧
    (k2 + k3 < k1 → ∀ lam : ℂ, charPolyC k1 k2 k3 k4 lam = 0 → lam.re < 0) ∧
    (k1 = k2 + k3 → ∀ lam : ℂ,
      charPolyC k1 k2 k3 k4 lam =
        (lam + (charA2 k1 k2 k3 k4 : ℂ)) * (lam ^ 2 + ((2 * k2 * k4 : ℝ) : ℂ))) ∧
    (k1 < k2 + k3 → ∃ lam : ℂ, charPolyC k1 k2 k3 k4 lam = 0 ∧ 0 < lam.re)

/-- Statement 2: Exact general Lie derivative of `V`, trajectory conservation at `k1 = k2 + k3`
    (`thm:main`(i)), global two-sided analytic diffeomorphism `Psi <-> Psi^{-1}` (`eq:Psi`),
    pushforward ODE `eq:ode_pqr`, canonical Hamiltonian structure of `H(p,q)`, and exact
    constant offset `V - H = 2*k4*(log(k2/k4) + 1)` (`3_analysis.tex` L28-L72). -/
def StatementFirstIntegralAndDiffeomorphism : Prop :=
  ∀ k1 k2 k3 k4 : ℝ, 0 < k1 → 0 < k2 → 0 < k3 → 0 < k4 →
    (∀ x y z : ℝ, 0 < x → 0 < y →
      (k2 * (x - y + z) + 2 * k2 * y - 2 * k4 / x) * odeX k1 k2 x y z +
      (-k2 * (x - y + z) + 2 * k2 * x - 2 * k4 / y) * odeY k2 k3 x y z +
      (k2 * (x - y + z)) * odeZ k1 k3 k4 x y z =
        2 * z * (k2 * x * y - k4) * (k1 - k2 - k3)) ∧
    (k1 = k2 + k3 →
      ∀ (x y z : ℝ → ℝ),
        (∀ t, 0 < x t) → (∀ t, 0 < y t) →
        (∀ t, HasDerivAt x (odeX k1 k2 (x t) (y t) (z t)) t) →
        (∀ t, HasDerivAt y (odeY k2 k3 (x t) (y t) (z t)) t) →
        (∀ t, HasDerivAt z (odeZ k1 k3 k4 (x t) (y t) (z t)) t) →
        ∀ t : ℝ, firstIntegralV k2 k4 (x t) (y t) (z t) = firstIntegralV k2 k4 (x 0) (y 0) (z 0)) ∧
    (∀ x y z : ℝ, 0 < x → 0 < y →
      let (p, q, r) := psiMap k1 k2 k3 k4 x y z
      psiInv k1 k2 k3 k4 p q r = (x, y, z)) ∧
    (∀ p q r : ℝ,
      let (x, y, z) := psiInv k1 k2 k3 k4 p q r
      0 < x ∧ 0 < y ∧ psiMap k1 k2 k3 k4 x y z = (p, q, r)) ∧
    (k1 = k2 + k3 →
      psiMap k1 k2 k3 k4 (eqX k1 k2 k3 k4) (eqY k1 k2 k3 k4) (eqZ k1 k2 k3 k4) = (0, 0, 0) ∧
      (∀ p q r : ℝ,
        let (x, y, z) := psiInv k1 k2 k3 k4 p q r
        let dx := odeX k1 k2 x y z
        let dy := odeY k2 k3 x y z
        let dz := odeZ k1 k3 k4 x y z
        dx - dy + dz = pqrP k4 q ∧
        dx / x + dy / y = pqrQ k2 p ∧
        -(dx / x) = pqrR k1 k2 k3 k4 p q r) ∧
      (∀ p q : ℝ,
        HasDerivAt (fun u => hamiltonianH k2 k4 u q) (pqrQ k2 p) p ∧
        HasDerivAt (fun v => hamiltonianH k2 k4 p v) (-(pqrP k4 q)) q ∧
        0 ≤ hamiltonianH k2 k4 p q ∧
        (hamiltonianH k2 k4 p q = 0 ↔ p = 0 ∧ q = 0)) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y →
        let (p, q, _) := psiMap k1 k2 k3 k4 x y z
        firstIntegralV k2 k4 x y z - hamiltonianH k2 k4 p q =
          2 * k4 * (Real.log (k2 / k4) + 1)))

/-- Statement 3: Stable manifold equivalence and closed-form convergent `r`-axis flow
    (`thm:main`(ii), `3_analysis.tex` L34-L35, L72-L73), uniform vertical derivative bound
    `eq:partialbound` (`3_analysis.tex` L90-L92), trapping cylinder bounds, and exact
    exponential fiber contraction `eq:contraction_flow` (`3_analysis.tex` L83-L100). -/
def StatementStableManifoldAndCylinderContraction : Prop :=
  ∀ k2 k3 k4 : ℝ, 0 < k2 → 0 < k3 → 0 < k4 →
    let k1 := k2 + k3
    let a := alphaParam k1 k2 k3 k4
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x - y + z = 0 ∧ x * y = k4 / k2 ↔
       0 < x ∧ 0 < y ∧
         (psiMap k1 k2 k3 k4 x y z).1 = 0 ∧
         (psiMap k1 k2 k3 k4 x y z).2.1 = 0 ∧
         Real.log (k3 / k1) / 2 ≤ (psiMap k1 k2 k3 k4 x y z).2.2)) ∧
    (∀ r0 : ℝ,
      rAxisFlow a r0 0 = r0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (rAxisFlow a r0) (pqrR k1 k2 k3 k4 0 0 (rAxisFlow a r0 t)) t) ∧
      Filter.Tendsto (rAxisFlow a r0) Filter.atTop (nhds 0) ∧
      (Real.log (k3 / k1) / 2 ≤ r0 → ∀ t : ℝ, 0 ≤ t → Real.log (k3 / k1) / 2 ≤ rAxisFlow a r0 t)) ∧
    (∀ p q r : ℝ,
      HasDerivAt (fun s => pqrR k1 k2 k3 k4 p q s) (-a * (Real.exp (-r) + Real.exp (q + r))) r ∧
      -a * (Real.exp (-r) + Real.exp (q + r)) ≤ -2 * a * Real.exp (q / 2)) ∧
    (∀ L : ℝ, 0 < L →
      ∃ qLow qHigh rLow rHigh : ℝ,
        qLow < 0 ∧ 0 < qHigh ∧ rLow < 0 ∧ 0 < rHigh ∧
        hamiltonianH k2 k4 0 qLow = L ∧ hamiltonianH k2 k4 0 qHigh = L ∧
        (∀ p q : ℝ, hamiltonianH k2 k4 p q = L →
          qLow ≤ q ∧ q ≤ qHigh ∧ |p| ≤ Real.sqrt (2 * L / k2)) ∧
        (∀ p q r : ℝ, hamiltonianH k2 k4 p q = L →
          (rHigh < r → pqrR k1 k2 k3 k4 p q r < 0) ∧
          (r < rLow → 0 < pqrR k1 k2 k3 k4 p q r)) ∧
        (∀ (p q r1 r2 : ℝ → ℝ),
          (∀ t, 0 ≤ t → hamiltonianH k2 k4 (p t) (q t) = L) →
          (∀ t, 0 ≤ t → HasDerivAt r1 (pqrR k1 k2 k3 k4 (p t) (q t) (r1 t)) t) →
          (∀ t, 0 ≤ t → HasDerivAt r2 (pqrR k1 k2 k3 k4 (p t) (q t) (r2 t)) t) →
          ∀ t : ℝ, 0 ≤ t →
            |r2 t - r1 t| ≤ Real.exp (-(2 * a * Real.exp (qLow / 2)) * t) * |r2 0 - r1 0|))

/-- Statement 4: Boundary product trap `yz <= 2*k4/k3`, exact Gaussian-Mills parametric
    solution on the `x = 0` facet with `C`-dichotomy and complete global uniqueness up to
    time shift, plus nonexistence of complete nonnegative solutions on `y = 0` and `z = 0`
    (`thm:intersect_boundary`, `3_analysis.tex` L120-L163, `eq:ode_yz_facet`, `eq:facet_solution`). -/
def StatementBoundaryTrapAndGaussianMillsSolution : Prop :=
  (∀ tau : ℝ,
    0 < stdNormalPdf tau ∧ 0 < stdNormalCdf tau ∧ stdNormalCdf tau < 1 ∧
    HasDerivAt stdNormalPdf (-tau * stdNormalPdf tau) tau ∧
    HasDerivAt stdNormalCdf (stdNormalPdf tau) tau ∧
    0 < facetSolY 0 tau ∧ 0 < facetSolZ 0 tau ∧ facetSolY 0 tau * facetSolZ 0 tau < 1) ∧
  (∀ C tau : ℝ, stdNormalCdf tau + C ≠ 0 →
    HasDerivAt (facetSolY C) (-(facetSolY C tau * facetSolZ C tau)) tau ∧
    HasDerivAt (facetSolZ C) (-(facetSolY C tau * facetSolZ C tau) + 1) tau) ∧
  (∀ C : ℝ, -1 < C → C < 0 → ∃ tau0 : ℝ, stdNormalCdf tau0 + C = 0) ∧
  (∀ C : ℝ, 0 < C → (∀ tau : ℝ, 0 < stdNormalCdf tau + C) ∧ ∃ tau1 : ℝ, facetSolZ C tau1 < 0) ∧
  (∀ (y z : ℝ → ℝ),
    (∀ t, 0 ≤ y t) → (∀ t, 0 ≤ z t) →
    (∀ t, HasDerivAt y (-(y t * z t)) t) →
    (∀ t, HasDerivAt z (-(y t * z t) + 1) t) →
    ∃ t0 : ℝ, ∀ t : ℝ, y t = facetSolY 0 (t - t0) ∧ z t = facetSolZ 0 (t - t0)) ∧
  (∀ k2 k3 k4 : ℝ, 0 < k2 → 0 < k3 → 0 < k4 →
    let k1 := k2 + k3
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      odeY k2 k3 x y z / y + odeZ k1 k3 k4 x y z / z =
        -k3 * (x + z) + (2 * k4 - k3 * y * z) / z ∧
      (2 * k4 / k3 ≤ y * z → odeY k2 k3 x y z * z + y * odeZ k1 k3 k4 x y z < 0)) ∧
    (let sc := Real.sqrt (2 * k4 / k3)
     let ts := Real.sqrt (2 * k3 * k4)
     ∀ t : ℝ,
       HasDerivAt (fun u => sc * facetSolY 0 (ts * u))
         (odeY k2 k3 0 (sc * facetSolY 0 (ts * t)) (sc * facetSolZ 0 (ts * t))) t ∧
       HasDerivAt (fun u => sc * facetSolZ 0 (ts * u))
         (odeZ k1 k3 k4 0 (sc * facetSolY 0 (ts * t)) (sc * facetSolZ 0 (ts * t))) t) ∧
    (∀ (x z : ℝ → ℝ),
      (∀ t, HasDerivAt x (odeX k1 k2 (x t) 0 (z t)) t) →
      (∀ t, HasDerivAt z (odeZ k1 k3 k4 (x t) 0 (z t)) t) →
      (∀ t, x t + z t = 2 * k4 * t + (x 0 + z 0)) ∧
      ¬ (∀ t, 0 ≤ x t ∧ 0 ≤ z t)) ∧
    (∀ (x y z : ℝ → ℝ),
      (∀ t, HasDerivAt z (odeZ k1 k3 k4 (x t) (y t) (z t)) t) →
      (∀ t, 0 ≤ z t) → ∀ t, z t ≠ 0))

/-- Statement 5: Comparative mass-action network invariants: rank-3 stoichiometry of `eq:ntw`
    and `0 -> Z` reparameterization (`1_summary.tex` L11-L18, `ivanova_rank3.tex`), rank-2 Lotka
    and Ivanova first integrals (`2_context.tex` L3-L8, `lotka_ivanova.tex`), non-bimolecular
    modified Lotka vertical-Hopf trace (`2_context.tex` L11), and 9-reaction cyclic May-Leonard
    characteristic polynomial, invariant triangle `x + y + z = gam/b`, diagonal invariance, and
    first integral `xyz / (x + y + z)^3` at `a = 2*b` (`2_context.tex` L14-L19, `may_leonard.tex`). -/
def StatementComparativeNetworksAndRankThree : Prop :=
  (stoichSubmatrix3.det = -2 ∧
    ∀ k1 k3 k4' x y z : ℝ,
      odeZ k1 k3 (k4' / 2) x y z = z * (-k3 * y - k1 * x) + k4') ∧
  (∀ k1 k2 k3 x y : ℝ, 0 < x → 0 < y →
    let fx := x * (k1 - k2 * y)
    let fy := y * (k2 * x - k3)
    k3 * (fx / x) + k1 * (fy / y) - k2 * (fx + fy) = 0) ∧
  (∀ k1 k2 k3 x y z : ℝ, 0 < x → 0 < y → 0 < z →
    let fx := x * (k1 * z - k2 * y)
    let fy := y * (k2 * x - k3 * z)
    let fz := z * (k3 * y - k1 * x)
    fx + fy + fz = 0 ∧
    k3 * (fx / x) + k1 * (fy / y) + k2 * (fz / z) = 0) ∧
  (∀ k1 k2 k3 k4 k5 : ℝ, 0 < k2 → 0 < k3 →
    let xs := k3 / k2
    let ys := (k1 + (k4 - k5) * xs) / k2
    xs * (k1 - k2 * ys + (k4 - k5) * xs) = 0 ∧
    ys * (k2 * xs - k3) = 0 ∧
    (k1 - k2 * ys + 2 * (k4 - k5) * xs) + (k2 * xs - k3) = (k4 - k5) * k3 / k2) ∧
  (∀ a b gam : ℝ, 0 < a → 0 < b → 0 < gam →
    let s := gam / (a + b)
    mayLeonardX a b gam s s = 0 ∧ mayLeonardY a b gam s s = 0 ∧ mayLeonardZ a b gam s s = 0 ∧
    (∀ lam : ℝ,
      (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - mayLeonardJacobian a b gam).det =
        (lam + gam) * (lam ^ 2 - gam * (a - 2 * b) / (a + b) * lam +
          gam ^ 2 * (a ^ 2 - a * b + b ^ 2) / (a + b) ^ 2)) ∧
    (a = 2 * b →
      s = gam / (3 * b) ∧
      (∀ u : ℝ,
        mayLeonardX a b gam u u = u * (gam - 3 * b * u) ∧
        mayLeonardY a b gam u u = u * (gam - 3 * b * u) ∧
        mayLeonardZ a b gam u u = u * (gam - 3 * b * u)) ∧
      (∀ x y z : ℝ,
        mayLeonardX a b gam x y + mayLeonardY a b gam y z + mayLeonardZ a b gam z x =
          (x + y + z) * (gam - b * (x + y + z))) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        let fx := mayLeonardX a b gam x y
        let fy := mayLeonardY a b gam y z
        let fz := mayLeonardZ a b gam z x
        fx / x + fy / y + fz / z - 3 * (fx + fy + fz) / (x + y + z) = 0)))

theorem nonvacuous :
    ∃ k1 k2 k3 k4 : ℝ,
      0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧ 0 < k4 ∧
      k1 = k2 + k3 ∧
      charA1 k1 k2 k3 k4 = 2 * k2 * k4 ∧
      stoichSubmatrix3.det = -2 := by
  refine ⟨2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold charA1; norm_num
  · unfold stoichSubmatrix3
    simp [Matrix.det_fin_three]
    norm_num

end BioProblems.SmallestBimolecularVerticalHopf
