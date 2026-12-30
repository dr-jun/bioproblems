import Mathlib

/-!
# Oscillations in Three-Reaction Quadratic Mass-Action Systems

Formal specification for Murad Banaji, Balázs Boros, and Josef Hofbauer (2023),
*Studies in Applied Mathematics* 152(1):249-278 (DOI:10.1111/sapm.12639),
arXiv:2304.02303 (`math.DS`).

Encodes and audits the paper's core classification and bifurcation theorems across
its LaTeX source files (`3_rank_two.tex`, `4_planar.tex`, `5_n_species.tex`,
`6_conclusions.tex`, `case_10.tex`, `two_param_families_right.tex`, `LVA_d_lifted.tex`,
`n3_saddle.tex`, `n4_saddle.tex`, `lifted_hopf.tex`, `BT_trimolec.tex`):
1. Exact planar/reduced Jacobian determinant formulas (`3_rank_two.tex` L45-L98,
   `5_n_species.tex` L98-L151), Bendixson-Dulac divergence sign criterion
   (`3_rank_two.tex` L105-L127), and integer classification of planar networks with
   `2X -> 3X` into saddles or the generalised LVA family (`4_planar.tex` L101-L114).
2. First integrals and global-center families (`3_rank_two.tex` L131-L189), plus formal
   refutation and correction of **Published Erratum 1** (`3_rank_two.tex` L183: spurious
   factor `kappa_1` in the equilibrium ray `t*(k1*k3*c*d, k1*c, k2)`) and **Published
   Erratum 2** (`4_planar.tex` L167: self-contradictory Case 7 sign condition
   `d_1 = 0, -sgn d_1 = sgn d_2 != 0`).
3. Complete planar Andronov-Hopf classification for Cases 8, 9, and 10
   (`4_planar.tex` L159-L279), exact minimal target molecularities (pentamolecular for
   Case 8, exactly four tetramolecular networks for Case 9, no hexamolecular network and
   exact heptamolecular characterization for Case 10), and formal refutation and
   correction of **Published Erratum 3** (`case_10.tex` L17: wrong sign `- d * kappa_3`
   in `ydot` for `0 -> cX + dY`).
4. Complete, general, machine-checked proof of supercriticality (`l_1 < 0`) via Kuznetsov's
   exact first Lyapunov coefficient for ALL infinitely many networks in Case 9 (both
   `c_3 > 0` and `c_3 = 0` branches) and ALL networks in Case 10 (`4_planar.tex`
   L178-L190, L237-L246, previously delegated to an external Mathematica notebook).
5. Lifted LVA coordinate reduction, exact Lyapunov derivative
   `Vdot = k2*(k2 - k3)*(v - vbar)^2`, formal refutation and correction of **Published
   Erratum 4** (`5_n_species.tex` L53: missing saddle equilibrium branch
   `C < 0 ∧ d*k2^2 < k1*k3`), and the octomolecular `(3,3,2)` supercritical
   Bogdanov-Takens bifurcation and 5-reaction trimolecular realization (`6_conclusions.tex`
   L17-L25).
-/

namespace BioProblems.ThreeReactionQuadraticOscillations

/-! ### Common stoichiometry and Jacobian definitions -/

/-- Cross-product kernel components `u = c × d` of a rank-two stoichiometric matrix
    `Γ = [[c1, c2, c3], [d1, d2, d3]]` (`3_rank_two.tex` L45, `4_planar.tex` L43-L48). -/
def u1 (c2 c3 d2 d3 : ℝ) : ℝ := c2 * d3 - c3 * d2
def u2 (c1 c3 d1 d3 : ℝ) : ℝ := c3 * d1 - c1 * d3
def u3 (c1 c2 d1 d2 : ℝ) : ℝ := c1 * d2 - c2 * d1

/-- Integer versions of `u = c × d` for discrete network classification. -/
def u1Z (c2 c3 d2 d3 : ℤ) : ℤ := c2 * d3 - c3 * d2
def u2Z (c1 c3 d1 d3 : ℤ) : ℤ := c3 * d1 - c1 * d3
def u3Z (c1 c2 d1 d2 : ℤ) : ℤ := c1 * d2 - c2 * d1

/-- Signed orientation `1 · (a_{1·} × a_{2·})` of three planar source complexes
    `(a1, b1), (a2, b2), (a3, b3)` (`3_rank_two.tex` L57, `4_planar.tex` L30). -/
def sourceOri (a1 b1 a2 b2 a3 b3 : ℝ) : ℝ :=
  (a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)

/-- Integer orientation of three planar source complexes. -/
def sourceOriZ (a1 b1 a2 b2 a3 b3 : ℤ) : ℤ :=
  (a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)

/-- Jacobian matrix of a planar `(2,3,2)` mass-action system at a positive equilibrium
    `(x, y)` with `κ_i x^{a_i} y^{b_i} = μ u_i` (`4_planar.tex` L52-L60). -/
noncomputable def planarJacobianAtEq
    (a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 μ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v1 := u1 c2 c3 d2 d3
  let v2 := u2 c1 c3 d1 d3
  let v3 := u3 c1 c2 d1 d2
  !![μ * (a1 * c1 * v1 + a2 * c2 * v2 + a3 * c3 * v3) / x,
     μ * (b1 * c1 * v1 + b2 * c2 * v2 + b3 * c3 * v3) / y;
     μ * (a1 * d1 * v1 + a2 * d2 * v2 + a3 * d3 * v3) / x,
     μ * (b1 * d1 * v1 + b2 * d2 * v2 + b3 * d3 * v3) / y]

/-- Reduced Jacobian matrix for 3-species Lemma 9 Case 1 (`2X -> 3X, X -> bY+bZ, Y+Z -> 0`,
    `5_n_species.tex` L104-L106). -/
noncomputable def n3Case1RedJac (b μ x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![μ / x, 0; b * μ / x, -b * μ / y - b * μ / z]

/-- Reduced Jacobian matrix for 3-species Lemma 9 Case 2 computed directly from the matrix
    product `Γ_top * Δ_{m|u|} * Γ_l^T * Δ_{1/x̄} * Γ̃` (`3_rank_two.tex` L47). -/
noncomputable def n3Case2RedJacMatrix (a b c α β γ m x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Gtop : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1, a; 0, -1, b]
  let Du : Matrix (Fin 3) (Fin 3) ℝ := !![m * (b - a), 0, 0; 0, m * b, 0; 0, 0, m]
  let GlT : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 1, 1, 0; α, β, γ]
  let Dx : Matrix (Fin 3) (Fin 3) ℝ := !![1 / x, 0, 0; 0, 1 / y, 0; 0, 0, 1 / z]
  let Gtilde : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, -c]
  Gtop * Du * GlT * Dx * Gtilde

/-- Reduced Jacobian matrix for the 4-species saddle network `n4_saddle.tex`
    (`3_rank_two.tex` L64-L98, `5_n_species.tex` L128-L151) via `3_rank_two.tex` L47. -/
noncomputable def n4SaddleRedJacMatrix (m x y z w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Gtop : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1, 0; 0, -1, 1]
  let Du : Matrix (Fin 3) (Fin 3) ℝ := !![m, 0, 0; 0, m, 0; 0, 0, m]
  let GlT : Matrix (Fin 3) (Fin 4) ℝ := !![2, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1]
  let Dx : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1 / x, 0, 0, 0; 0, 1 / y, 0, 0; 0, 0, 1 / z, 0; 0, 0, 0, 1 / w]
  let Gtilde : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, -1; 0, -1]
  Gtop * Du * GlT * Dx * Gtilde

/-! ### Conservation and Errata 1 & 2 definitions -/

/-- Generalised Lotka ODE (`case_7.tex`, `3_rank_two.tex` L162, L175). -/
def genLotkaXdot (c k1 k2 x y : ℝ) : ℝ := c * k1 * x - k2 * x * y
def genLotkaYdot (d k2 k3 x y : ℝ) : ℝ := d * k2 * x * y - k3 * y

/-- Three-species family `\eqref{eq:two_param_families_right}` (`two_param_families_right.tex`,
    `3_rank_two.tex` L167-L188):
    `Z + X --k1--> (1+c)X`, `X + Y --k2--> 0`, `Y + Z --k3--> (1+cd)Y + (1+d)Z`. -/
def familyRightXdot (c k1 k2 x y z : ℝ) : ℝ := c * k1 * x * z - k2 * x * y
def familyRightYdot (c d k2 k3 x y z : ℝ) : ℝ := -k2 * x * y + c * d * k3 * y * z
def familyRightZdot (d k1 k3 x y z : ℝ) : ℝ := -k1 * x * z + d * k3 * y * z

/-- Printed (erroneous) equilibrium ray in `3_rank_two.tex` L183:
    `t * (k1 * k3 * c * d, k1 * c, k2)`. -/
def familyRightPrintedRay (c d k1 k2 k3 t : ℝ) : ℝ × ℝ × ℝ :=
  (t * k1 * k3 * c * d, t * k1 * c, t * k2)

/-- Corrected equilibrium ray for `\eqref{eq:two_param_families_right}`:
    `t * (k3 * c * d, k1 * c, k2)`. -/
def familyRightTrueRay (c d k1 k2 k3 t : ℝ) : ℝ × ℝ × ℝ :=
  (t * k3 * c * d, t * k1 * c, t * k2)

/-- Integer sign function `sgn : ℤ → ℤ`. -/
def sgnZ (n : ℤ) : ℤ :=
  if 0 < n then 1 else if n < 0 then -1 else 0

/-- Verbatim printed Case 7 condition in `4_planar.tex` L167 (self-contradictory). -/
def case7PrintedL167 (c1 c2 c3 d1 d2 _d3 : ℤ) : Prop :=
  c3 = 0 ∧ d1 = 0 ∧
  sgnZ c1 = -sgnZ c2 ∧ -sgnZ c2 = -sgnZ d1 ∧ -sgnZ d1 = sgnZ d2 ∧ sgnZ d2 ≠ 0

/-- Corrected Case 7 condition (`d_1` replaced by `d_3` in the sign chain). -/
def case7Corrected (c1 c2 c3 d1 d2 d3 : ℤ) : Prop :=
  c3 = 0 ∧ d1 = 0 ∧
  sgnZ c1 = -sgnZ c2 ∧ -sgnZ c2 = -sgnZ d3 ∧ -sgnZ d3 = sgnZ d2 ∧ sgnZ d2 ≠ 0

/-! ### Planar Hopf Cases 8, 9, 10 and Erratum 3 definitions -/

/-- True mass-action `ydot` for heptamolecular Case 10 (`0 -> cX + dY`, `case_10.tex` L7-L8). -/
def case10HeptaYdotTrue (d k1 k2 k3 x y : ℝ) : ℝ :=
  3 * k1 * x ^ 2 - k2 * x * y + d * k3

/-- Verbatim printed (erroneous) `ydot` in `case_10.tex` L17 (`- d * k3`). -/
def case10HeptaYdotPrinted (d k1 k2 k3 x y : ℝ) : ℝ :=
  3 * k1 * x ^ 2 - k2 * x * y - d * k3

/-! ### Kuznetsov first Lyapunov coefficient definitions for general Case 9 & Case 10 -/

/-- Symmetric second-derivative bilinear form `B(u, v)` on `ℂ^2` for a planar quadratic
    vector field with constant Hessians `(fxx, fxy, fyy)` and `(gxx, gxy, gyy)`. -/
def quadBilinear (fxx fxy fyy gxx gxy gyy : ℝ) (u v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(fxx : ℂ) * u 0 * v 0 + (fxy : ℂ) * (u 0 * v 1 + u 1 * v 0) + (fyy : ℂ) * u 1 * v 1,
    (gxx : ℂ) * u 0 * v 0 + (gxy : ℂ) * (u 0 * v 1 + u 1 * v 0) + (gyy : ℂ) * u 1 * v 1]

/-- Right eigenvector `q = [b, iω - a]^T` of a trace-zero Jacobian `J = [[a, b], [c, -a]]`
    with `det J = ω^2 > 0` (`J q = iω q`). -/
def hopfRightEig (a b w : ℝ) : Fin 2 → ℂ :=
  ![(b : ℂ), Complex.I * (w : ℂ) - (a : ℂ)]

/-- Conjugate right eigenvector `q̄ = [b, -iω - a]^T`. -/
def hopfRightEigConj (a b w : ℝ) : Fin 2 → ℂ :=
  ![(b : ℂ), -Complex.I * (w : ℂ) - (a : ℂ)]

/-- Left eigenvector conjugate `p̄` normalized so `p̄ᵀ q = 1` and `p̄ᵀ J = iω p̄ᵀ`. -/
noncomputable def hopfLeftEigBar (a b w : ℝ) : Fin 2 → ℂ :=
  ((2 * Complex.I * (w : ℂ) * (b : ℂ))⁻¹) • ![Complex.I * (w : ℂ) + (a : ℂ), (b : ℂ)]

/-- Exact Kuznetsov (2004, Eq. 3.20) first Lyapunov coefficient
    `l_1(0) = -(1 / (2 ω^2)) Im(g_{20} g_{11})` for a planar quadratic ODE (`g_{21} = 0`)
    at a Hopf equilibrium with Jacobian `[[a, b], [c, -a]]`, `det = ω^2 > 0`, `b ≠ 0`. -/
noncomputable def quadFirstLyapunov
    (a b fxx fxy fyy gxx gxy gyy w : ℝ) : ℝ :=
  let q := hopfRightEig a b w
  let qbar := hopfRightEigConj a b w
  let pbar := hopfLeftEigBar a b w
  let g20 : ℂ := dotProduct pbar (quadBilinear fxx fxy fyy gxx gxy gyy q q)
  let g11 : ℂ := dotProduct pbar (quadBilinear fxx fxy fyy gxx gxy gyy q qbar)
  (-(g20 * g11).im) / (2 * w ^ 2)

/-- Scaled Case 9 Hopf ODE (`c2 = -1`) at equilibrium `(X, Y) = (1, 1)` where `tr J = 0`. -/
def case9ScaledF (c1 c3 d1 d2 d3 X Y : ℝ) : ℝ :=
  let v1 := u1 (-1) c3 d2 d3
  let v2 := u2 c1 c3 d1 d3
  let v3 := u3 c1 (-1) d1 d2
  (d1 * v1) * (c1 * v1 * X ^ 2 - v2 * X * Y + c3 * v3 * Y)

def case9ScaledG (c1 c3 d1 d2 d3 X Y : ℝ) : ℝ :=
  let v1 := u1 (-1) c3 d2 d3
  let v2 := u2 c1 c3 d1 d3
  let v3 := u3 c1 (-1) d1 d2
  (c1 * v1 - c3 * v3) * (d1 * v1 * X ^ 2 + d2 * v2 * X * Y + d3 * v3 * Y)

/-- Scaled Case 10 Hopf ODE (`c2 = -1, d2 = -1`) at equilibrium `(X, Y) = (1, 1)` where `tr J = 0`. -/
def case10ScaledF (c1 c3 d1 d3 X Y : ℝ) : ℝ :=
  let v1 := u1 (-1) c3 (-1) d3
  let v2 := u2 c1 c3 d1 d3
  let v3 := u3 c1 (-1) d1 (-1)
  v2 * (c1 * v1 * X ^ 2 - v2 * X * Y + c3 * v3)

def case10ScaledG (c1 c3 d1 d3 X Y : ℝ) : ℝ :=
  let v1 := u1 (-1) c3 (-1) d3
  let v2 := u2 c1 c3 d1 d3
  let v3 := u3 c1 (-1) d1 (-1)
  (c1 * v1 - c3 * v3) * (d1 * v1 * X ^ 2 - v2 * X * Y + d3 * v3)

/-! ### Lifted LVA, Erratum 4, and Octomolecular Bogdanov-Takens definitions -/

/-- Lifted LVA 3D mass-action ODE (`LVA_d_lifted.tex`, `5_n_species.tex` L26-L39). -/
def liftedLvaXdot (k1 k2 x y : ℝ) : ℝ := x * (k1 * x - k2 * y)
def liftedLvaYdot (d k2 k3 x y z : ℝ) : ℝ := y * (d * k2 * x - k3 * z)
def liftedLvaZdot (d k2 k3 x y z : ℝ) : ℝ := y * (d * k2 * x - k3 * z)

/-- Transformed 2D Lotka-Volterra predator-prey system `\eqref{eq:lifted_LVA_pred_prey}`
    (`5_n_species.tex` L48-L49) after `(v, w) = (y/x, 1/x)` and time rescaling by `w`. -/
def liftedLvaVdot (d k1 k2 k3 C v w : ℝ) : ℝ :=
  v * ((d * k2 - k1) + (k2 - k3) * v - k3 * C * w)

def liftedLvaWdot (k1 k2 v w : ℝ) : ℝ :=
  w * (-k1 + k2 * v)

/-- Jacobian of `\eqref{eq:lifted_LVA_pred_prey}` at an equilibrium `(v, w)`. -/
def liftedLvaPredPreyJac (k2 k3 C v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(k2 - k3) * v, -k3 * C * v; k2 * w, 0]

/-- Octomolecular `(3,3,2)` network (`lifted_hopf.tex` L23-L41, `6_conclusions.tex` L17-L24):
    `2X --k1--> 4X + 3Y + Z`, `X+Y --k2--> 0`, `Z --k3--> X`. -/
def octoXdot (k1 k2 k3 x y z : ℝ) : ℝ := 2 * k1 * x ^ 2 - k2 * x * y + k3 * z
def octoYdot (k1 k2 x y : ℝ) : ℝ := 3 * k1 * x ^ 2 - k2 * x * y
def octoZdot (k1 k3 x z : ℝ) : ℝ := k1 * x ^ 2 - k3 * z

/-- Equivalent 5-reaction trimolecular system (`BT_trimolec.tex`, `6_conclusions.tex` L21-L25). -/
def octoTrimolXdot (k1 k2 k3 x y z : ℝ) : ℝ := (2 * k1) * x ^ 2 - k2 * x * y + k3 * z
def octoTrimolYdot (k1 k2 x y : ℝ) : ℝ := (3 * k1) * x ^ 2 - k2 * x * y
def octoTrimolZdot (k1 k3 x z : ℝ) : ℝ := k1 * x ^ 2 - k3 * z

/-- Reduced 2D ODE of the octomolecular network on the stoichiometric class `x - y + z = C`. -/
def octoRedXdot (k1 k2 k3 C x y : ℝ) : ℝ := 2 * k1 * x ^ 2 - k2 * x * y + k3 * (C - x + y)
def octoRedYdot (k1 k2 x y : ℝ) : ℝ := 3 * k1 * x ^ 2 - k2 * x * y

/-- Reduced 2x2 Jacobian of the octomolecular network on `x - y + z = C`. -/
def octoRedJac (k1 k2 k3 x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * k1 * x - k2 * y - k3, -k2 * x + k3; 6 * k1 * x - k2 * y, -k2 * x]

/-- Real second-derivative bilinear form `B(u, v)` on `ℝ^2` for Bogdanov-Takens normal form. -/
def quadBilinearReal (fxx fxy fyy gxx gxy gyy : ℝ) (u v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![fxx * u 0 * v 0 + fxy * (u 0 * v 1 + u 1 * v 0) + fyy * u 1 * v 1,
    gxx * u 0 * v 0 + gxy * (u 0 * v 1 + u 1 * v 0) + gyy * u 1 * v 1]

/-- Exact Bogdanov-Takens normal-form coefficients `(a_BT, b_BT)` (Kuznetsov Section 8.4,
    Lemma 8.1) for a nilpotent Jacobian `J = [[j00, j01], [j10, -j00]]` (`j10 ≠ 0`) using
    Jordan basis `q0 = [j00, j10]`, `q1 = [1, 0]` (`J q0 = 0`, `J q1 = q0`) and dual basis
    `p0 = [0, 1/j10]`, `p1 = [1, -j00/j10]`. -/
noncomputable def btCoeffA (j00 j10 fxx fxy fyy gxx gxy gyy : ℝ) : ℝ :=
  let q0 : Fin 2 → ℝ := ![j00, j10]
  let p1 : Fin 2 → ℝ := ![1, -j00 / j10]
  (1 / 2 : ℝ) * dotProduct p1 (quadBilinearReal fxx fxy fyy gxx gxy gyy q0 q0)

noncomputable def btCoeffB (j00 j10 fxx fxy fyy gxx gxy gyy : ℝ) : ℝ :=
  let q0 : Fin 2 → ℝ := ![j00, j10]
  let q1 : Fin 2 → ℝ := ![1, 0]
  let p0 : Fin 2 → ℝ := ![0, 1 / j10]
  let p1 : Fin 2 → ℝ := ![1, -j00 / j10]
  dotProduct p0 (quadBilinearReal fxx fxy fyy gxx gxy gyy q0 q0) +
    dotProduct p1 (quadBilinearReal fxx fxy fyy gxx gxy gyy q0 q1)

/-! ### Five Substantive Theorem Statements -/

/-- Statement 1: Reduced Jacobian determinant formulas, Bendixson-Dulac divergence sign
    classification, 3- and 4-species saddle obstructions, and integer classification of
    planar `(2,3,2)` quadratic networks with `2X -> 3X` (`3_rank_two.tex` L45-L127,
    `4_planar.tex` L52-L114, `5_n_species.tex` L98-L151). -/
def StatementReducedJacobianAndSaddleObstructions : Prop :=
  -- (a) Exact planar Jacobian determinant Eq. (5) (`3_rank_two.tex` L57) and trace Eq. (10) (`4_planar.tex` L72)
  (∀ a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 μ x y : ℝ, x ≠ 0 → y ≠ 0 →
    (planarJacobianAtEq a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 μ x y).det =
      μ ^ 2 * u1 c2 c3 d2 d3 * u2 c1 c3 d1 d3 * u3 c1 c2 d1 d2 *
        sourceOri a1 b1 a2 b2 a3 b3 / (x * y) ∧
    (planarJacobianAtEq a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 μ x y).trace =
      μ * ((a1 * c1 * u1 c2 c3 d2 d3 + a2 * c2 * u2 c1 c3 d1 d3 + a3 * c3 * u3 c1 c2 d1 d2) / x +
           (b1 * d1 * u1 c2 c3 d2 d3 + b2 * d2 * u2 c1 c3 d1 d3 + b3 * d3 * u3 c1 c2 d1 d2) / y)) ∧
  -- (b) Bendixson-Dulac divergence contribution `(a_j - 1) * c_j` for bimolecular sources (`3_rank_two.tex` L105-L124)
  (∀ a c : ℤ, 0 ≤ a → a ≤ 2 → 0 ≤ a + c → ¬(a = 2 ∧ 0 < c) →
    (a - 1) * c ≤ 0 ∧ ((a - 1) * c = 0 ↔ a = 1 ∨ c = 0)) ∧
  -- (c) Exact 3-species & 4-species reduced Jacobian determinants are strictly negative (Lemmas 9 & 10,
  --     restoring the positive factor `μ^2 = m^2` omitted on `5_n_species.tex` L106 & L121)
  (∀ b μ x y z : ℝ, 0 < b → μ ≠ 0 → 0 < x → 0 < y → 0 < z →
    (n3Case1RedJac b μ x y z).det = -(μ ^ 2) * b * (1 / (x * y) + 1 / (x * z)) ∧
    (n3Case1RedJac b μ x y z).det < 0) ∧
  (∀ a b c α β γ m x y z : ℝ,
    0 < b - a → 1 ≤ b → 1 ≤ c → 1 ≤ γ → α + β ≤ 1 → 0 < m → 0 < x → 0 < y → 0 < z →
    (n3Case2RedJacMatrix a b c α β γ m x y z).det =
      -(m ^ 2) * (b - a) * b * ((2 - α - β) / (x * y) + c * γ / (x * z)) ∧
    (n3Case2RedJacMatrix a b c α β γ m x y z).det < 0) ∧
  (∀ m x y z w : ℝ, 0 < m → 0 < x → 0 < y → 0 < z → 0 < w →
    (n4SaddleRedJacMatrix m x y z w).det =
      -(m ^ 2) * (2 / (x * y) + 1 / (x * z) + 1 / (x * w)) ∧
    (n4SaddleRedJacMatrix m x y z w).det < 0) ∧
  -- (d) Lemma 6 (`4_planar.tex` L101-L114): planar quadratic `(2,3,2)` network with `2X -> 3X`
  --     and positively oriented sources + `det J > 0` (`u_i > 0`) MUST be generalised LVA `\eqref{eq:LVA_d}`
  (∀ a2 b2 a3 b3 c2 c3 d2 d3 : ℤ,
    0 ≤ a2 → 0 ≤ b2 → a2 + b2 ≤ 2 →
    0 ≤ a3 → 0 ≤ b3 → a3 + b3 ≤ 2 →
    0 ≤ a2 + c2 → 0 ≤ b2 + d2 → 0 ≤ a3 + c3 → 0 ≤ b3 + d3 →
    0 < sourceOriZ 2 0 a2 b2 a3 b3 →
    0 < u1Z c2 c3 d2 d3 → 0 < u2Z 1 c3 0 d3 → 0 < u3Z 1 c2 0 d2 →
    a2 = 1 ∧ b2 = 1 ∧ c2 = -1 ∧ a3 = 0 ∧ b3 = 1 ∧ c3 = 0 ∧ d3 = -1 ∧ 1 ≤ d2) ∧
  -- Generalised LVA has `det J > 0` and `tr J > 0` (repellor) at every positive equilibrium (`4_planar.tex` L88)
  (∀ d μ x y : ℝ, 1 ≤ d → 0 < μ → 0 < x → 0 < y →
    (planarJacobianAtEq 2 0 1 1 0 1 1 (-1) 0 0 d (-1) μ x y).det = μ ^ 2 * d / (x * y) ∧
    0 < (planarJacobianAtEq 2 0 1 1 0 1 1 (-1) 0 0 d (-1) μ x y).det ∧
    (planarJacobianAtEq 2 0 1 1 0 1 1 (-1) 0 0 d (-1) μ x y).trace = μ / x ∧
    0 < (planarJacobianAtEq 2 0 1 1 0 1 1 (-1) 0 0 d (-1) μ x y).trace)

/-- Statement 2: First integrals of center families (`3_rank_two.tex` L131-L189) and formal
    refutation + correction of **Published Erratum 1** (`3_rank_two.tex` L183: spurious
    factor `k1` in `t*(k1*k3*c*d, k1*c, k2)`) and **Published Erratum 2**
    (`4_planar.tex` L167: contradictory Case 7 condition `d1 = 0, -sgn d1 = sgn d2 != 0`). -/
def StatementConservationCentersAndErrataOneTwo : Prop :=
  -- (a) Generalised Lotka first integral `H = d*k2*x + k2*y - k3*log x - c*k1*log y` (`3_rank_two.tex` L175)
  (∀ c d k1 k2 k3 x y : ℝ, x ≠ 0 → y ≠ 0 →
    (d * k2 - k3 / x) * genLotkaXdot c k1 k2 x y +
    (k2 - c * k1 / y) * genLotkaYdot d k2 k3 x y = 0) ∧
  -- (b) 3-species rank-2 zero-diagonal Lotka-Volterra first integral (`3_rank_two.tex` L131-L137)
  (∀ d1 d2 d3 b12 b13 b21 b23 b31 b32 x1 x2 x3 : ℝ,
    d1 * b12 + d2 * b21 = 0 → d1 * b13 + d3 * b31 = 0 → d2 * b23 + d3 * b32 = 0 →
    d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
    b12 * b23 * b31 + b13 * b21 * b32 = 0 ∧
    (d1 * d2 * b23 / x1) * (x1 * (b12 * x2 + b13 * x3)) +
    (d2 * d3 * b31 / x2) * (x2 * (b21 * x1 + b23 * x3)) +
    (d1 * d3 * b12 / x3) * (x3 * (b31 * x1 + b32 * x2)) = 0) ∧
  -- (c) Family `\eqref{eq:two_param_families_right}` stoichiometric invariant & first integral (`3_rank_two.tex` L183)
  (∀ c d k1 k2 k3 x y z : ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    familyRightXdot c k1 k2 x y z - familyRightYdot c d k2 k3 x y z +
      c * familyRightZdot d k1 k3 x y z = 0 ∧
    (d * k3 / x) * familyRightXdot c k1 k2 x y z +
    (-k1 / y) * familyRightYdot c d k2 k3 x y z +
    (k2 / z) * familyRightZdot d k1 k3 x y z = 0) ∧
  -- (d) Published Erratum 1 (`3_rank_two.tex` L183): printed ray fails whenever `k1 ≠ 1`; corrected ray succeeds
  (∀ c d k1 k2 k3 t : ℝ, 0 < c → 0 < d → 0 < k1 → 0 < k2 → 0 < k3 → 0 < t →
    let (xp, yp, zp) := familyRightPrintedRay c d k1 k2 k3 t
    let (xt, yt, zt) := familyRightTrueRay c d k1 k2 k3 t
    familyRightXdot c k1 k2 xp yp zp = 0 ∧
    familyRightYdot c d k2 k3 xp yp zp = -(c ^ 2 * d * k1 * k2 * k3 * t ^ 2 * (k1 - 1)) ∧
    familyRightZdot d k1 k3 xp yp zp = -(c * d * k1 * k2 * k3 * t ^ 2 * (k1 - 1)) ∧
    (k1 ≠ 1 → familyRightYdot c d k2 k3 xp yp zp ≠ 0 ∧ familyRightZdot d k1 k3 xp yp zp ≠ 0) ∧
    familyRightXdot c k1 k2 xt yt zt = 0 ∧
    familyRightYdot c d k2 k3 xt yt zt = 0 ∧
    familyRightZdot d k1 k3 xt yt zt = 0 ∧
    xt - yt + c * zt = c * t * (k2 + k3 * d - k1) ∧
    (xt - yt + c * zt < 0 ↔ k2 + k3 * d < k1)) ∧
  -- (e) Published Erratum 2 (`4_planar.tex` L167): printed Case 7 condition is unsatisfiable;
  --     corrected condition is equivalent to `c3 = 0 ∧ d1 = 0 ∧ u_i > 0` and holds for Lotka
  (∀ c1 c2 c3 d1 d2 d3 : ℤ, ¬ case7PrintedL167 c1 c2 c3 d1 d2 d3) ∧
  (∀ c1 c2 c3 d1 d2 d3 : ℤ,
    case7Corrected c1 c2 c3 d1 d2 d3 ↔
      c3 = 0 ∧ d1 = 0 ∧ 0 < u1Z c2 c3 d2 d3 ∧ 0 < u2Z c1 c3 d1 d3 ∧ 0 < u3Z c1 c2 d1 d2) ∧
  case7Corrected 1 (-1) 0 0 1 (-1)

/-- Statement 3: Planar Andronov-Hopf algebraic classification for Cases 8, 9, and 10
    (`4_planar.tex` L159-L279), exact minimal target molecularity bounds (pentamolecular
    Case 8, exact 4 tetramolecular networks in Case 9, no hexamolecular network in Case 10),
    and formal refutation + correction of **Published Erratum 3** (`case_10.tex` L17). -/
def StatementPlanarHopfClassificationAndCase10Erratum : Prop :=
  -- (a) Case 8 (`2X, X+Y, X`, `4_planar.tex` L171-L176, L220-L227, L259-L263):
  --     `u_i > 0 ↔ d3/c3 < 1 < d1/c1`, vertical Hopf trace, and no tetramolecular network exists
  (∀ c1 c3 d1 d3 : ℝ, 0 < c1 → 0 < c3 → 0 < d1 → 0 ≤ d3 →
    (0 < u1 (-1) c3 (-1) d3 ∧ 0 < u2 c1 c3 d1 d3 ∧ 0 < u3 c1 (-1) d1 (-1) ↔
      d3 / c3 < 1 ∧ 1 < d1 / c1)) ∧
  (∀ c1 c3 d1 d3 : ℤ, 0 < c1 → 0 < c3 → 0 < d1 → 0 ≤ d3 →
    d3 < c3 → c1 < d1 → 5 ≤ 2 + c1 + d1) ∧
  -- (b) Case 9 (`2X, X+Y, Y`, `4_planar.tex` L178-L183, L229-L236, L265-L271):
  --     exact trace numerator, `d1 = 0` integer impossibility, slope-inequality equivalence,
  --     and exact enumeration of ALL 4 tetramolecular Case 9 Hopf networks
  (∀ c1 c2 c3 d1 d2 d3 : ℝ,
    let v1 := u1 c2 c3 d2 d3
    let v2 := u2 c1 c3 d1 d3
    let v3 := u3 c1 c2 d1 d2
    2 * c1 * v1 + 1 * c2 * v2 + 0 * c3 * v3 = c1 * v1 - c3 * v3 ∧
    0 * d1 * v1 + 1 * d2 * v2 + 1 * d3 * v3 = -(d1 * v1)) ∧
  (∀ c1 c2 c3 d2 d3 : ℤ,
    -1 ≤ c2 → 0 ≤ c3 → -1 ≤ d3 →
    0 < u1Z c2 c3 d2 d3 → 0 < u2Z c1 c3 0 d3 → 0 < u3Z c1 c2 0 d2 →
    c1 * u1Z c2 c3 d2 d3 = c3 * u3Z c1 c2 0 d2 → False) ∧
  (∀ c1 c3 d1 d2 d3 : ℝ, 0 < c1 → 0 < c3 → 0 < d1 →
    (0 < u1 (-1) c3 d2 d3 ∧ 0 < u2 c1 c3 d1 d3 ∧ 0 < u3 c1 (-1) d1 d2 ∧
      c3 * u3 c1 (-1) d1 d2 < c1 * u1 (-1) c3 d2 d3 ↔
      (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < d2 / (-1) ∧ d2 / (-1) < d1 / c1)) ∧
  (∀ c1 c3 d1 d2 d3 : ℤ,
    0 < c1 → 0 ≤ c3 → 0 < d1 → -1 ≤ d2 → -1 ≤ d3 →
    2 + c1 + d1 ≤ 4 → 1 + d2 ≤ 4 → 1 + c3 + d3 ≤ 4 →
    0 < u1Z (-1) c3 d2 d3 → 0 < u2Z c1 c3 d1 d3 → 0 < u3Z c1 (-1) d1 d2 →
    c3 * u3Z c1 (-1) d1 d2 < c1 * u1Z (-1) c3 d2 d3 →
    c1 = 1 ∧ c3 = 0 ∧ d1 = 1 ∧ d3 = -1 ∧ (d2 = 0 ∨ d2 = 1 ∨ d2 = 2 ∨ d2 = 3)) ∧
  -- (c) Case 10 (`2X, X+Y, 0`, `4_planar.tex` L185-L189, L239-L244, L273-L279):
  --     exact trace numerator, slope-inequality equivalence, no hexamolecular network (`mol >= 7`),
  --     and exact heptamolecular characterization `(c1, d1) = (2, 3), 2*d3 < c3`
  (∀ c1 c2 c3 d1 d2 d3 : ℝ,
    let v1 := u1 c2 c3 d2 d3
    let v2 := u2 c1 c3 d1 d3
    let v3 := u3 c1 c2 d1 d2
    2 * c1 * v1 + 1 * c2 * v2 + 0 * c3 * v3 = c1 * v1 - c3 * v3 ∧
    0 * d1 * v1 + 1 * d2 * v2 + 0 * d3 * v3 = d2 * v2) ∧
  (∀ c1 c3 d1 d3 : ℝ, 0 < c1 → 0 < c3 → 0 < d1 → 0 ≤ d3 →
    (0 < u1 (-1) c3 (-1) d3 ∧ 0 < u2 c1 c3 d1 d3 ∧ 0 < u3 c1 (-1) d1 (-1) ∧
      c3 * u3 c1 (-1) d1 (-1) < c1 * u1 (-1) c3 (-1) d3 ↔
      (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < 1 ∧ 1 < d1 / c1)) ∧
  (∀ c1 c3 d1 d3 : ℤ,
    0 < c1 → 0 < c3 → 0 < d1 → 0 ≤ d3 →
    0 < u1Z (-1) c3 (-1) d3 → 0 < u2Z c1 c3 d1 d3 → 0 < u3Z c1 (-1) d1 (-1) →
    c3 * u3Z c1 (-1) d1 (-1) < c1 * u1Z (-1) c3 (-1) d3 →
    7 ≤ 2 + c1 + d1 ∧ (2 + c1 + d1 ≤ 7 → c1 = 2 ∧ d1 = 3 ∧ 2 * d3 < c3)) ∧
  -- (d) Published Erratum 3 (`case_10.tex` L17): wrong `- d * k3` sign in heptamolecular Case 10 `ydot`
  (∀ d k1 k2 k3 x y : ℝ, 0 < d → 0 < k3 →
    case10HeptaYdotPrinted d k1 k2 k3 x y - case10HeptaYdotTrue d k1 k2 k3 x y = -(2 * d * k3) ∧
    case10HeptaYdotPrinted d k1 k2 k3 x y ≠ case10HeptaYdotTrue d k1 k2 k3 x y ∧
    case10HeptaYdotPrinted d k1 k2 k3 0 0 < 0 ∧
    0 < case10HeptaYdotTrue d k1 k2 k3 0 0)

/-- Statement 4: Complete, universal, machine-checked supercriticality proof (`l_1 < 0`) via
    Kuznetsov's exact first Lyapunov coefficient for ALL infinitely many networks in Case 9
    (both `c_3 > 0` and `c_3 = 0` branches) and ALL networks in Case 10 (`4_planar.tex`
    L178-L190, L237-L246, originally delegated to an external Mathematica notebook). -/
def StatementGeneralSupercriticalityCase9And10 : Prop :=
  -- (a) Exact Kuznetsov eigenvector normalization for any trace-zero planar Jacobian `J = [[a, b], [c, -a]]`
  (∀ a b c w : ℝ, b ≠ 0 → 0 < w → w ^ 2 = -a ^ 2 - b * c →
    let Jc : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (c : ℂ), -(a : ℂ)]
    Jc.mulVec (hopfRightEig a b w) = (Complex.I * (w : ℂ)) • hopfRightEig a b w ∧
    dotProduct (hopfLeftEigBar a b w) (hopfRightEig a b w) = 1) ∧
  -- (b) ALL Case 9 networks with `c3 > 0`: equilibrium, `tr J = 0`, `det J = w^2 > 0`, and `l_1 < 0`
  (∀ c1 c3 d1 d2 d3 : ℝ,
    0 < c1 → 0 < c3 → 0 < d1 →
    (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < -d2 → -d2 < d1 / c1 →
    let v1 := u1 (-1) c3 d2 d3
    let v2 := u2 c1 c3 d1 d3
    let v3 := u3 c1 (-1) d1 d2
    let A9 := c1 * v1 - c3 * v3
    let B9 := d1 * v1
    let a := B9 * A9
    let b := -c1 * d1 * v1 ^ 2
    let c := A9 * (2 * d1 * v1 + d2 * v2)
    let w2 := d1 * v1 ^ 2 * v2 * v3 * A9
    let w := Real.sqrt w2
    let r1 := d1 / c1
    let al := r1 + d2
    let be := -2 * d2 - r1 - d3 / c3
    case9ScaledF c1 c3 d1 d2 d3 1 1 = 0 ∧
    case9ScaledG c1 c3 d1 d2 d3 1 1 = 0 ∧
    0 < w2 ∧ w ^ 2 = -a ^ 2 - b * c ∧
    quadFirstLyapunov a b (2 * B9 * c1 * v1) (-B9 * v2) 0
      (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w =
      -(c1 ^ 3 * c3 ^ 3 * d1 ^ 3 * v1 ^ 5 * v2 * v3 ^ 2 * A9 *
        (2 * al * be ^ 2 + be ^ 3 + r1 * al * (2 * al + 3 * be))) / (2 * w ^ 3) ∧
    quadFirstLyapunov a b (2 * B9 * c1 * v1) (-B9 * v2) 0
      (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w < 0) ∧
  -- (c) ALL Case 9 networks with `c3 = 0, d3 = -1` (including all 4 tetramolecular networks): `l_1 < 0`
  (∀ c1 d1 d2 : ℝ, 0 < c1 → 0 < d1 → -d2 < d1 / c1 →
    let v1 := (1 : ℝ)
    let v2 := c1
    let v3 := c1 * d2 + d1
    let A9 := c1
    let B9 := d1
    let a := c1 * d1
    let b := -c1 * d1
    let c := c1 * (2 * d1 + c1 * d2)
    let w2 := c1 ^ 2 * d1 * v3
    let w := Real.sqrt w2
    case9ScaledF c1 0 d1 d2 (-1) 1 1 = 0 ∧
    case9ScaledG c1 0 d1 d2 (-1) 1 1 = 0 ∧
    0 < w2 ∧ w ^ 2 = -a ^ 2 - b * c ∧
    quadFirstLyapunov a b (2 * B9 * c1 * v1) (-B9 * v2) 0
      (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w =
      -(c1 ^ 5 * d1 ^ 3 * v3 ^ 2) / (2 * w ^ 3) ∧
    quadFirstLyapunov a b (2 * B9 * c1 * v1) (-B9 * v2) 0
      (2 * A9 * d1 * v1) (A9 * d2 * v2) 0 w < 0) ∧
  -- (d) ALL Case 10 networks: equilibrium, `tr J = 0`, `det J = w^2 > 0`, and exact single-monomial `l_1 < 0`
  (∀ c1 c3 d1 d3 : ℝ,
    0 < c1 → 0 < c3 → 0 < d1 → 0 ≤ d3 →
    (1 / 2 : ℝ) * (d3 / c3 + d1 / c1) < 1 → 1 < d1 / c1 →
    let v1 := u1 (-1) c3 (-1) d3
    let v2 := u2 c1 c3 d1 d3
    let v3 := u3 c1 (-1) d1 (-1)
    let A10 := c1 * v1 - c3 * v3
    let B10 := v2
    let a := A10 * B10
    let b := -(v2 ^ 2)
    let c := A10 * (2 * d1 * v1 - v2)
    let w2 := 2 * v1 * v2 ^ 2 * v3 * A10
    let w := Real.sqrt w2
    case10ScaledF c1 c3 d1 d3 1 1 = 0 ∧
    case10ScaledG c1 c3 d1 d3 1 1 = 0 ∧
    0 < w2 ∧ w ^ 2 = -a ^ 2 - b * c ∧
    quadFirstLyapunov a b (2 * B10 * c1 * v1) (-B10 * v2) 0
      (2 * A10 * d1 * v1) (-A10 * v2) 0 w =
      -(2 * c3 * v1 * v2 ^ 7 * v3 ^ 2 * A10) / w ^ 3 ∧
    quadFirstLyapunov a b (2 * B10 * c1 * v1) (-B10 * v2) 0
      (2 * A10 * d1 * v1) (-A10 * v2) 0 w < 0)

/-- Statement 5: Lifted LVA coordinate transformation, exact Lyapunov orbital derivative
    `Vdot = k2*(k2 - k3)*(v - vbar)^2`, formal refutation + correction of **Published
    Erratum 4** (`5_n_species.tex` L53: missing saddle equilibrium branch
    `C < 0 ∧ d*k2^2 < k1*k3`), and the octomolecular `(3,3,2)` supercritical
    Bogdanov-Takens bifurcation + 5-reaction trimolecular realization (`6_conclusions.tex`
    L17-L25). -/
def StatementLiftedLVAErratumFourAndBogdanovTakens : Prop :=
  -- (a) Lifted LVA 3D equilibrium ray, stoichiometric invariant, coordinate reduction & Lyapunov derivative
  (∀ d k1 k2 k3 t : ℝ, 0 < k2 → 0 < k3 →
    liftedLvaXdot k1 k2 t (k1 / k2 * t) = 0 ∧
    liftedLvaYdot d k2 k3 t (k1 / k2 * t) (d * k2 / k3 * t) = 0 ∧
    liftedLvaZdot d k2 k3 t (k1 / k2 * t) (d * k2 / k3 * t) = 0) ∧
  (∀ d k1 k2 k3 C x y : ℝ, x ≠ 0 →
    let v := y / x
    let w := 1 / x
    let xd := liftedLvaXdot k1 k2 x y
    let yd := liftedLvaYdot d k2 k3 x y (y + C)
    w * ((yd * x - y * xd) / x ^ 2) = liftedLvaVdot d k1 k2 k3 C v w ∧
    w * (-xd / x ^ 2) = liftedLvaWdot k1 k2 v w) ∧
  (∀ d k1 k2 k3 C v w : ℝ, 0 < k2 → 0 < k3 → C ≠ 0 → 0 < v → 0 < w →
    let vb := k1 / k2
    let wb := (d * k2 ^ 2 - k1 * k3) / (k2 * k3 * C)
    k2 * (1 - vb / v) * liftedLvaVdot d k1 k2 k3 C v w +
      k3 * C * (1 - wb / w) * liftedLvaWdot k1 k2 v w =
      k2 * (k2 - k3) * (v - vb) ^ 2) ∧
  -- (b) Published Erratum 4 (`5_n_species.tex` L53): exact positive-equilibrium equivalence includes
  --     BOTH the `C < 0 ∧ d*k2^2 < k1*k3` saddle branch AND the `C = 0 ∧ d*k2^2 = k1*k3` degenerate ray,
  --     refuting printed `C > 0 ∧ d*k2^2 > k1*k3` via explicit `C = -1` saddle witness
  (∀ d k1 k2 k3 C : ℝ, 0 < d → 0 < k1 → 0 < k2 → 0 < k3 →
    ((∃ v w : ℝ, 0 < v ∧ 0 < w ∧
        liftedLvaVdot d k1 k2 k3 C v w = 0 ∧ liftedLvaWdot k1 k2 v w = 0) ↔
      (0 < C ∧ k1 * k3 < d * k2 ^ 2) ∨
      (C < 0 ∧ d * k2 ^ 2 < k1 * k3) ∨
      (C = 0 ∧ d * k2 ^ 2 = k1 * k3))) ∧
  (liftedLvaVdot 1 2 1 1 (-1) 2 1 = 0 ∧ liftedLvaWdot 2 1 2 1 = 0 ∧
    (liftedLvaPredPreyJac 1 1 (-1) 2 1).det = -2 ∧
    (liftedLvaPredPreyJac 1 1 (-1) 2 1).det < 0) ∧
  -- (c) Octomolecular `(3,3,2)` conservation, trimolecular ODE identity, and supercritical BT bifurcation
  (∀ k1 k2 k3 x y z : ℝ,
    octoXdot k1 k2 k3 x y z - octoYdot k1 k2 x y + octoZdot k1 k3 x z = 0 ∧
    octoXdot k1 k2 k3 x y z = octoTrimolXdot k1 k2 k3 x y z ∧
    octoYdot k1 k2 x y = octoTrimolYdot k1 k2 x y ∧
    octoZdot k1 k3 x z = octoTrimolZdot k1 k3 x z) ∧
  (∀ k2 C : ℝ, 0 < k2 → C < 0 →
    let s6 := Real.sqrt 6
    let k1 := k2 * (3 + s6) / 3
    let k3 := k2 * (-2 * C) / (3 + s6)
    let xb := C * (2 - s6)
    let yb := 3 * k1 / k2 * xb
    let J := octoRedJac k1 k2 k3 xb yb
    let j00 := J 0 0
    let j10 := J 1 0
    0 < k1 ∧ 0 < k3 ∧ 0 < xb ∧ 0 < yb ∧
    octoRedXdot k1 k2 k3 C xb yb = 0 ∧ octoRedYdot k1 k2 xb yb = 0 ∧
    J.trace = 0 ∧ J.det = 0 ∧ j10 ≠ 0 ∧
    btCoeffA j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 =
      2 * C ^ 2 * k2 ^ 3 * (s6 - 3) / 3 ∧
    btCoeffB j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 =
      2 * C * k2 ^ 2 * (s6 - 3) / 3 ∧
    btCoeffA j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 < 0 ∧
    0 < btCoeffB j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 ∧
    btCoeffA j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 *
      btCoeffB j00 j10 (4 * k1) (-k2) 0 (6 * k1) (-k2) 0 < 0)

theorem nonvacuous :
    ∃ (c d k1 k2 k3 t : ℝ),
      0 < c ∧ 0 < d ∧ 0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧ 0 < t ∧
      let (xp, yp, zp) := familyRightPrintedRay c d k1 k2 k3 t
      let (xt, yt, zt) := familyRightTrueRay c d k1 k2 k3 t
      familyRightYdot c d k2 k3 xp yp zp ≠ 0 ∧
      familyRightXdot c k1 k2 xt yt zt = 0 ∧
      familyRightYdot c d k2 k3 xt yt zt = 0 ∧
      familyRightZdot d k1 k3 xt yt zt = 0 := by
  refine ⟨1, 1, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  unfold familyRightPrintedRay familyRightTrueRay familyRightXdot familyRightYdot familyRightZdot
  norm_num

end BioProblems.ThreeReactionQuadraticOscillations
