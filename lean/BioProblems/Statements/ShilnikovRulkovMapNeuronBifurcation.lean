import Mathlib

/-!
# Subthreshold Oscillations in a Map-Based Neuron Model

Formal specification for Andrey L. Shilnikov and Nikolai F. Rulkov (2004),
Phys. Lett. A 328:177-184 (DOI:10.1016/j.physleta.2004.05.062), arXiv:q-bio/0406007.
Encodes the piecewise-parabolic fast-slow 2D neuron map (L103-L124), parabolic continuity
and fixed point (L119-L120, L206-L210), Jacobian and Andronov-Hopf / Neimark-Sacker curve
with unit-circle multipliers (L222-L238), rotation normal-form conjugacy (L274-L312),
exact evaluation of Kuznetsov first Lyapunov coefficient L1 = -1/4 together with the
published L335 erratum (printed -(2-mu)/(4*(4-mu)) differing by -1/(2*(4-mu)) and flipping
sign for 2 < mu < 4) and L201 domain-sign audit, and exact inverse-map recovery (L636-L650).
-/

namespace BioProblems.ShilnikovRulkovMapNeuronBifurcation

/-- Parabolic segment of the fast map f_alpha(x, y + beta) (L120). -/
def fastParabola (alpha beta x y : ℝ) : ℝ :=
  alpha * x + (x + 1) ^ 2 + y + beta

/-- Left horizontal plateau value of f_alpha(x, y + beta) (L119). -/
noncomputable def fastPlateau (alpha beta y : ℝ) : ℝ :=
  -(alpha ^ 2) / 4 - alpha + y + beta

/-- Slow map update y_bar = y - mu * (x + 1 - sigma) (L104). -/
def slowMap (mu sigma x y : ℝ) : ℝ :=
  y - mu * (x + 1 - sigma)

/-- Fixed point coordinates (x_fp, y_fp) on the parabolic branch (L206, L210). -/
def fixedPointX (sigma : ℝ) : ℝ := sigma - 1
def fixedPointY (alpha beta sigma : ℝ) : ℝ := (sigma - 1) * (1 - alpha) - sigma ^ 2 - beta

/-- Jacobian matrix J of the 2D map at the parabolic fixed point (L222-L226). -/
def mapJacobian (alpha mu sigma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![alpha + 2 * sigma, 1; -mu, 1]

/-- Critical Andronov-Hopf / Neimark-Sacker bifurcation parameter alpha_AH (L232). -/
def alphaAH (mu sigma : ℝ) : ℝ := -2 * sigma + 1 - mu

/-- Rotation conjugacy matrix P (L278-L283). -/
noncomputable def conjMat (psi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; Real.sin psi, 1 - Real.cos psi]

/-- Rotation matrix R(psi) (L292-L295). -/
noncomputable def rotMat (psi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos psi, -Real.sin psi; Real.sin psi, Real.cos psi]

/-- Exact complex normal-form coefficients c20, c11, c02 (L310-L312). -/
noncomputable def coeffC20 (psi : ℝ) : ℂ :=
  ((Real.tan (psi / 2) : ℂ) - Complex.I) / 2

noncomputable def coeffC11 (psi : ℝ) : ℂ :=
  (Complex.I - (Real.tan (psi / 2) : ℂ)) / 2

noncomputable def coeffC02 (psi : ℝ) : ℂ :=
  ((Real.tan (psi / 2) : ℂ) - Complex.I) / 2

/-- Verbatim Kuznetsov first Lyapunov formula L329 evaluated directly on (c20, c11, c02). -/
noncomputable def lyapunovL329 (psi : ℝ) : ℝ :=
  let e : ℂ := Complex.exp (Complex.I * (psi : ℂ))
  let em2 : ℂ := Complex.exp (-2 * Complex.I * (psi : ℂ))
  let c20 := coeffC20 psi
  let c11 := coeffC11 psi
  let c02 := coeffC02 psi
  (-(((1 - 2 * e) * em2 * c20 * c11) / (2 * (1 - e))).re -
    Complex.normSq c11 / 2 - Complex.normSq c02 / 4)

/-- Printed closed-form expression in L335: -(2 - mu) / (4 * (4 - mu)). -/
noncomputable def lyapunovPrintedL335 (mu : ℝ) : ℝ :=
  -(2 - mu) / (4 * (4 - mu))

/-- Appendix inverse-map formula for x in terms of (x_bar, y_bar) (L649-L650). -/
noncomputable def inverseMapX (alpha beta mu sigma xBar yBar : ℝ) : ℝ :=
  -(2 + alpha + mu) / 2 +
    Real.sqrt ((2 + alpha + mu) ^ 2 / 4 - (1 + beta + mu * (1 - sigma) - xBar + yBar))

/-- Statement 1: Parabolic continuity at the vertex x = -1 - alpha/2, exact minimum value,
    and unique fixed point on the parabolic segment (L119-L120, L206-L210). -/
def StatementParabolaAndFixedPoint : Prop :=
  (∀ alpha beta y x : ℝ,
    fastParabola alpha beta (-1 - alpha / 2) y = fastPlateau alpha beta y ∧
    fastPlateau alpha beta y ≤ fastParabola alpha beta x y) ∧
  (∀ alpha beta mu sigma : ℝ, mu ≠ 0 →
    fastParabola alpha beta (fixedPointX sigma) (fixedPointY alpha beta sigma) = fixedPointX sigma ∧
    slowMap mu sigma (fixedPointX sigma) (fixedPointY alpha beta sigma) = fixedPointY alpha beta sigma ∧
    (-1 - alpha / 2 ≤ fixedPointX sigma ∧ fixedPointX sigma ≤ 0 ↔ -alpha / 2 ≤ sigma ∧ sigma ≤ 1))

/-- Statement 2: Jacobian determinant/trace, Andronov-Hopf curve alpha_AH = -2*sigma + 1 - mu,
    and exact unit-circle complex multipliers for 0 < mu < 4 (L222-L238). -/
def StatementHopfCurveAndMultipliers : Prop :=
  (∀ alpha mu sigma : ℝ,
    (mapJacobian alpha mu sigma).trace = alpha + 2 * sigma + 1 ∧
    (mapJacobian alpha mu sigma).det = alpha + mu + 2 * sigma) ∧
  (∀ mu sigma : ℝ,
    (mapJacobian (alphaAH mu sigma) mu sigma).det = 1 ∧
    (mapJacobian (alphaAH mu sigma) mu sigma).trace = 2 - mu) ∧
  (∀ mu : ℝ, 0 < mu → mu < 4 →
    (1 - mu / 2) ^ 2 + (Real.sqrt (mu * (4 - mu)) / 2) ^ 2 = 1)

/-- Statement 3: Exact similarity P * R(psi) = A * P and quadratic pullback
    P * [(cos psi - 1)/sin psi, 1]^T = [1, 0]^T with (cos psi - 1)/sin psi = -tan(psi/2) (L274-L301). -/
def StatementRotationNormalForm : Prop :=
  ∀ psi : ℝ, Real.sin psi ≠ 0 →
    let mu := 2 * (1 - Real.cos psi)
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 - mu, 1; -mu, 1]
    (conjMat psi).det = -Real.sin psi ∧
    A * conjMat psi = conjMat psi * rotMat psi ∧
    (Real.cos psi - 1) / Real.sin psi = -Real.tan (psi / 2) ∧
    (conjMat psi).mulVec ![(Real.cos psi - 1) / Real.sin psi, 1] = ![1, 0]

/-- Statement 4: Exact evaluation of Kuznetsov formula L329 yields the constant -1/4 for all
    psi with sin psi != 0 and cos psi != -1, refuting the printed formula L335 with exact
    discrepancy -1/(2*(4-mu)) != 0 and opposite sign at mu = 5/2 (plus L201 vertex sign erratum). -/
def StatementFirstLyapunovAndPublishedErrata : Prop :=
  (∀ psi : ℝ, Real.sin psi ≠ 0 → Real.cos psi ≠ -1 →
    let mu := 2 * (1 - Real.cos psi)
    lyapunovL329 psi = -(1 / 4 : ℝ) ∧
    lyapunovPrintedL335 mu = -(1 / 4 : ℝ) * Real.cos psi / (Real.cos psi + 1) ∧
    lyapunovL329 psi - lyapunovPrintedL335 mu = -(1 : ℝ) / (2 * (4 - mu)) ∧
    lyapunovL329 psi ≠ lyapunovPrintedL335 mu) ∧
  (lyapunovPrintedL335 (5 / 2) = 1 / 12 ∧ 0 < lyapunovPrintedL335 (5 / 2)) ∧
  (∀ alpha : ℝ, alpha ≠ 0 → alpha ^ 2 / 2 ≠ -(alpha ^ 2) / 4)

/-- Statement 5: Exact recovery of x from (x_bar, y_bar) via the Appendix inverse map L649
    for every x >= -1 - (alpha + mu)/2 (covering the entire parabolic segment when mu >= 0). -/
def StatementInverseMapRecovery : Prop :=
  ∀ alpha beta mu sigma x y : ℝ,
    -1 - (alpha + mu) / 2 ≤ x →
    let xBar := fastParabola alpha beta x y
    let yBar := slowMap mu sigma x y
    xBar - yBar = alpha * x + (x + 1) ^ 2 + mu * (x + 1 - sigma) + beta ∧
    inverseMapX alpha beta mu sigma xBar yBar = x

theorem nonvacuous :
    ∃ mu : ℝ, 0 < mu ∧ mu < 4 ∧ lyapunovPrintedL335 mu = 1 / 12 := by
  refine ⟨5 / 2, by norm_num, by norm_num, ?_⟩
  unfold lyapunovPrintedL335
  norm_num

end BioProblems.ShilnikovRulkovMapNeuronBifurcation
