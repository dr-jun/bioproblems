import Mathlib

/-!
# Recurrent Neural Chemical Reaction Networks that Approximate Arbitrary Dynamics

Formal specification for Alexander Dack, Benjamin Qureshi, Thomas E. Ouldridge, and Tomislav Plesa
(2026), *Cell Systems* 17(5):101572 (DOI:10.1016/j.cels.2026.101572), arXiv:2406.03456.

Encodes:
1. Chemical activation function `sigma_gamma(z)` (`eq:smoothmax_perceptron_ode`, L436-L439;
   `eq:smu_activation`, L447-L454): unique positive root, dual-rail symmetry, sharp `sqrt(gamma)`
   ReLU envelope, derivative in `(0, 1)`, and algebraic proof of non-polynomiality (`L1292`).
2. Mass-action stoichiometry equivalence (`eq:CRN_single_layer`, L1217-L1225), uniform Jacobian
   contraction (`<= -2*sqrt(gamma)`), global Lyapunov decay on `[0, infty)`, and exact closed-form
   Riccati flow proving nonnegativity and global exponential convergence (`eq:single_layer_RRE_fast`,
   L1315-L1328).
3. Universal approximation reduction (`Theorem A.1`, L1242-L1343): weighted-residual transfer
   (`eq:quasi_static_aux` -> `eq:quasi_static`), explicit Gronwall regular-perturbation bound
   `c_1 = (exp(K*T) - 1)/K` (`eq:regular`), triangle combination (`eq:dynamical`), and 2-layer
   RNCRN QSSA exactness (`eq:multi_layer_RRE_quasistatic`--`eq:multi_layer_RRE_reduced`, L1416-L1432).
4. Carleman 6D comparison CRN (`Appendix E`, `eq:RRE_analytic_high_order`, L2222-L2345): exact
   reciprocal-defect evolution laws, circle conservation, exact embedding of `x' = sin(x)`, and an
   explicit positive-orthant finite-time blow-up family `z_5(t) -> +infty` at
   `t* = -(1/4)*log(1 - 4/(delta^2 * z50))`, rigorously proving the RNCRN vs Carleman hazard contrast.
5. DNA strand-displacement rescaling (`Appendix C`, `eq:single_layer_RRE_full_sin_bi_stable_rescaled`,
   L1740-L1765) and verbatim audit of two published errata:
   (a) constant-fuel DNA-RNCRN zero-order catalyst double-buffering `gamma_buf^2` (`eq:dna_simple_rncrn`,
       L1928-L1944), and
   (b) erroneous chemical perceptron equilibrium values `b_1..b_6` in `Appendix D.3` (`L2070-L2075`)
       for `eq:coefficents_oscill` (`L1579-L1606`), with corrected enclosures and global `(x_1, x_2)`
       inconsistency proof.
-/

namespace BioProblems.RecurrentNeuralCRNApproximation

/-- Chemical activation function `sigma_gamma(z) = (z + sqrt(z^2 + 4*gamma)) / 2` (eq. 4, L447-L451). -/
noncomputable def sigmaGamma (gamma z : ℝ) : ℝ :=
  (z + Real.sqrt (z ^ 2 + 4 * gamma)) / 2

/-- Right-hand side of the chemical perceptron ODE `dy/dt = gamma + z*y - y^2` (eq. 3, L436-L439). -/
def perceptronRHS (gamma z y : ℝ) : ℝ :=
  gamma + z * y - y ^ 2

/-- Mass-action stoichiometry sign-magnitude product `sign(c) * |c|` from eq. (14) (L1217-L1225). -/
noncomputable def massActionSignRate (c : ℝ) : ℝ :=
  (if c < 0 then (-1 : ℝ) else if c = 0 then 0 else 1) * |c|

/-- Exact closed-form Riccati solution of the fast adjoined chemical perceptron ODE
    `dy/dtau = gamma + z*y - y^2`, `y(0) = b` (eq. 18, L1315-L1321). -/
noncomputable def fastPerceptronFlow (gamma z b tau : ℝ) : ℝ :=
  let r := Real.sqrt (z ^ 2 + 4 * gamma)
  let yStar := (z + r) / 2
  let yNeg := (z - r) / 2
  (yStar * (b - yNeg) - yNeg * (b - yStar) * Real.exp (-r * tau)) /
    ((b - yNeg) - (b - yStar) * Real.exp (-r * tau))

/-- Reduced single-layer RNCRN vector field `g_i(x)` (eq. 7 / eq. 15, L520-L526, L1234-L1240). -/
noncomputable def reducedVectorField {N M : ℕ}
    (beta : Fin N → ℝ) (alpha : Fin N → Fin M → ℝ)
    (omega : Fin M → Fin N → ℝ) (theta : Fin M → ℝ)
    (gamma : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  beta i + x i * ∑ j : Fin M, alpha i j * sigmaGamma gamma ((∑ k : Fin N, omega j k * x k) + theta j)

/-- Exact 6-variable Carleman-embedded CRN vector field for `dx_1/dt = sin(x_1)` (eq. 35, L2257-L2275). -/
def carlemanDx1 (x1 z1 z3 : ℝ) : ℝ := -2 * x1 * z3 + z1
def carlemanDz1 (z1 z2 z4 : ℝ) : ℝ := 4 - 2 * z1 - 2 * z1 * z2 * z4 + z1 * z2
def carlemanDz2 (z1 z2 z5 : ℝ) : ℝ := -4 * z2 * z5 + 4 * z1 - z1 ^ 2 * z2 * z5
def carlemanDz3 (z1 z3 : ℝ) : ℝ := 2 * z3 ^ 2 - z1 * z3 ^ 2
def carlemanDz4 (z2 z4 : ℝ) : ℝ := 2 * z4 - 4 * z4 ^ 2 - z2 * z4 + 2 * z2 * z4 ^ 2
def carlemanDz5 (z1 z5 : ℝ) : ℝ := 4 * z5 ^ 2 - 4 * z1 * z5 ^ 2 + z1 ^ 2 * z5 ^ 2

/-- Explicit finite-time blow-up time `t* = -(1/4) * log(1 - 4 / (delta^2 * z50))`
    for the invariant-plane `z_4 = 1/2` family of eq. (35)/(36) (L2257-L2345). -/
noncomputable def carlemanBlowUpTime (delta z50 : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (1 - 4 / (delta ^ 2 * z50))

/-- Exact published oscillatory RNCRN weights `omega_{j,1}, omega_{j,2}` and biases `theta_j`
    from eq. (20) (L1579-L1606). -/
noncomputable def oscW1 : Fin 6 → ℝ
  | 0 => 290 / 1000
  | 1 => 466 / 1000
  | 2 => -2195 / 1000
  | 3 => -1584 / 1000
  | 4 => -290 / 1000
  | 5 => 2182 / 1000

noncomputable def oscW2 : Fin 6 → ℝ
  | 0 => -572 / 1000
  | 1 => 112 / 1000
  | 2 => -15 / 1000
  | 3 => -226 / 1000
  | 4 => -716 / 1000
  | 5 => 788 / 1000

noncomputable def oscTheta : Fin 6 → ℝ
  | 0 => -1833 / 1000
  | 1 => -2452 / 1000
  | 2 => 8979 / 1000
  | 3 => 2420 / 1000
  | 4 => 344 / 1000
  | 5 => -6624 / 1000

/-- Verbatim printed equilibrium initial values `b_j` from Appendix D.3 (L2073-L2075). -/
noncomputable def printedOscB : Fin 6 → ℝ
  | 0 => 179 / 100
  | 1 => 17 / 100
  | 2 => 20 / 100
  | 3 => 419 / 100
  | 4 => 42 / 100
  | 5 => 122 / 100

/-- Statement 1: Chemical activation function `sigma_gamma(z)` (eq. 3-4, L436-L454; L1292):
    strict positivity, unique nonnegative root of `gamma + z*y - y^2 = 0`, dual-rail product and
    difference identities, sharp ReLU `sqrt(gamma)` envelope, exact derivative in `(0, 1)`, and
    rigorous algebraic proof that `sigma_gamma` is non-polynomial for every `gamma > 0`. -/
def StatementChemicalActivationAndNonPolynomiality : Prop :=
  ∀ gamma : ℝ, 0 < gamma →
    (∀ z : ℝ,
      0 < sigmaGamma gamma z ∧
      perceptronRHS gamma z (sigmaGamma gamma z) = 0 ∧
      (∀ y : ℝ, 0 ≤ y → (perceptronRHS gamma z y = 0 ↔ y = sigmaGamma gamma z)) ∧
      sigmaGamma gamma z * sigmaGamma gamma (-z) = gamma ∧
      sigmaGamma gamma z - sigmaGamma gamma (-z) = z ∧
      max z 0 < sigmaGamma gamma z ∧
      sigmaGamma gamma z ≤ max z 0 + Real.sqrt gamma ∧
      HasDerivAt (sigmaGamma gamma) (sigmaGamma gamma z / Real.sqrt (z ^ 2 + 4 * gamma)) z ∧
      0 < sigmaGamma gamma z / Real.sqrt (z ^ 2 + 4 * gamma) ∧
      sigmaGamma gamma z / Real.sqrt (z ^ 2 + 4 * gamma) < 1) ∧
    (sigmaGamma gamma 0 - max (0 : ℝ) 0 = Real.sqrt gamma) ∧
    (∀ p : Polynomial ℝ, ∃ z : ℝ, Polynomial.eval z p ≠ sigmaGamma gamma z)

/-- Statement 2: Mass-action stoichiometry equivalence (eq. 14, L1217-L1225), uniform Jacobian
    contraction `<= -2*sqrt(gamma)`, global quadratic Lyapunov decay on `[0, infty)`, and exact
    closed-form Riccati flow proving nonnegativity and global exponential convergence to
    `sigma_gamma(z)` for every `b >= 0` (eq. 18, L1315-L1328). -/
def StatementFastPerceptronStabilityAndClosedFormFlow : Prop :=
  (∀ c : ℝ, massActionSignRate c = c) ∧
  (∀ gamma z : ℝ, 0 < gamma →
    HasDerivAt (perceptronRHS gamma z) (z - 2 * sigmaGamma gamma z) (sigmaGamma gamma z) ∧
    z - 2 * sigmaGamma gamma z = -Real.sqrt (z ^ 2 + 4 * gamma) ∧
    -Real.sqrt (z ^ 2 + 4 * gamma) ≤ -2 * Real.sqrt gamma) ∧
  (∀ gamma z y : ℝ, 0 < gamma → 0 ≤ y →
    (y - sigmaGamma gamma z) * perceptronRHS gamma z y =
      -((y - sigmaGamma gamma z) ^ 2 * (y + sigmaGamma gamma (-z))) ∧
    (y - sigmaGamma gamma z) * perceptronRHS gamma z y ≤
      -(gamma / sigmaGamma gamma z) * (y - sigmaGamma gamma z) ^ 2) ∧
  (∀ gamma z b : ℝ, 0 < gamma → 0 ≤ b →
    fastPerceptronFlow gamma z b 0 = b ∧
    (∀ tau : ℝ, 0 ≤ tau → 0 ≤ fastPerceptronFlow gamma z b tau) ∧
    (∀ tau : ℝ, 0 ≤ tau →
      HasDerivAt (fastPerceptronFlow gamma z b)
        (perceptronRHS gamma z (fastPerceptronFlow gamma z b tau)) tau) ∧
    (∀ tau : ℝ, 0 ≤ tau →
      |fastPerceptronFlow gamma z b tau - sigmaGamma gamma z| ≤
        (Real.sqrt (z ^ 2 + 4 * gamma) * sigmaGamma gamma z / gamma) *
          |b - sigmaGamma gamma z| * Real.exp (-Real.sqrt (z ^ 2 + 4 * gamma) * tau)) ∧
    Filter.Tendsto (fastPerceptronFlow gamma z b) Filter.atTop (nhds (sigmaGamma gamma z)))

/-- Statement 3: Theorem A.1 universal approximation reduction (L1242-L1343) and 2-layer QSSA
    (L1416-L1432): weighted-residual transfer `|rho_i| <= eps / X_i -> |g_i - f_i| <= eps`,
    explicit Gronwall regular-perturbation bound `|xTilde_i(t) - xBar_i(t)| <= ((exp(K*T)-1)/K)*eps`,
    triangle-inequality dynamical combination `c_1*eps + c_2*mu`, and exact 2-layer fast equilibrium. -/
def StatementUniversalApproximationReductionAndGronwall : Prop :=
  (∀ (N M : ℕ) (f : (Fin N → ℝ) → (Fin N → ℝ))
      (beta : Fin N → ℝ) (alpha : Fin N → Fin M → ℝ)
      (omega : Fin M → Fin N → ℝ) (theta : Fin M → ℝ)
      (gamma eps : ℝ) (X x : Fin N → ℝ),
      0 < gamma → 0 ≤ eps →
      (∀ i, 0 < x i ∧ x i ≤ X i) →
      (∀ i, |(f x i - beta i) / x i -
        ∑ j : Fin M, alpha i j * sigmaGamma gamma ((∑ k : Fin N, omega j k * x k) + theta j)| ≤
          eps / X i) →
      ∀ i, |reducedVectorField beta alpha omega theta gamma x i - f x i| ≤ eps) ∧
  (∀ (N : ℕ) (f g : (Fin N → ℝ) → (Fin N → ℝ))
      (Kset : Set (Fin N → ℝ)) (K : NNReal) (T eps : ℝ)
      (xBar xTilde : ℝ → Fin N → ℝ),
      0 < (K : ℝ) → 0 ≤ T → 0 ≤ eps →
      LipschitzOnWith K f Kset →
      (∀ x ∈ Kset, ∀ i, |g x i - f x i| ≤ eps) →
      ContinuousOn xBar (Set.Icc 0 T) →
      ContinuousOn xTilde (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt xBar (f (xBar t)) (Set.Ici t) t) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt xTilde (g (xTilde t)) (Set.Ici t) t) →
      (∀ t ∈ Set.Ico 0 T, xBar t ∈ Kset ∧ xTilde t ∈ Kset) →
      xTilde 0 = xBar 0 →
      ∀ t ∈ Set.Icc 0 T, ∀ i,
        |xTilde t i - xBar t i| ≤ ((Real.exp ((K : ℝ) * T) - 1) / (K : ℝ)) * eps) ∧
  (∀ (N : ℕ) (T c1 c2 eps mu : ℝ) (xBar xTilde xFull : ℝ → Fin N → ℝ),
      (∀ t ∈ Set.Icc 0 T, ∀ i, |xTilde t i - xBar t i| ≤ c1 * eps) →
      (∀ t ∈ Set.Icc 0 T, ∀ i, |xFull t i - xTilde t i| ≤ c2 * mu) →
      ∀ t ∈ Set.Icc 0 T, ∀ i, |xFull t i - xBar t i| ≤ c1 * eps + c2 * mu) ∧
  (∀ (N M1 M2 : ℕ) (w1 : Fin M1 → Fin N → ℝ) (th1 : Fin M1 → ℝ)
      (w2 : Fin M2 → Fin M1 → ℝ) (th2 : Fin M2 → ℝ) (gamma : ℝ) (x : Fin N → ℝ),
      0 < gamma →
      let y1 : Fin M1 → ℝ := fun j1 => sigmaGamma gamma ((∑ i : Fin N, w1 j1 i * x i) + th1 j1)
      let y2 : Fin M2 → ℝ := fun j2 => sigmaGamma gamma ((∑ k : Fin M1, w2 j2 k * y1 k) + th2 j2)
      (∀ j1, 0 < y1 j1 ∧ perceptronRHS gamma ((∑ i : Fin N, w1 j1 i * x i) + th1 j1) (y1 j1) = 0) ∧
      (∀ j2, 0 < y2 j2 ∧ perceptronRHS gamma ((∑ k : Fin M1, w2 j2 k * y1 k) + th2 j2) (y2 j2) = 0))

/-- Statement 4: Appendix E 6D Carleman CRN (eq. 35-36, L2257-L2345): exact reciprocal-defect
    evolution identities and circle conservation, exact embedding of `x'(t) = sin(x(t))`, and an
    explicit positive-orthant finite-time blow-up family `z_5(t) -> +infty` as `t -> tStar-`. -/
def StatementCarlemanInvariantsAndFiniteTimeBlowUp : Prop :=
  (∀ x1 z1 z2 z3 z4 z5 : ℝ,
    carlemanDx1 x1 z1 z3 * z3 + x1 * carlemanDz3 z1 z3 = -z1 * z3 * (x1 * z3 - 1) ∧
    carlemanDz1 z1 z2 z4 * z4 + z1 * carlemanDz4 z2 z4 = -4 * z4 * (z1 * z4 - 1) ∧
    carlemanDz2 z1 z2 z5 * z5 + z2 * carlemanDz5 z1 z5 = -4 * z1 * z5 * (z2 * z5 - 1) ∧
    carlemanDz4 z2 z4 = z4 * (2 - z2) * (1 - 2 * z4) ∧
    carlemanDz5 z1 z5 = (z1 - 2) ^ 2 * z5 ^ 2 ∧
    (x1 * z3 = 1 → z1 * z4 = 1 → z2 * z5 = 1 →
      2 * (z1 - 2) * carlemanDz1 z1 z2 z4 + 2 * (z2 - 2) * carlemanDz2 z1 z2 z5 = 0)) ∧
  (∀ (x : ℝ → ℝ) (t : ℝ),
    HasDerivAt x (Real.sin (x t)) t → x t ≠ 0 →
    let z1 := fun s => 2 + Real.sin (x s)
    let z2 := fun s => 2 + Real.cos (x s)
    let z3 := fun s => (x s)⁻¹
    let z4 := fun s => (z1 s)⁻¹
    let z5 := fun s => (z2 s)⁻¹
    HasDerivAt x (carlemanDx1 (x t) (z1 t) (z3 t)) t ∧
    HasDerivAt z1 (carlemanDz1 (z1 t) (z2 t) (z4 t)) t ∧
    HasDerivAt z2 (carlemanDz2 (z1 t) (z2 t) (z5 t)) t ∧
    HasDerivAt z3 (carlemanDz3 (z1 t) (z3 t)) t ∧
    HasDerivAt z4 (carlemanDz4 (z2 t) (z4 t)) t ∧
    HasDerivAt z5 (carlemanDz5 (z1 t) (z5 t)) t) ∧
  (∀ a1 delta z50 : ℝ, 0 < a1 → 0 < delta → 0 < z50 → 4 < delta ^ 2 * z50 →
    let tStar := carlemanBlowUpTime delta z50
    let x1 := fun t => a1 + (delta / 2) * (1 - Real.exp (-2 * t))
    let z1 := fun t => 2 + delta * Real.exp (-2 * t)
    let z2 := fun t => 1 / z50 - (delta ^ 2 / 4) * (1 - Real.exp (-4 * t))
    let z3 := fun t => (x1 t)⁻¹
    let z4 := fun _ : ℝ => (1 / 2 : ℝ)
    let z5 := fun t => (z2 t)⁻¹
    0 < tStar ∧
    (∀ t : ℝ, 0 ≤ t → t < tStar →
      0 < x1 t ∧ 0 < z1 t ∧ 0 < z2 t ∧ 0 < z3 t ∧ 0 < z4 t ∧ 0 < z5 t ∧
      HasDerivAt x1 (carlemanDx1 (x1 t) (z1 t) (z3 t)) t ∧
      HasDerivAt z1 (carlemanDz1 (z1 t) (z2 t) (z4 t)) t ∧
      HasDerivAt z2 (carlemanDz2 (z1 t) (z2 t) (z5 t)) t ∧
      HasDerivAt z3 (carlemanDz3 (z1 t) (z3 t)) t ∧
      HasDerivAt z4 (carlemanDz4 (z2 t) (z4 t)) t ∧
      HasDerivAt z5 (carlemanDz5 (z1 t) (z5 t)) t) ∧
    Filter.Tendsto z5 (nhdsWithin tStar (Set.Iio tStar)) Filter.atTop)

/-- Statement 5: DNA strand-displacement rescaling (eq. 22, L1740-L1765), general buffering
    double-scaling erratum proof for eq. (27) (L1928-L1944), and verbatim refutation plus
    corrected bounds and global `(x_1, x_2)` inconsistency for the 6 erroneous Appendix D.3
    equilibrium values `b_1..b_6` (L1579-L1606, L2070-L2075). -/
def StatementDNAImplementationAndPublishedErrataAudit : Prop :=
  (∀ (kappa sig mu gamma th om : ℝ) (x y : ℝ → ℝ) (tau : ℝ),
    0 < kappa → 0 < sig → 0 < mu →
    HasDerivAt y (gamma / mu + (th / mu) * y (tau / kappa) +
      (om / mu) * x (tau / kappa) * y (tau / kappa) - (1 / mu) * (y (tau / kappa)) ^ 2) (tau / kappa) →
    let xBar := fun s => sig * x (s / kappa)
    let yBar := fun s => sig * y (s / kappa)
    HasDerivAt yBar
      ((gamma * sig) / (mu * kappa) + (th / (mu * kappa)) * yBar tau +
        (om / (mu * kappa * sig)) * xBar tau * yBar tau -
        (1 / (mu * kappa * sig)) * (yBar tau) ^ 2) tau) ∧
  (∀ gBuf k0 delta : ℝ, 1 < gBuf → 0 < k0 → 0 < delta →
    let kC_scaled := gBuf * (k0 / delta)
    let C_double := gBuf * delta
    (kC_scaled * C_double) / gBuf = gBuf * k0 ∧
    (kC_scaled * C_double) / gBuf ≠ k0 ∧
    (kC_scaled * delta) / gBuf = k0 ∧
    (kC_scaled * (C_double / gBuf)) / gBuf = k0) ∧
  (∀ j : Fin 6,
    let z := oscW1 j * 2 + oscW2 j * 4 + oscTheta j
    perceptronRHS 1 z (printedOscB j) ≠ 0) ∧
  (let z : Fin 6 → ℝ := fun j => oscW1 j * 2 + oscW2 j * 4 + oscTheta j;
    perceptronRHS 1 (z 0) (printedOscB 0) = -854249 / 100000 ∧
    perceptronRHS 1 (z 1) (printedOscB 1) = 39443 / 50000 ∧
    perceptronRHS 1 (z 2) (printedOscB 2) = 9329 / 5000 ∧
    perceptronRHS 1 (z 3) (printedOscB 3) = -1173899 / 50000 ∧
    perceptronRHS 1 (z 4) (printedOscB 4) = -299 / 625 ∧
    perceptronRHS 1 (z 5) (printedOscB 5) = 3749 / 6250 ∧
    (26 / 100 < sigmaGamma 1 (z 0) ∧ sigmaGamma 1 (z 0) < 27 / 100) ∧
    (59 / 100 < sigmaGamma 1 (z 1) ∧ sigmaGamma 1 (z 1) < 60 / 100) ∧
    (473 / 100 < sigmaGamma 1 (z 2) ∧ sigmaGamma 1 (z 2) < 475 / 100) ∧
    (47 / 100 < sigmaGamma 1 (z 3) ∧ sigmaGamma 1 (z 3) < 48 / 100) ∧
    (29 / 100 < sigmaGamma 1 (z 4) ∧ sigmaGamma 1 (z 4) < 30 / 100) ∧
    (154 / 100 < sigmaGamma 1 (z 5) ∧ sigmaGamma 1 (z 5) < 155 / 100)) ∧
  (¬ ∃ x1 x2 : ℝ,
    perceptronRHS 1 (oscW1 0 * x1 + oscW2 0 * x2 + oscTheta 0) (printedOscB 0) = 0 ∧
    perceptronRHS 1 (oscW1 1 * x1 + oscW2 1 * x2 + oscTheta 1) (printedOscB 1) = 0 ∧
    perceptronRHS 1 (oscW1 2 * x1 + oscW2 2 * x2 + oscTheta 2) (printedOscB 2) = 0)

theorem nonvacuous :
    ∃ gamma z delta z50 : ℝ,
      0 < gamma ∧ 0 < delta ∧ 0 < z50 ∧ 4 < delta ^ 2 * z50 ∧
      sigmaGamma gamma z = 1 ∧
      perceptronRHS gamma z 1 = 0 := by
  refine ⟨1, 0, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold sigmaGamma
    norm_num
  · unfold perceptronRHS
    norm_num

end BioProblems.RecurrentNeuralCRNApproximation
