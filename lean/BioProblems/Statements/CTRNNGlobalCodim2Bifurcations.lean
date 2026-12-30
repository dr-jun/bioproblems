import Mathlib

/-!
# The Global Structure of Codimension-2 Local Bifurcations in Continuous-Time Recurrent Neural Networks

Formal specification for Randall D. Beer (2022), *Biological Cybernetics* 116(4):501-515
(DOI:10.1007/s00422-022-00938-5), arXiv:2111.04547 (`q-bio.NC, cs.NE`).

Encodes:
1. Logistic sigmoid calculus, inverse-derivative branches (`eq:DSigmaInverse`, L154), higher-derivative
   substitutions (`eq:PsiPrimeSubst`, `eq:PsiPrimePrimeSubst`, L167-L172), and the complete 1-neuron
   saddle-node / cusp bifurcation chart (L572-L589).
2. General 2-neuron CTRNN Jacobian, nullvectors, cusp quadratic coefficient, and Bogdanov-Takens closed
   form (L622-L746, L866-L873), together with verbatim audits of published errata at L625, L701, L727,
   and L745 (where L745 prints `(6 - sqrt 30)/60` instead of `(6 - sqrt 30)/12`).
3. General complex Hopf eigenvector normalization and refutation of the L434 divide-by-zero formula
   `p_hat = p / (p . q)` (proving `p . q = 0` identically for all `omega_0 != 0`), plus exact 2-neuron
   Hopf eigenvectors and the `W_2` Generalized-Hopf (Bautin) root of `eq:CTRNNGH2` with refutation of
   the negative `sigma_2'` printed at L826.
4. General 3-neuron CTRNN saddle-node determinant, 3x3 bialternate Hopf determinant, nullvectors,
   cusp quadratic coefficient, and `W_3` Bogdanov-Takens / Zero-Hopf curves, together with verbatim
   audits of published errata at L964 (`w_23` vs `w_32`), L1029 / L1056 (cusp sign errors), L1086 /
   L1125 (empty parameter intervals), and L1132 (missing parentheses in `beta`).
5. Universal 4-neuron quartic discriminant `Delta_4` (L239-L241), 4x4 bialternate Hopf identity, exact
   evaluation on `{+-i omega_1, alpha +- i omega_2}`, universal refutation of the L1186 Hopf-Hopf
   restriction `Delta_4 > 0, P > 0, D > 0` (proving `D = -16*(omega_1^2 - omega_2^2)^2 <= 0` at every
   Hopf-Hopf bifurcation), and the exact corrected algebraic characterization of Hopf-Hopf vs
   non-Hopf complex quartets.
-/

namespace BioProblems.CTRNNGlobalCodim2Bifurcations

/-! ### Section 1: Logistic sigmoid, inverse derivative, and 1-neuron CTRNN (L147-L172, L572-L589) -/

/-- Logistic sigmoid `sigma(x) = 1 / (1 + exp(-x))` (L49). -/
noncomputable def sigma (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- First derivative `sigma'(x) = sigma(x) * (1 - sigma(x))`. -/
noncomputable def sigmaDeriv1 (x : ℝ) : ℝ :=
  sigma x * (1 - sigma x)

/-- Second derivative `sigma''(x) = sigma'(x) * (1 - 2 * sigma(x))` (L167). -/
noncomputable def sigmaDeriv2 (x : ℝ) : ℝ :=
  sigmaDeriv1 x * (1 - 2 * sigma x)

/-- Third derivative `sigma'''(x) = sigma'(x) - 6 * (sigma'(x))^2` (L172). -/
noncomputable def sigmaDeriv3 (x : ℝ) : ℝ :=
  sigmaDeriv1 x - 6 * sigmaDeriv1 x ^ 2

/-- Two-valued inverse of `sigma'` parameterized by branch sign `eps in {-1, 1}` (`eq:DSigmaInverse`, L154). -/
noncomputable def sigmaDerivInv (eps s : ℝ) : ℝ :=
  Real.log ((1 + eps * Real.sqrt (1 - 4 * s) - 2 * s) / (2 * s))

/-- 1-neuron net-input map `Theta(sigma') = sigma'^{-1}(sigma') - w * sigma(sigma'^{-1}(sigma'))` (`eq:SigmaTheta`, L147). -/
noncomputable def theta1D (eps w s : ℝ) : ℝ :=
  sigmaDerivInv eps s - w * sigma (sigmaDerivInv eps s)

/-! ### Section 2: 2-neuron CTRNN Jacobian, nullvectors, cusp, and BT (L622-L746, L866-L873) -/

/-- 2-neuron CTRNN Jacobian `A = W * diag(s1, s2) - I_2` (L205). -/
def ctrnnJac2 (w11 w12 w21 w22 s1 s2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w11 * s1 - 1, w12 * s2; w21 * s1, w22 * s2 - 1]

/-- 2x2 weight matrix `W`. -/
def weightMat2 (w11 w12 w21 w22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w11, w12; w21, w22]

/-- Determinant `det(W)` of a 2x2 weight matrix. -/
def detW2 (w11 w12 w21 w22 : ℝ) : ℝ :=
  w11 * w22 - w12 * w21

/-- Right nullvector `q = (w22 * s2 - 1, -w21 * s1)` on `S_2` (L685). -/
def qVec2 (w21 w22 s1 s2 : ℝ) : Fin 2 → ℝ :=
  ![w22 * s2 - 1, -w21 * s1]

/-- Left nullvector `p = (w22 * s2 - 1, -w12 * s2)` on `S_2` (L685). -/
def pVec2 (w12 w22 s2 : ℝ) : Fin 2 → ℝ :=
  ![w22 * s2 - 1, -w12 * s2]

/-- Exact 2-neuron cusp quadratic coefficient `b = p . W (sigma'' * q^2)` (L691). -/
def cuspB2 (w11 w12 w21 w22 s1 s2 pp1 pp2 : ℝ) : ℝ :=
  (w22 * s2 - 1) ^ 2 * (detW2 w11 w12 w21 w22 * s2 - w11) * pp1 -
    w12 * w21 ^ 2 * s1 ^ 2 * pp2

/-- Verbatim printed `b^{++}` expression at L701 containing the typo `(w22 * s1 - 1)^2`. -/
noncomputable def cuspB2PPPrintedL701 (w11 w12 w21 w22 s1 s2 : ℝ) : ℝ :=
  (w22 * s1 - 1) ^ 2 * (detW2 w11 w12 w21 w22 * s2 - w11) * s1 * Real.sqrt (1 - 4 * s1) -
    w12 * w21 ^ 2 * s1 ^ 2 * s2 * Real.sqrt (1 - 4 * s2)

/-- Corrected `b^{++}` expression with `(w22 * s2 - 1)^2`. -/
noncomputable def cuspB2PPExact (w11 w12 w21 w22 s1 s2 : ℝ) : ℝ :=
  (w22 * s2 - 1) ^ 2 * (detW2 w11 w12 w21 w22 * s2 - w11) * s1 * Real.sqrt (1 - 4 * s1) -
    w12 * w21 ^ 2 * s1 ^ 2 * s2 * Real.sqrt (1 - 4 * s2)

/-- Verbatim printed `S_2` expression at L625 containing the typo `- w11 * s2`. -/
def printedS2L625 (w11 w12 w21 w22 s1 s2 : ℝ) : ℝ :=
  1 - w22 * s2 - w11 * s2 + s1 * s2 * detW2 w11 w12 w21 w22

/-- Verbatim printed `BT_2` inner-product condition at L727 (`w12^2 * s2^2 + (w22 * s2 - 1)^2`). -/
def printedBT2L727 (w12 w22 s2 : ℝ) : ℝ :=
  w12 ^ 2 * s2 ^ 2 + (w22 * s2 - 1) ^ 2

/-! ### Section 3: Complex Hopf normalization and 2-neuron Generalized-Hopf (L250, L434, L776-L826) -/

/-- Hermitian inner product `<u, v> = conj(u) . v` (L250). -/
def hermitianInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  (fun i => star (u i)) ⬝ᵥ v

/-- Exact `sigma_1'` coordinate of the `W_2` Generalized-Hopf point `GH_2^{+-}` (L826). -/
noncomputable def w2GHSigma1 : ℝ :=
  (Real.sqrt 85 - Real.sqrt (4 * Real.sqrt 85 - 31) + 14) / 120

/-- Corrected `sigma_2' = 1 - 5 * sigma_1'` coordinate of `GH_2^{+-}` for `W_2`. -/
noncomputable def w2GHSigma2Exact : ℝ :=
  (10 - Real.sqrt 85 + Real.sqrt (4 * Real.sqrt 85 - 31)) / 24

/-- Verbatim printed `sigma_2'` coordinate of `GH_2^{+-}` for `W_2` at L826 (negative). -/
noncomputable def w2GHSigma2PrintedL826 : ℝ :=
  (Real.sqrt (4 * Real.sqrt 85 - 31) - 10) / 24

/-- Reduced numerator factor of Beer's `eq:CTRNNGH2` (L791) for `W_2` on opposite branches (`s = -1`). -/
noncomputable def w2LyapunovOppFactor (s1 : ℝ) : ℝ :=
  80 * (400 * s1 ^ 2 - 60 * s1 - 3) +
    400 * (10 * s1 - 1) * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3))

/-! ### Section 4: 3-neuron CTRNN bifurcations and `W_3` examples (L922-L1142) -/

/-- 3-neuron CTRNN Jacobian `A = W * diag(s1, s2, s3) - I_3` (L205). -/
def ctrnnJac3 (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![W 0 0 * s1 - 1, W 0 1 * s2, W 0 2 * s3;
     W 1 0 * s1, W 1 1 * s2 - 1, W 1 2 * s3;
     W 2 0 * s1, W 2 1 * s2, W 2 2 * s3 - 1]

/-- Exact 2x2 minor `|M_{ij}|` obtained by deleting row `i` and column `j` (0-indexed). -/
def minor2 (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => M 1 1 * M 2 2 - M 1 2 * M 2 1
  | 0, 1 => M 1 0 * M 2 2 - M 1 2 * M 2 0
  | 0, 2 => M 1 0 * M 2 1 - M 1 1 * M 2 0
  | 1, 0 => M 0 1 * M 2 2 - M 0 2 * M 2 1
  | 1, 1 => M 0 0 * M 2 2 - M 0 2 * M 2 0
  | 1, 2 => M 0 0 * M 2 1 - M 0 1 * M 2 0
  | 2, 0 => M 0 1 * M 1 2 - M 0 2 * M 1 1
  | 2, 1 => M 0 0 * M 1 2 - M 0 2 * M 1 0
  | 2, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Sum of 2x2 principal minors `mu_2(A)` of a 3x3 matrix `A` (L247). -/
def mu2Mat3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  minor2 A 0 0 + minor2 A 1 1 + minor2 A 2 2

/-- Explicit 3x3 bialternate matrix `2 A \odot I_3` in basis `(2,1), (3,1), (3,2)` (L301-L310). -/
def bialt2AI3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0 + A 1 1, A 1 2, -A 0 2;
     A 2 1, A 0 0 + A 2 2, A 0 1;
     -A 2 0, A 1 0, A 1 1 + A 2 2]

/-- Verbatim printed 3-neuron pseudo-Hopf polynomial at L964 (with `w13 * w23` typo). -/
def printedH3L964 (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 : ℝ) : ℝ :=
  -W 1 0 * s1 * s2 * (W 0 1 * (W 0 0 * s1 + W 1 1 * s2 - 2) + W 0 2 * W 1 2 * s3) -
    W 2 0 * s1 * s3 * (W 0 2 * (W 0 0 * s1 + W 2 2 * s3 - 2) + W 0 1 * W 1 2 * s2) +
    (W 1 1 * s2 + W 2 2 * s3 - 2) *
      (-W 1 2 * W 2 1 * s2 * s3 +
        (W 0 0 * s1 + W 1 1 * s2 - 2) * (W 0 0 * s1 + W 2 2 * s3 - 2))

/-- 3-neuron right nullvector `q_3` (`eq:qp3`, L1021). -/
def qVec3 (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 : ℝ) : Fin 3 → ℝ :=
  ![-minor2 W 0 0 * s2 * s3 + W 1 1 * s2 + W 2 2 * s3 - 1,
    minor2 W 0 1 * s1 * s3 - W 1 0 * s1,
    -minor2 W 0 2 * s1 * s2 - W 2 0 * s1]

/-- 3-neuron left nullvector `p_3` (`eq:qp3`, L1021). -/
def pVec3 (W : Matrix (Fin 3) (Fin 3) ℝ) (s2 s3 : ℝ) : Fin 3 → ℝ :=
  ![-minor2 W 0 0 * s2 * s3 + W 1 1 * s2 + W 2 2 * s3 - 1,
    minor2 W 1 0 * s2 * s3 - W 0 1 * s2,
    -minor2 W 2 0 * s2 * s3 - W 0 2 * s3]

/-- Exact corrected 3-neuron cusp quadratic coefficient `b_3 = p_3 . W (sigma'' * q_3^2)`. -/
def cuspB3Exact (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 pp1 pp2 pp3 : ℝ) : ℝ :=
  -(1 - W 2 2 * s3 - s2 * (W 1 1 - minor2 W 0 0 * s3)) ^ 2 *
      (W 0 0 - minor2 W 1 1 * s3 - s2 * (minor2 W 2 2 - W.det * s3)) * pp1 -
    s1 ^ 2 * (W 1 0 - minor2 W 0 1 * s3) ^ 2 * (W 0 1 - minor2 W 1 0 * s3) * pp2 -
    s1 ^ 2 * (W 2 0 + minor2 W 0 2 * s2) ^ 2 * (W 0 2 + minor2 W 2 0 * s2) * pp3

/-- Verbatim printed 3-neuron cusp quadratic coefficient at L1029 (sign errors in terms 1 and 3). -/
def cuspB3PrintedL1029 (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 pp1 pp2 pp3 : ℝ) : ℝ :=
  (1 - W 2 2 * s3 - s2 * (W 1 1 - minor2 W 0 0 * s3)) ^ 2 *
      (W 0 0 - minor2 W 1 1 * s3 - s2 * (minor2 W 2 2 - W.det * s3)) * pp1 -
    s1 ^ 2 * (W 1 0 - minor2 W 0 1 * s3) ^ 2 * (W 0 1 - minor2 W 1 0 * s3) * pp2 -
    s1 ^ 2 * (W 2 0 - minor2 W 0 2 * s2) ^ 2 * (W 0 2 - minor2 W 2 0 * s2) * pp3

/-- Example 3-neuron weight matrix `W_3` (L922). -/
def matW3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![6, -1, 1; 1, 6, -1; -1, 1, 6]

/-- Verbatim printed `W_3` cusp quadratic coefficient at L1056. -/
def cuspB3W3PrintedL1056 (s1 s2 s3 pp1 pp2 pp3 : ℝ) : ℝ :=
  (1 - 6 * s3 - s2 * (6 - 37 * s3)) ^ 2 * (6 - 37 * s3 - s2 * (37 - 234 * s3)) * pp1 -
    s1 ^ 2 * (1 - 5 * s3) ^ 2 * (-1 + 7 * s3) * pp2 -
    s1 ^ 2 * (-1 - 7 * s2) ^ 2 * (1 + 5 * s2) * pp3

/-- `W_3` Bogdanov-Takens abbreviations `alpha, beta, gamma` (L1094-L1096). -/
def w3BTAlpha (s1 : ℝ) : ℝ := 37 + 6 * s1 * (234 * s1 - 77)
def w3BTBeta (s1 : ℝ) : ℝ := 37 + 12 * s1 * (-76 + 3 * s1 * (231 + 13 * s1 * (105 * s1 - 71)))
def w3BTGamma (s1 : ℝ) : ℝ := 6 * (37 + 39 * s1 * (37 * s1 - 12))

/-- `W_3` Zero-Hopf abbreviations `alpha, gamma`, corrected `beta`, and printed `beta` (L1131-L1133). -/
def w3ZHAlpha (s1 : ℝ) : ℝ := 2 + s1 * (74 * s1 - 25)
def w3ZHBetaCorr (s1 av : ℝ) : ℝ := (6 - 37 * s1) * av
def w3ZHBetaPrintedL1132 (s1 av : ℝ) : ℝ := 6 - 37 * s1 * av
def w3ZHGamma (s1 : ℝ) : ℝ := 13 + 4 * s1 * (117 * s1 - 40)

/-! ### Section 5: 4-neuron quartic discriminants, bialternate Hopf, and `L1186` Hopf-Hopf audit -/

/-- Characteristic-polynomial discriminant `Delta_2` (L237). -/
def disc2 {R : Type*} [CommRing R] (τ d : R) : R :=
  τ ^ 2 - 4 * d

/-- Characteristic-polynomial discriminant `Delta_3` (L238). -/
def disc3 {R : Type*} [CommRing R] (τ μ₂ d : R) : R :=
  -27 * d ^ 2 + μ₂ ^ 2 * (τ ^ 2 - 4 * μ₂) + 2 * d * τ * (9 * μ₂ - 2 * τ ^ 2)

/-- Characteristic-polynomial discriminant `Delta_4` (L239-L241). -/
def disc4 {R : Type*} [CommRing R] (τ μ₂ μ₃ d : R) : R :=
  256 * d ^ 3 - d ^ 2 * (128 * μ₂ ^ 2 + 192 * μ₃ * τ - 144 * μ₂ * τ ^ 2 + 27 * τ ^ 4) +
    2 * d * (8 * μ₂ ^ 4 - 40 * μ₂ ^ 2 * μ₃ * τ - 2 * μ₂ ^ 3 * τ ^ 2 - 3 * μ₃ ^ 2 * τ ^ 2 +
      9 * μ₂ * μ₃ * (8 * μ₃ + τ ^ 3)) +
    μ₃ ^ 2 * (-4 * μ₂ ^ 3 + 18 * μ₂ * μ₃ * τ + μ₂ ^ 2 * τ ^ 2 - μ₃ * (27 * μ₃ + 4 * τ ^ 3))

/-- 4x4 bialternate Hopf determinant `|2 A \odot I_4| = tau * mu_2 * mu_3 - mu_3^2 - tau^2 * d`. -/
def bialtDet4 {R : Type*} [CommRing R] (τ μ₂ μ₃ d : R) : R :=
  τ * μ₂ * μ₃ - μ₃ ^ 2 - τ ^ 2 * d

/-- Rees quartic polynomial `P = 8 * mu_2 - 3 * tau^2` (L1189). -/
def quarticP {R : Type*} [CommRing R] (τ μ₂ : R) : R :=
  8 * μ₂ - 3 * τ ^ 2

/-- Rees quartic polynomial `D = 64 * d - 16 * mu_2^2 + 16 * tau^2 * mu_2 - 16 * tau * mu_3 - 3 * tau^4` (L1190). -/
def quarticD {R : Type*} [CommRing R] (τ μ₂ μ₃ d : R) : R :=
  64 * d - 16 * μ₂ ^ 2 + 16 * τ ^ 2 * μ₂ - 16 * τ * μ₃ - 3 * τ ^ 4

/-! ### The 5 Formal Problem Statements -/

/-- Statement 1: Logistic sigmoid derivatives (`HasDerivAt`, `L167`, `L172`), exact inverse-derivative
    branches (`eq:DSigmaInverse`, `L154`), and the complete 1-neuron saddle-node and cusp chart
    (`L572-L589`). -/
def StatementSigmoidInverseAnd1NeuronBifurcation : Prop :=
  (∀ x : ℝ,
    HasDerivAt sigma (sigmaDeriv1 x) x ∧
    HasDerivAt sigmaDeriv1 (sigmaDeriv2 x) x ∧
    HasDerivAt sigmaDeriv2 (sigmaDeriv3 x) x ∧
    sigmaDeriv2 x ^ 2 = sigmaDeriv1 x ^ 2 * (1 - 4 * sigmaDeriv1 x) ∧
    0 < sigmaDeriv1 x ∧ sigmaDeriv1 x ≤ 1 / 4) ∧
  (∀ s eps : ℝ, 0 < s → s ≤ 1 / 4 → (eps = 1 ∨ eps = -1) →
    0 < (1 + eps * Real.sqrt (1 - 4 * s) - 2 * s) / (2 * s) ∧
    sigma (sigmaDerivInv eps s) = (1 + eps * Real.sqrt (1 - 4 * s)) / 2 ∧
    sigmaDeriv1 (sigmaDerivInv eps s) = s) ∧
  (∀ w eps : ℝ, 4 ≤ w → (eps = 1 ∨ eps = -1) →
    theta1D eps w (1 / w) =
      Real.log ((w - 2 + eps * Real.sqrt (w * (w - 4))) / 2) -
        (w + eps * Real.sqrt (w * (w - 4))) / 2) ∧
  (theta1D 1 4 (1 / 4) = -2 ∧ theta1D (-1) 4 (1 / 4) = -2 ∧
    4 * sigmaDeriv1 0 - 1 = 0 ∧ 4 * sigmaDeriv2 0 = 0)

/-- Statement 2: General 2-neuron CTRNN determinant/trace, nullvectors, cusp coefficient, Bogdanov-Takens
    closed form (`eq:BT2`, L735), and verbatim refutation of four 2-neuron published errata
    (L625 `S_2`, L701 `b^{++}`, L727 empty `BT_2`, and L745 `W_2` BT denominator-60 typo). -/
def Statement2NeuronBifurcationsAndBTErrata : Prop :=
  (∀ w11 w12 w21 w22 s1 s2 : ℝ,
    let A := ctrnnJac2 w11 w12 w21 w22 s1 s2
    A.trace = w11 * s1 + w22 * s2 - 2 ∧
    A.det = 1 - w11 * s1 - w22 * s2 + detW2 w11 w12 w21 w22 * s1 * s2 ∧
    A.det - printedS2L625 w11 w12 w21 w22 s1 s2 = -w11 * (s1 - s2)) ∧
  (∀ w11 w12 w21 w22 s1 s2 pp1 pp2 : ℝ,
    let A := ctrnnJac2 w11 w12 w21 w22 s1 s2
    let W := weightMat2 w11 w12 w21 w22
    let q := qVec2 w21 w22 s1 s2
    let p := pVec2 w12 w22 s2
    A.mulVec q = ![A.det, 0] ∧
    A.transpose.mulVec p = ![A.det, 0] ∧
    p ⬝ᵥ (W.mulVec ![pp1 * q 0 ^ 2, pp2 * q 1 ^ 2]) = cuspB2 w11 w12 w21 w22 s1 s2 pp1 pp2 ∧
    p ⬝ᵥ q = (w22 * s2 - 1) ^ 2 + w12 * w21 * s1 * s2 ∧
    p ⬝ᵥ q = (w22 * s2 - 1) * A.trace - A.det) ∧
  (∀ w12 w22 s2 : ℝ, w12 ≠ 0 → s2 ≠ 0 → 0 < printedBT2L727 w12 w22 s2) ∧
  (cuspB2PPPrintedL701 10 (-10) 10 2 (3 / 20) (1 / 20) ≠
    cuspB2PPExact 10 (-10) 10 2 (3 / 20) (1 / 20)) ∧
  (∀ w11 w12 w21 w22 a : ℝ,
    let dW := detW2 w11 w12 w21 w22
    a ^ 2 = -w12 * w21 * dW → a ≠ 0 → w11 ≠ 0 → w22 ≠ 0 → dW - a ≠ 0 →
    (ctrnnJac2 w11 w12 w21 w22 ((w12 * w21 + a) / (a * w11)) (w11 / (dW - a))).trace = 0 ∧
    (ctrnnJac2 w11 w12 w21 w22 ((w12 * w21 + a) / (a * w11)) (w11 / (dW - a))).det = 0 ∧
    (ctrnnJac2 w11 w12 w21 w22 (w22 / (dW - a)) ((w12 * w21 + a) / (a * w22))).trace = 0 ∧
    (ctrnnJac2 w11 w12 w21 w22 (w22 / (dW - a)) ((w12 * w21 + a) / (a * w22))).det = 0) ∧
  (let s1 := (6 + Real.sqrt 30) / 60
   let s2Exact := (6 - Real.sqrt 30) / 12
   let s2L745 := (6 - Real.sqrt 30) / 60
   0 < s1 ∧ s1 < 1 / 4 ∧ 0 < s2Exact ∧ s2Exact < 1 / 4 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2Exact).trace = 0 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2Exact).det = 0 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2L745).trace = (2 * Real.sqrt 30 - 12) / 15 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2L745).trace ≠ 0 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2L745).det = -(2 * Real.sqrt 30) / 15 ∧
   (ctrnnJac2 10 (-10) 10 2 s1 s2L745).det ≠ 0)

/-- Statement 3: Universal refutation of the L434 Hopf eigenvector normalization `p / (p . q)` (proving
    `p . q = 0` identically for every real Jacobian and `omega_0 != 0`), corrected Hermitian normalization,
    exact 2-neuron Hopf eigenvectors (L776-L779), and exact verification of the `W_2` Bautin point
    solving `eq:CTRNNGH2` (L791) together with refutation of the negative printed `sigma_2'` at L826. -/
def StatementComplexHopfNormAnd2NeuronBautin : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ω₀ : ℝ) (q p : Fin n → ℂ),
    let AC := A.map Complex.ofReal
    ω₀ ≠ 0 →
    AC.mulVec q = (Complex.I * (ω₀ : ℂ)) • q →
    AC.transpose.mulVec p = (-(Complex.I * (ω₀ : ℂ))) • p →
    p ⬝ᵥ q = 0 ∧
    (∀ c : ℂ, c = p ⬝ᵥ (fun i => star (q i)) → c ≠ 0 →
      hermitianInner (c⁻¹ • p) q = 1)) ∧
  (∀ w11 w12 w21 w22 s1 s2 ω₀ : ℝ,
    let A := ctrnnJac2 w11 w12 w21 w22 s1 s2
    let AC := A.map Complex.ofReal
    let q : Fin 2 → ℂ := ![((1 - w22 * s2 : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ), ((w21 * s1 : ℝ) : ℂ)]
    let p : Fin 2 → ℂ := ![((1 - w22 * s2 : ℝ) : ℂ) - Complex.I * (ω₀ : ℂ), ((w12 * s2 : ℝ) : ℂ)]
    ω₀ ≠ 0 → A.trace = 0 → A.det = ω₀ ^ 2 →
    AC.mulVec q = (Complex.I * (ω₀ : ℂ)) • q ∧
    AC.transpose.mulVec p = (-(Complex.I * (ω₀ : ℂ))) • p ∧
    p ⬝ᵥ q = 0 ∧
    p ⬝ᵥ (fun i => star (q i)) =
      -((2 * ω₀ ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * ω₀ * (1 - w22 * s2) : ℝ) : ℂ) ∧
    p ⬝ᵥ (fun i => star (q i)) ≠ 0) ∧
  (3 / 20 < w2GHSigma1 ∧ w2GHSigma1 < 1 / 4 ∧
    0 < w2GHSigma2Exact ∧ w2GHSigma2Exact < 1 / 4 ∧
    w2GHSigma2Exact = 1 - 5 * w2GHSigma1 ∧
    (ctrnnJac2 10 (-10) 10 2 w2GHSigma1 w2GHSigma2Exact).trace = 0 ∧
    0 < (ctrnnJac2 10 (-10) 10 2 w2GHSigma1 w2GHSigma2Exact).det ∧
    w2LyapunovOppFactor w2GHSigma1 = 0 ∧
    90000 * w2GHSigma1 ^ 4 - 42000 * w2GHSigma1 ^ 3 +
      6675 * w2GHSigma1 ^ 2 - 485 * w2GHSigma1 + 21 = 0 ∧
    w2GHSigma2PrintedL826 < 0 ∧
    w2GHSigma2PrintedL826 - w2GHSigma2Exact = (Real.sqrt 85 - 20) / 24 ∧
    w2GHSigma2PrintedL826 ≠ w2GHSigma2Exact)

/-- Statement 4: General 3-neuron CTRNN saddle-node determinant (L932), 3x3 bialternate Hopf identity,
    nullvectors (`eq:qp3`, L1021), cusp coefficient, `W_3` BT and ZH curves, and verbatim audits of
    five 3-neuron published errata (L964 `w23` vs `w32`, L1029/L1056 cusp signs, L1086/L1125 empty
    intervals, and L1132 missing parentheses). -/
def Statement3NeuronBifurcationsAndErrata : Prop :=
  (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (bialt2AI3 A).det = A.trace * mu2Mat3 A - A.det) ∧
  (∀ (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 : ℝ),
    let A := ctrnnJac3 W s1 s2 s3
    A.det = -1 + W 0 0 * s1 + W 1 1 * s2 + W 2 2 * s3 -
      minor2 W 2 2 * s1 * s2 - minor2 W 1 1 * s1 * s3 - minor2 W 0 0 * s2 * s3 +
      W.det * s1 * s2 * s3 ∧
    printedH3L964 W s1 s2 s3 - (bialt2AI3 A).det =
      -s1 * s2 * s3 * W 0 2 * W 1 0 * (W 1 2 - W 2 1)) ∧
  (∀ (W : Matrix (Fin 3) (Fin 3) ℝ) (s1 s2 s3 pp1 pp2 pp3 : ℝ),
    let A := ctrnnJac3 W s1 s2 s3
    let q := qVec3 W s1 s2 s3
    let p := pVec3 W s2 s3
    A.mulVec q = ![-A.det, 0, 0] ∧
    A.transpose.mulVec p = ![-A.det, 0, 0] ∧
    p ⬝ᵥ q = s1 * s3 * (W 0 2 + minor2 W 2 0 * s2) * (W 2 0 + minor2 W 0 2 * s2) +
      s1 * s2 * (W 0 1 - minor2 W 1 0 * s3) * (W 1 0 - minor2 W 0 1 * s3) +
      (1 - W 2 2 * s3 + s2 * (-W 1 1 + minor2 W 0 0 * s3)) ^ 2 ∧
    p ⬝ᵥ (W.mulVec ![pp1 * q 0 ^ 2, pp2 * q 1 ^ 2, pp3 * q 2 ^ 2]) =
      cuspB3Exact W s1 s2 s3 pp1 pp2 pp3) ∧
  (cuspB3Exact matW3 (1 / 10) (1 / 10) (1 / 10) 0 0 1 = -(9 / 20000 : ℝ) ∧
    cuspB3W3PrintedL1056 (1 / 10) (1 / 10) (1 / 10) 0 0 1 = -(867 / 20000 : ℝ) ∧
    cuspB3PrintedL1029 matW3 (1 / 10) (1 / 10) (1 / 10) 0 0 1 = -(867 / 20000 : ℝ) ∧
    cuspB3Exact matW3 (1 / 10) (1 / 10) (1 / 10) 0 0 1 ≠
      cuspB3W3PrintedL1056 (1 / 10) (1 / 10) (1 / 10) 0 0 1) ∧
  (∀ s1 r : ℝ, r ^ 2 = w3BTBeta s1 → w3BTGamma s1 ≠ 0 →
    let s2 := (w3BTAlpha s1 + r) / w3BTGamma s1
    let s3 := (w3BTAlpha s1 - r) / w3BTGamma s1
    (ctrnnJac3 matW3 s1 s2 s3).det = 0 ∧
    mu2Mat3 (ctrnnJac3 matW3 s1 s2 s3) = 0) ∧
  ((74 + Real.sqrt 97) / 489 < (37 - Real.sqrt 37) / 122 ∧
    (37 - Real.sqrt 37) / 222 < (74 + Real.sqrt 97) / 489 ∧
    w3BTAlpha ((37 - Real.sqrt 37) / 222) ^ 2 - w3BTBeta ((37 - Real.sqrt 37) / 222) = 0) ∧
  (∀ s1 eps av : ℝ,
    (37 - 234 * s1) * eps ^ 2 = 5 - 26 * s1 →
    av ^ 2 = (1 - 6 * s1) ^ 2 →
    w3ZHGamma s1 + (37 - 234 * s1) * eps * av ≠ 0 →
    let s2 := (w3ZHAlpha s1 + w3ZHBetaCorr s1 av * eps) /
      (w3ZHGamma s1 + (37 - 234 * s1) * eps * av)
    let s3 := (1 - 2 * s1 + av * eps) / 4
    (ctrnnJac3 matW3 s1 s2 s3).trace = 0 ∧
    (ctrnnJac3 matW3 s1 s2 s3).det = 0) ∧
  (w3ZHBetaPrintedL1132 (1 / 10) (2 / 5) ≠ w3ZHBetaCorr (1 / 10) (2 / 5) ∧
    Real.cos ((1 / 3 : ℝ) * Real.arctan (2 * Real.sqrt (33 / 37))) / (3 * Real.sqrt 37) < 5 / 26)

/-- Statement 5: Universal polynomial identities for `Delta_2`, `Delta_3`, `Delta_4` (L237-L241) and
    the 4x4 bialternate Hopf determinant, exact evaluation on `{+-i omega_1, alpha +- i omega_2}`,
    universal refutation of the L1186 Hopf-Hopf restriction `Delta_4 > 0, P > 0, D > 0` (proving
    `D <= 0` at every Hopf-Hopf point), and exact corrected characterization of Hopf-Hopf vs
    non-Hopf complex quartets. -/
def Statement4NeuronQuarticAndHopfHopfErratum : Prop :=
  (∀ z1 z2 : ℂ, disc2 (z1 + z2) (z1 * z2) = (z1 - z2) ^ 2) ∧
  (∀ z1 z2 z3 : ℂ,
    disc3 (z1 + z2 + z3) (z1 * z2 + z1 * z3 + z2 * z3) (z1 * z2 * z3) =
      ((z1 - z2) * (z1 - z3) * (z2 - z3)) ^ 2) ∧
  (∀ z1 z2 z3 z4 : ℂ,
    let τ := z1 + z2 + z3 + z4
    let μ₂ := z1 * z2 + z1 * z3 + z1 * z4 + z2 * z3 + z2 * z4 + z3 * z4
    let μ₃ := z1 * z2 * z3 + z1 * z2 * z4 + z1 * z3 * z4 + z2 * z3 * z4
    let d := z1 * z2 * z3 * z4
    disc4 τ μ₂ μ₃ d =
      ((z1 - z2) * (z1 - z3) * (z1 - z4) * (z2 - z3) * (z2 - z4) * (z3 - z4)) ^ 2 ∧
    bialtDet4 τ μ₂ μ₃ d =
      (z1 + z2) * (z1 + z3) * (z1 + z4) * (z2 + z3) * (z2 + z4) * (z3 + z4)) ∧
  (∀ ω₁ ω₂ α : ℝ,
    let τ := 2 * α
    let μ₂ := α ^ 2 + ω₁ ^ 2 + ω₂ ^ 2
    let μ₃ := 2 * α * ω₁ ^ 2
    let d := ω₁ ^ 2 * (α ^ 2 + ω₂ ^ 2)
    bialtDet4 τ μ₂ μ₃ d = 0 ∧
    disc4 τ μ₂ μ₃ d =
      16 * ω₁ ^ 2 * ω₂ ^ 2 * (α ^ 2 + (ω₁ - ω₂) ^ 2) ^ 2 * (α ^ 2 + (ω₁ + ω₂) ^ 2) ^ 2 ∧
    quarticP τ μ₂ = 4 * (2 * ω₁ ^ 2 + 2 * ω₂ ^ 2 - α ^ 2) ∧
    quarticD τ μ₂ μ₃ d = 16 * (2 * α ^ 2 * (ω₁ ^ 2 + ω₂ ^ 2) - (ω₁ ^ 2 - ω₂ ^ 2) ^ 2)) ∧
  (∀ ω₁ ω₂ : ℝ,
    quarticD 0 (ω₁ ^ 2 + ω₂ ^ 2) 0 (ω₁ ^ 2 * ω₂ ^ 2) = -16 * (ω₁ ^ 2 - ω₂ ^ 2) ^ 2 ∧
    ¬ (0 < quarticD 0 (ω₁ ^ 2 + ω₂ ^ 2) 0 (ω₁ ^ 2 * ω₂ ^ 2))) ∧
  (∀ τ μ₂ μ₃ d : ℝ,
    (∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ 0 < ω₂ ∧ ω₁ ≠ ω₂ ∧
      τ = 0 ∧ μ₂ = ω₁ ^ 2 + ω₂ ^ 2 ∧ μ₃ = 0 ∧ d = ω₁ ^ 2 * ω₂ ^ 2) ↔
    (τ = 0 ∧ μ₃ = 0 ∧ 0 < quarticP τ μ₂ ∧ 0 < d ∧ quarticD τ μ₂ μ₃ d < 0)) ∧
  (∀ a b : ℝ, 0 < a → 0 < b →
    let μ₂ := 2 * (b ^ 2 - a ^ 2)
    let d := (a ^ 2 + b ^ 2) ^ 2
    bialtDet4 0 μ₂ 0 d = 0 ∧
    quarticD 0 μ₂ 0 d = 256 * a ^ 2 * b ^ 2 ∧
    0 < quarticD 0 μ₂ 0 d)

theorem nonvacuous :
    ∃ (ω₁ ω₂ : ℝ), 0 < ω₁ ∧ 0 < ω₂ ∧ ω₁ ≠ ω₂ ∧
      0 < quarticP 0 (ω₁ ^ 2 + ω₂ ^ 2) ∧
      quarticD 0 (ω₁ ^ 2 + ω₂ ^ 2) 0 (ω₁ ^ 2 * ω₂ ^ 2) < 0 := by
  refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold quarticP; norm_num
  · unfold quarticD; norm_num

end BioProblems.CTRNNGlobalCodim2Bifurcations
