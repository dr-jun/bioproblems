import Mathlib

/-!
# A Proof of Unlimited Multistability for Phosphorylation Cycles

Formal specification for Elisenda Feliu, Alan D. Rendall, and Carsten Wiuf (2020),
Nonlinearity 33(11):5629-5658 (DOI:10.1088/1361-6544/ab9a1e), arXiv:1904.02983.

Encodes:
1. Full 3n+3 mass-action ODE conservation laws (L128-L141), QSSA slow manifold and
   Michaelis-Menten reduction (L208-L219, L281-L289), strengthened Lemma 2.1
   showing every complex eigenvalue of the transverse matrix M_ij = a_i delta_ij + b_i
   is strictly real and positive via diagonal SPD similarity (L240-L244), plus audit
   of the L1115 B_r determinant factor omission.
2. Univariate steady-state polynomial equivalence (L333-L360), Proposition 3.1 exact
   multiplicity-M parameter construction and factorization (L369-L445), plus audit of
   the L438-L442 spurious (n+1) factor erratum.
3. Exact symmetric scaled Jacobian J_tilde (L480-L486), strengthened Proposition 3.2
   for arbitrary n >= 2 via an exact Cauchy-Schwarz variance quadratic form (L489-L604),
   and substantive audit of the broken L564-L565 z_1=1, z_2=0 minor-expansion erratum
   with corrected determinant identity and counterexamples.
4. Centre-manifold algebra engine for arbitrary n >= 2: Lemma 3.7 descending-factorial
   orthogonality (L818-L823, L1181-L1207), Lemma 3.4 denominator identities (L664-L671,
   L1123-L1154), exact weighted-sum identity chi_n(s) = (h_n - 2 n s) Gamma_n(s)
   (L693-L700, L1159-L1175), Lemma 3.5 (L704-L725), and Lemma 3.6 left-inverse matrix
   identity B * A (L748-L805).
5. Theorem 3.3 exact leading centre-manifold Taylor coefficient w_0^(M) = -3*2^(n+2)*n /
   ((n+1)^2*(n+2)) < 0 for arbitrary n >= 2 (L653-L657, L830-L956) together with direct
   verification on the n=2 MM centre manifold, unfolding polynomial family Q_{k,mu} with
   2k+1 distinct positive roots (L970), and audit of the L993 erratum showing r(0) =
   (alpha_1 * n)^2 > 9/4 > 1 (never 1) for every n >= 2 and positive parameter choice.
-/

namespace BioProblems.UnlimitedMultistabilityPhosphorylation

/-! ### Section 2: Full 3n+3 Mass-Action ODEs, QSSA Slow Manifold, and Lemma 2.1 -/

/-- Rate constants for the n-site distributive sequential phosphorylation cycle (L123-L133). -/
structure CycleRates (n : ℕ) where
  a1 : Fin n → ℝ
  d1 : Fin n → ℝ
  k1 : Fin n → ℝ
  a2 : Fin n → ℝ
  d2 : Fin n → ℝ
  k2 : Fin n → ℝ

/-- Right-hand side of dx_i/dt for phosphoform X_i, i = 0, ..., n (eq. ev1, L128). -/
def fullDx {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y1 y2 : Fin n → ℝ)
    (xE xF : ℝ) (i : Fin (n + 1)) : ℝ :=
  (if h1 : i.val < n then
      -r.a1 ⟨i.val, h1⟩ * x i * xE + r.d1 ⟨i.val, h1⟩ * y1 ⟨i.val, h1⟩ +
        r.k2 ⟨i.val, h1⟩ * y2 ⟨i.val, h1⟩
    else 0) +
  (if h2 : 0 < i.val then
      -r.a2 ⟨i.val - 1, by omega⟩ * x i * xF + r.d2 ⟨i.val - 1, by omega⟩ * y2 ⟨i.val - 1, by omega⟩ +
        r.k1 ⟨i.val - 1, by omega⟩ * y1 ⟨i.val - 1, by omega⟩
    else 0)

/-- Right-hand side of dy_{1,i}/dt for kinase-substrate complex Y_{1,i} (eq. ev2, L129). -/
def fullDy1 {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y1 : Fin n → ℝ)
    (xE : ℝ) (j : Fin n) : ℝ :=
  r.a1 j * x j.castSucc * xE - (r.d1 j + r.k1 j) * y1 j

/-- Right-hand side of dy_{2,i}/dt for phosphatase-substrate complex Y_{2,i} (eq. ev3, L130). -/
def fullDy2 {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y2 : Fin n → ℝ)
    (xF : ℝ) (j : Fin n) : ℝ :=
  r.a2 j * x j.succ * xF - (r.d2 j + r.k2 j) * y2 j

/-- Right-hand side of dx_E/dt for free kinase E (eq. ev4, L131). -/
def fullDxE {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y1 : Fin n → ℝ) (xE : ℝ) : ℝ :=
  ∑ j : Fin n, (-r.a1 j * x j.castSucc * xE + (r.d1 j + r.k1 j) * y1 j)

/-- Right-hand side of dx_F/dt for free phosphatase F (eq. ev5, L132). -/
def fullDxF {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y2 : Fin n → ℝ) (xF : ℝ) : ℝ :=
  ∑ j : Fin n, (-r.a2 j * x j.succ * xF + (r.d2 j + r.k2 j) * y2 j)

/-- Michaelis constants K_{1,i} and K_{2,i} (eq:KJI, L213). -/
noncomputable def K1 {n : ℕ} (r : CycleRates n) (j : Fin n) : ℝ :=
  (r.d1 j + r.k1 j) / r.a1 j

noncomputable def K2 {n : ℕ} (r : CycleRates n) (j : Fin n) : ℝ :=
  (r.d2 j + r.k2 j) / r.a2 j

/-- QSSA slow-manifold denominators 1 + sum K_{1,l}^{-1} x_{l-1} and 1 + sum K_{2,l}^{-1} x_l (L216). -/
noncomputable def qssaDenE {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) : ℝ :=
  1 + ∑ l : Fin n, (K1 r l)⁻¹ * x l.castSucc

noncomputable def qssaDenF {n : ℕ} (r : CycleRates n) (x : Fin (n + 1) → ℝ) : ℝ :=
  1 + ∑ l : Fin n, (K2 r l)⁻¹ * x l.succ

/-- QSSA free-enzyme and complex concentrations h_0(x) on the slow manifold (eq:y2, L216-L219). -/
noncomputable def qssaXE {n : ℕ} (r : CycleRates n) (Etot : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Etot / qssaDenE r x

noncomputable def qssaXF {n : ℕ} (r : CycleRates n) (Ftot : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Ftot / qssaDenF r x

noncomputable def qssaY1 {n : ℕ} (r : CycleRates n) (Etot : ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  (K1 r j)⁻¹ * Etot * x j.castSucc / qssaDenE r x

noncomputable def qssaY2 {n : ℕ} (r : CycleRates n) (Ftot : ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  (K2 r j)⁻¹ * Ftot * x j.succ / qssaDenF r x

/-- General Michaelis-Menten limiting ODE right-hand side dx_i/dtau (L281-L289). -/
noncomputable def mmGeneralRhs {n : ℕ} (r : CycleRates n) (Etot Ftot : ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if h1 : i.val < n then
      -(r.k1 ⟨i.val, h1⟩ * (K1 r ⟨i.val, h1⟩)⁻¹ * Etot * x i) / qssaDenE r x +
        (r.k2 ⟨i.val, h1⟩ * (K2 r ⟨i.val, h1⟩)⁻¹ * Ftot * x (⟨i.val, h1⟩ : Fin n).succ) /
          qssaDenF r x
    else 0) +
  (if h2 : 0 < i.val then
      (r.k1 ⟨i.val - 1, by omega⟩ * (K1 r ⟨i.val - 1, by omega⟩)⁻¹ * Etot *
          x (⟨i.val - 1, by omega⟩ : Fin n).castSucc) / qssaDenE r x -
        (r.k2 ⟨i.val - 1, by omega⟩ * (K2 r ⟨i.val - 1, by omega⟩)⁻¹ * Ftot * x i) /
          qssaDenF r x
    else 0)

/-- Transverse Jacobian block matrix M_{ij} = a_i delta_{ij} + b_i (Lemma 2.1, L240-L244, L1034). -/
def transverseMatrix {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then a i else 0) + b i

/-- Auxiliary matrix B_3 in the sign-symmetry proof of Lemma 2.1 (L1093-L1115). -/
def auxMatB3 (b1 b2 b3 a2 a3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![b1, b1, b1; b2, a2 + b2, b2; b3, b3, a3 + b3]

/-! ### Section 3.1: Normalised MM System, Univariate Reduction, and Proposition 3.1 -/

/-- Normalised MM denominators 1 + sum alpha_l x_{l-1} and 1 + sum beta_l x_l (eq:MMgood, L333-L338). -/
def denomAlpha {n : ℕ} (alpha : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  1 + ∑ l : Fin n, alpha l * x l.castSucc

def denomBeta {n : ℕ} (beta : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  1 + ∑ l : Fin n, beta l * x l.succ

/-- Normalised Michaelis-Menten ODE right-hand side f_i(x) (eq:MMgood, L333-L338). -/
noncomputable def mmRhs {n : ℕ} (alpha beta : Fin n → ℝ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  (if h1 : i.val < n then
      -x i / denomAlpha alpha x + x (⟨i.val, h1⟩ : Fin n).succ / denomBeta beta x
    else 0) +
  (if h2 : 0 < i.val then
      x (⟨i.val - 1, by omega⟩ : Fin n).castSucc / denomAlpha alpha x - x i / denomBeta beta x
    else 0)

/-- Denominator-cleared vector field w_i = D_alpha * D_beta * f_i (L636-L641). -/
def wVec {n : ℕ} (alpha beta : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if h1 : i.val < n then
      -x i * denomBeta beta x + x (⟨i.val, h1⟩ : Fin n).succ * denomAlpha alpha x
    else 0) +
  (if h2 : 0 < i.val then
      x (⟨i.val - 1, by omega⟩ : Fin n).castSucc * denomBeta beta x - x i * denomAlpha alpha x
    else 0)

/-- Univariate steady-state polynomial P_{alpha,beta}(u) (eq:thepoly, L360). -/
def steadyStatePoly {n : ℕ} (alpha beta : Fin n → ℝ) (u : ℝ) : ℝ :=
  u ^ (n + 1) + (∑ i : Fin n, ((n : ℝ) + 1) * (alpha i - beta i) * u ^ (i.val + 1)) - 1

/-- Geometric steady-state profile x_i(u) = (n+1) u^i / (sum_{j=0}^n u^j) (eq:xiu, eq:x0, L348-L352). -/
noncomputable def geomProfile (n : ℕ) (u : ℝ) (i : Fin (n + 1)) : ℝ :=
  ((n : ℝ) + 1) * u ^ i.val / (∑ j : Fin (n + 1), u ^ j.val)

/-- Parity polynomial P_n(l) = n (n even) or n - 2l (n odd) (L1186). -/
def polyP (n l : ℕ) : ℝ :=
  if Even n then (n : ℝ) else (n : ℝ) - 2 * (l : ℝ)

/-- Combinatorial sequence gamma_n(i) (eq:gamman, L380-L384, L1186). -/
noncomputable def gammaN (n i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + 1) * polyP n i / ((n : ℝ) * ((n : ℝ) + 1)) * (Nat.choose n i : ℝ)

/-- Proposition 3.1 parameter family beta_i and alpha_i (L408). -/
noncomputable def betaParam (n : ℕ) (a1 : ℝ) (i : Fin n) : ℝ :=
  a1 - gammaN n (i.val + 1) - 1 / ((n : ℝ) + 1)

noncomputable def alphaParam (n : ℕ) (a1 : ℝ) (i : Fin n) : ℝ :=
  if h : i.val = 0 then a1 else betaParam n a1 ⟨i.val - 1, by omega⟩

/-- Target nice difference rhs in eq:nicealpha (L369-L372). -/
def niceAlphaRhs (n i : ℕ) : ℝ :=
  if Even n then
    (-1 : ℝ) ^ (i + 1) * (Nat.choose (n + 1) i : ℝ)
  else
    (-1 : ℝ) ^ (i + 1) * ((Nat.choose n i : ℝ) - (Nat.choose n (i - 1) : ℝ))

/-! ### Section 3.1 (cont.): Symmetric Scaled Jacobian J_tilde and Proposition 3.2 -/

/-- Basis vectors e = (1,...,1) and v_i = n - 2i of ker(J_tilde) (Prop. 3.2, L490-L491). -/
def vecE (n : ℕ) : Fin (n + 1) → ℝ := fun _ => 1

def vecV (n : ℕ) : Fin (n + 1) → ℝ := fun i => (n : ℝ) - 2 * (i.val : ℝ)

/-- Endpoint difference vector e_0 - e_n in R^{n+1}. -/
def endpointDiff (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then 1 else if i.val = n then -1 else 0

/-- Symmetric scaled Jacobian J_tilde = alpha_1 * n * J at p = (1,...,1) (eq:goodJ, L480-L486). -/
noncomputable def scaledJacobian (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    (if i = j then -(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)
     else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) +
    (1 / (n : ℝ)) * endpointDiff n i * endpointDiff n j

/-- Principal submatrix J_H^(3) for z_1 = 1, z_2 = 0, j = 3 (rows {0, 1, n}, L555-L565). -/
noncomputable def minorJH3 (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 + 1 / (n : ℝ), 1, -1 / (n : ℝ);
     1, -2, 0;
     -1 / (n : ℝ), 0, -1 + 1 / (n : ℝ)]

/-- Principal submatrix J_H^(4) for z_1 = 1, z_2 = 0, j = 4 (rows {0, 1, 2, n}, L555-L565). -/
noncomputable def minorJH4 (n : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1 + 1 / (n : ℝ), 1, 0, -1 / (n : ℝ);
     1, -2, 1, 0;
     0, 1, -2, 0;
     -1 / (n : ℝ), 0, 0, -1 + 1 / (n : ℝ)]

/-- Printed formula at L564: (1 - 2/n) det(B) - det(B_1). -/
noncomputable def printedL564 (n : ℕ) (detB detB1 : ℝ) : ℝ :=
  (1 - 2 / (n : ℝ)) * detB - detB1

/-- Corrected formula for L564: (1 - 2/n) det(B) + (1 - 1/n) det(B_1). -/
noncomputable def correctedL564 (n : ℕ) (detB detB1 : ℝ) : ℝ :=
  (1 - 2 / (n : ℝ)) * detB + (1 - 1 / (n : ℝ)) * detB1

/-! ### Section 3.2: Centre Manifold Algebra, Gamma_n, chi_n, and Lemma 3.6 Matrices -/

/-- Centre-manifold coordinate parametrisation x_i(s) = 1 + (n - 2i) s + h_i (eq:param_centre, L623). -/
def centreX {n : ℕ} (s : ℝ) (h : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  1 + vecV n i * s + h i

/-- Combinatorial projection Gamma_n(h) = sum_{l=0}^n gamma_n(l) h_l (eq:gamma2, L660). -/
noncomputable def gammaProj {n : ℕ} (h : Fin (n + 1) → ℝ) : ℝ :=
  ∑ l : Fin (n + 1), gammaN n l.val * h l

/-- Weighted sum chi_n(w) = sum_{j=0}^n j w_j (eq:chi-omega1, L694). -/
def chiSum {n : ℕ} (w : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), (j.val : ℝ) * w j

/-- Matrix B in Lemma 3.6 (L748-L755), of size (n - 1) x (n - 1) for n >= 3. -/
noncomputable def lemma36MatB (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun r c =>
    if c.val + 1 = n - 1 then -(((r.val : ℝ) + 2) / (n : ℝ))
    else if r.val ≤ c.val then ((c.val - r.val + 1 : ℕ) : ℝ)
    else 0

/-- Matrix A in eq:reducedsystem of Lemma 3.6 (L788-L795), of size (n - 1) x n for n >= 3. -/
noncomputable def lemma36MatA (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r.val + 1 = n - 1 then
      if c.val + 2 = n then -1 else if c.val + 1 = n then (n : ℝ) else 0
    else if r.val + 2 = n - 1 then
      if c.val = r.val then 1 else if c.val = r.val + 1 then (1 - (n : ℝ)) / (n : ℝ) else 0
    else
      if c.val = r.val then 1
      else if c.val = r.val + 1 then -2
      else if c.val = r.val + 2 then 1
      else 0

/-! ### Section 3.2-3.3: Leading Taylor Coefficient, Unfolding Family, and L993 Factor -/

/-- Multiplicity M(n) = 2 * floor(n / 2) + 1 (n + 1 for even n, n for odd n). -/
def multM (n : ℕ) : ℕ := 2 * (n / 2) + 1

/-- Leading diagonal coefficient c_{m,m} = (-1)^m * 2^m / m! (Lemma 3.8, L841, L913). -/
noncomputable def leadC (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (2 : ℝ) ^ m / (Nat.factorial m : ℝ)

/-- Theorem 3.3 leading coefficient K_M and w_0^(M) = K_M * n (L655, L949-L954). -/
noncomputable def thm33KM (n : ℕ) : ℝ :=
  -(3 * (2 : ℝ) ^ (n + 2)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))

noncomputable def thm33W0Coeff (n : ℕ) : ℝ :=
  -(3 * (2 : ℝ) ^ (n + 2) * (n : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))

/-- Unfolding polynomial Q_{k,mu}^even(u) and Q_{k,mu}^odd(u) (Section 3.3, L970). -/
noncomputable def unfoldPolyEven (k : ℕ) (mu u : ℝ) : ℝ :=
  (u - 1) * ∏ l ∈ Finset.Icc 1 k, (u - (1 + (l : ℝ) * mu)) * (u - (1 + (l : ℝ) * mu)⁻¹)

noncomputable def unfoldPolyOdd (k : ℕ) (mu u : ℝ) : ℝ :=
  (u + 1) * unfoldPolyEven k mu u

/-- Positive rescaling factor r(x) = D_alpha(x) * D_beta(x) with w = r * f (L993). -/
def rescaleFactor {n : ℕ} (alpha beta : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  denomAlpha alpha x * denomBeta beta x

/-! ### The 5 Formalized Main Statements -/

/-- Statement 1 (Section 2, L128-L141, L208-L244, L281-L289, L1030-L1116):
    (a) Exact kinase, phosphatase, and total substrate conservation laws of the full 3n+3 ODEs;
    (b) Exact QSSA slow-manifold equilibrium and Michaelis-Menten reduction with zero sum;
    (c) Strengthened Lemma 2.1: every complex eigenvalue of M_{ij} = a_i delta_{ij} + b_i
        (a_i, b_i > 0) is strictly real and strictly positive;
    (d) Exact determinant det(B_3) = b1 * a2 * a3 auditing the L1115 missing-factor typo. -/
def StatementConservationQSSAAndTransverseSpectrum : Prop :=
  (∀ (n : ℕ) (r : CycleRates n) (x : Fin (n + 1) → ℝ) (y1 y2 : Fin n → ℝ) (xE xF : ℝ),
    fullDxE r x y1 xE + ∑ j : Fin n, fullDy1 r x y1 xE j = 0 ∧
    fullDxF r x y2 xF + ∑ j : Fin n, fullDy2 r x y2 xF j = 0 ∧
    (∑ i : Fin (n + 1), fullDx r x y1 y2 xE xF i) +
      ∑ j : Fin n, (fullDy1 r x y1 xE j + fullDy2 r x y2 xF j) = 0) ∧
  (∀ (n : ℕ) (r : CycleRates n) (Etot Ftot : ℝ) (x : Fin (n + 1) → ℝ),
    (∀ j : Fin n, 0 < r.a1 j ∧ 0 < r.d1 j + r.k1 j ∧ 0 < r.a2 j ∧ 0 < r.d2 j + r.k2 j) →
    (∀ i : Fin (n + 1), 0 ≤ x i) →
    (∀ j : Fin n, fullDy1 r x (qssaY1 r Etot x) (qssaXE r Etot x) j = 0) ∧
    (∀ j : Fin n, fullDy2 r x (qssaY2 r Ftot x) (qssaXF r Ftot x) j = 0) ∧
    qssaXE r Etot x + ∑ j : Fin n, qssaY1 r Etot x j = Etot ∧
    qssaXF r Ftot x + ∑ j : Fin n, qssaY2 r Ftot x j = Ftot ∧
    (∀ i : Fin (n + 1),
      fullDx r x (qssaY1 r Etot x) (qssaY2 r Ftot x) (qssaXE r Etot x) (qssaXF r Ftot x) i =
      mmGeneralRhs r Etot Ftot x i) ∧
    ∑ i : Fin (n + 1), mmGeneralRhs r Etot Ftot x i = 0) ∧
  (∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, 0 < a i ∧ 0 < b i) →
    ∀ (lam : ℂ) (w : Fin n → ℂ),
      (∃ i : Fin n, w i ≠ 0) →
      (Matrix.of fun i j => ((transverseMatrix a b i j : ℝ) : ℂ)).mulVec w = lam • w →
      lam.im = 0 ∧ 0 < lam.re) ∧
  (∀ b1 b2 b3 a2 a3 : ℝ,
    (auxMatB3 b1 b2 b3 a2 a3).det = b1 * a2 * a3 ∧
    (b1 ≠ 0 → a2 ≠ 0 → a3 ≠ 1 → (auxMatB3 b1 b2 b3 a2 a3).det ≠ b1 * a2))

/-- Statement 2 (Section 3.1, L333-L445):
    (a) Exact univariate steady-state polynomial equivalence (eq:u - eq:thepoly) for all n >= 1;
    (b) Exact Proposition 3.1 parameter construction (beta_n = alpha_1, eq:nicealpha,
        polynomial factorization (u-1)^(n+1) / (u-1)^n(u+1), unique positive root u=1,
        and 1 + sum alpha_i = 1 + sum beta_i = alpha_1 * n) for all n >= 2;
    (c) Audit of the published L438-L442 erratum: sum_{i=1}^{n-1} gamma_n(i) = 2/(n+1),
        hence (n+1) * sum_{i=1}^{n-1} gamma_n(i) = 2 != 2/(n+1) for all n >= 2. -/
def StatementUnivariateReductionAndMultiplicityParameters : Prop :=
  (∀ (n : ℕ) (alpha beta : Fin n → ℝ) (u : ℝ),
    1 ≤ n → (∀ i : Fin n, 0 < alpha i ∧ 0 < beta i) → 0 < u →
    (∑ i : Fin (n + 1), geomProfile n u i = (n : ℝ) + 1) ∧
    (∀ i : Fin (n + 1), 0 < geomProfile n u i) ∧
    ((∀ i : Fin (n + 1), mmRhs alpha beta (geomProfile n u) i = 0) ↔
      steadyStatePoly alpha beta u = 0)) ∧
  (∀ (n : ℕ) (a1 : ℝ) (hn : 2 ≤ n),
    gammaN n 0 = -(1 / ((n : ℝ) + 1)) ∧
    gammaN n n = -(1 / ((n : ℝ) + 1)) ∧
    betaParam n a1 ⟨n - 1, by omega⟩ = a1 ∧
    (∀ i : Fin n,
      ((n : ℝ) + 1) * (alphaParam n a1 i - betaParam n a1 i) = niceAlphaRhs n (i.val + 1)) ∧
    (∀ u : ℝ,
      steadyStatePoly (alphaParam n a1) (betaParam n a1) u =
        if Even n then (u - 1) ^ (n + 1) else (u - 1) ^ n * (u + 1)) ∧
    (∀ u : ℝ, 0 < u →
      (steadyStatePoly (alphaParam n a1) (betaParam n a1) u = 0 ↔ u = 1)) ∧
    1 + (∑ i : Fin n, alphaParam n a1 i) = a1 * (n : ℝ) ∧
    1 + (∑ i : Fin n, betaParam n a1 i) = a1 * (n : ℝ) ∧
    (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) = 2 / ((n : ℝ) + 1) ∧
    ((n : ℝ) + 1) * (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) = 2 ∧
    ((n : ℝ) + 1) * (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) ≠ 2 / ((n : ℝ) + 1))

/-- Statement 3 (Section 3.1, Proposition 3.2, L480-L604):
    (a) Symmetry, orthogonal 2D kernel span{e, v}, and exact Cauchy-Schwarz variance
        quadratic form -x^T J_tilde x = sum_{i=0}^{n-1} ((x_i - x_{i+1}) - (x_0 - x_n)/n)^2 >= 0
        for arbitrary n >= 2, proving J_tilde x = 0 <-> x in span{e, v} and every real
        eigenvalue transverse to span{e, v} is strictly negative;
    (b) Substantive audit of the published L564-L565 broken determinant formula for z_1=1, z_2=0:
        true det(J_H^(3)) = -(n-3)/n and det(J_H^(4)) = (n-4)/n match correctedL564,
        refuting printedL564 with exact discrepancies 2 - 1/n and -4 + 2/n (nonzero even at
        rank-deficient sizes n=3 and n=4 where the true determinant vanishes). -/
def StatementJacobianQuadraticFormAndL564Erratum : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    (scaledJacobian n).transpose = scaledJacobian n ∧
    dotProduct (vecE n) (vecV n) = 0 ∧
    (scaledJacobian n).mulVec (vecE n) = 0 ∧
    (scaledJacobian n).mulVec (vecV n) = 0 ∧
    (∀ x : Fin (n + 1) → ℝ,
      -dotProduct x ((scaledJacobian n).mulVec x) =
        ∑ i : Fin n,
          ((x i.castSucc - x i.succ) - (x 0 - x (Fin.last n)) / (n : ℝ)) ^ 2) ∧
    (∀ x : Fin (n + 1) → ℝ,
      ((scaledJacobian n).mulVec x = 0 ↔ ∃ c d : ℝ, ∀ i : Fin (n + 1), x i = c * vecE n i + d * vecV n i)) ∧
    (∀ (lam : ℝ) (x : Fin (n + 1) → ℝ),
      (∃ i : Fin (n + 1), x i ≠ 0) →
      (scaledJacobian n).mulVec x = lam • x →
      lam ≤ 0 ∧ (lam = 0 ↔ ∃ c d : ℝ, ∀ i : Fin (n + 1), x i = c * vecE n i + d * vecV n i))) ∧
  (∀ n : ℕ, 3 ≤ n →
    (minorJH3 n).det = correctedL564 n (-2) 1 ∧
    (minorJH3 n).det = -(((n : ℝ) - 3) / (n : ℝ)) ∧
    (minorJH3 n).det - printedL564 n (-2) 1 = 2 - 1 / (n : ℝ) ∧
    (minorJH3 n).det ≠ printedL564 n (-2) 1 ∧
    (minorJH4 n).det = correctedL564 n 3 (-2) ∧
    (minorJH4 n).det = ((n : ℝ) - 4) / (n : ℝ) ∧
    (minorJH4 n).det - printedL564 n 3 (-2) = -4 + 2 / (n : ℝ) ∧
    (minorJH4 n).det ≠ printedL564 n 3 (-2)) ∧
  ((minorJH3 3).det = 0 ∧ printedL564 3 (-2) 1 = -(5 / 3 : ℝ) ∧
   (minorJH4 4).det = 0 ∧ printedL564 4 3 (-2) = (7 / 2 : ℝ))

/-- Statement 4 (Section 3.2 & Section 5, L664-L823, L1123-L1207):
    (a) Lemma 3.7 descending-factorial orthogonality sum_{l=0}^n l_{[k]} gamma_n(l) for all n >= 2;
    (b) Lemma 3.4 exact denominator identities along the centre-manifold parametrisation;
    (c) Exact weighted-sum identities e . w = 0, chi_n(w) = -(1/2) v . w = (h_n - 2 n s) Gamma_n(h),
        and Lemma 3.5 formula chi_n(K v) = -K n (n+1) (n+2) / 6;
    (d) Lemma 3.6 left-inverse matrix identity B * A = [I_{n-1} | -(2,...,n)^T] for all n >= 3. -/
def StatementCentreManifoldAlgebraAndChiIdentity : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    (Even n →
      (∀ k : ℕ, k < n →
        ∑ l : Fin (n + 1), (Nat.descFactorial l.val k : ℝ) * gammaN n l.val = 0) ∧
      ∑ l : Fin (n + 1), (Nat.descFactorial l.val n : ℝ) * gammaN n l.val =
        -((Nat.factorial n : ℝ) / ((n : ℝ) + 1))) ∧
    (Odd n →
      (∀ k : ℕ, k < n - 1 →
        ∑ l : Fin (n + 1), (Nat.descFactorial l.val k : ℝ) * gammaN n l.val = 0) ∧
      ∑ l : Fin (n + 1), (Nat.descFactorial l.val (n - 1) : ℝ) * gammaN n l.val =
        -(2 * (Nat.factorial (n - 1) : ℝ) / ((n : ℝ) + 1)))) ∧
  (∀ (n : ℕ) (a1 s : ℝ) (h : Fin (n + 1) → ℝ),
    2 ≤ n → h 0 = 0 → (∑ i : Fin (n + 1), h i = 0) →
    denomBeta (betaParam n a1) (centreX s h) = a1 * (n : ℝ) - a1 * (n : ℝ) * s - gammaProj h ∧
    denomAlpha (alphaParam n a1) (centreX s h) =
      a1 * (n : ℝ) + a1 * (n : ℝ) * s - a1 * h (Fin.last n) - gammaProj h ∧
    (∑ i : Fin (n + 1), wVec (alphaParam n a1) (betaParam n a1) (centreX s h) i = 0) ∧
    chiSum (wVec (alphaParam n a1) (betaParam n a1) (centreX s h)) =
      -(1 / 2 : ℝ) * dotProduct (vecV n) (wVec (alphaParam n a1) (betaParam n a1) (centreX s h)) ∧
    chiSum (wVec (alphaParam n a1) (betaParam n a1) (centreX s h)) =
      (h (Fin.last n) - 2 * (n : ℝ) * s) * gammaProj h) ∧
  (∀ (n : ℕ) (K : ℝ),
    chiSum (fun i : Fin (n + 1) => K * vecV n i) =
      -K * ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6)) ∧
  (∀ (n : ℕ), 3 ≤ n →
    ∀ (r : Fin (n - 1)) (c : Fin n),
      (lemma36MatB n * lemma36MatA n) r c =
        if c.val + 1 = n then -((r.val : ℝ) + 2)
        else if r.val = c.val then 1
        else 0)

/-- Statement 5 (Section 3.2-3.3, Theorem 3.3, L653-L657, L830-L998):
    (a) Descending-factorial summation identity (eq:useful2, L830) and leading diagonal
        recurrence c_{m,m} = (-1)^m 2^m / m! (L913);
    (b) Theorem 3.3 exact leading centre-manifold Taylor coefficient K_M and w_0^(M) < 0
        for arbitrary n >= 2, plus direct verification on the n=2 MM centre manifold;
    (c) Unfolding polynomial family Q_{k,mu} (L970): constant term -1, coincidence at mu = 0,
        and 2k+1 strictly distinct positive roots for every k >= 1 and mu > 0;
    (d) Substantive audit of the published L993 erratum: r(0) = (alpha_1 * n)^2 > 9/4 > 1
        (strictly > n^2 >= 4 for even n) for every n >= 2 and positive parameter choice
        beta_i > 0, refuting r(0) = 1 while giving exact f_0^(M) = w_0^(M) / (alpha_1 * n)^2 < 0. -/
def StatementLeadingTaylorCoefficientUnfoldingAndL993Erratum : Prop :=
  (∀ i k : ℕ,
    (∑ l ∈ Finset.range (i + 1), (Nat.descFactorial l k : ℝ)) =
      (Nat.descFactorial i (k + 1) : ℝ) / ((k : ℝ) + 1) + (Nat.descFactorial i k : ℝ)) ∧
  (∀ c : ℕ → ℝ, c 2 = 2 → (∀ m : ℕ, 2 ≤ m → c (m + 1) = -2 * c m / ((m : ℝ) + 1)) →
    ∀ m : ℕ, 2 ≤ m → c m = leadC m) ∧
  (∀ n : ℕ, 2 ≤ n →
    let M := multM n
    let gDot := ∑ l : Fin (n + 1), (Nat.descFactorial l.val (M - 1) : ℝ) * gammaN n l.val
    Odd M ∧
    12 * leadC (M - 1) * gDot / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = thm33KM n ∧
    thm33KM n * (n : ℝ) = thm33W0Coeff n ∧
    thm33W0Coeff n < 0) ∧
  (∀ a1 s : ℝ,
    let h2 : Fin 3 → ℝ := ![0, -(4 / 3 : ℝ) * s ^ 2 + (8 / 9 : ℝ) * s ^ 3,
      (4 / 3 : ℝ) * s ^ 2 - (8 / 9 : ℝ) * s ^ 3]
    let w2 := wVec (alphaParam 2 a1) (betaParam 2 a1) (centreX s h2)
    w2 0 = thm33W0Coeff 2 * s ^ 3 +
      ((32 / 9 : ℝ) * a1 - (64 / 27 : ℝ) * (a1 - 1) * s + (64 / 81 : ℝ) * (a1 - 1) * s ^ 2) * s ^ 4 ∧
    w2 1 = (-(64 / 9 : ℝ) * a1 + 16 / 3 +
      ((128 / 27 : ℝ) * a1 - 64 / 9) * s +
      (-(128 / 81 : ℝ) * a1 + 64 / 27) * s ^ 2) * s ^ 4 ∧
    thm33W0Coeff 2 = -(8 / 3 : ℝ)) ∧
  (∀ (k : ℕ) (mu : ℝ), 1 ≤ k → 0 < mu →
    unfoldPolyEven k mu 0 = -1 ∧
    unfoldPolyOdd k mu 0 = -1 ∧
    (∀ u : ℝ, unfoldPolyEven k 0 u = (u - 1) ^ (2 * k + 1)) ∧
    (∀ u : ℝ, unfoldPolyOdd k 0 u = (u + 1) * (u - 1) ^ (2 * k + 1)) ∧
    ∃ roots : Fin (2 * k + 1) → ℝ,
      Function.Injective roots ∧
      (∀ i : Fin (2 * k + 1), 0 < roots i ∧ unfoldPolyEven k mu (roots i) = 0 ∧
        unfoldPolyOdd k mu (roots i) = 0)) ∧
  (∀ (n : ℕ) (a1 : ℝ), 2 ≤ n →
    (∀ i : Fin n, 0 < betaParam n a1 i) →
    rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) = (a1 * (n : ℝ)) ^ 2 ∧
    (Even n → (n : ℝ) ^ 2 < rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n)) ∧
    (9 / 4 : ℝ) < rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) ∧
    rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) ≠ 1 ∧
    thm33W0Coeff n / rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) < 0)

theorem nonvacuous :
    ∃ n : ℕ, 2 ≤ n ∧ thm33W0Coeff n = -(8 / 3 : ℝ) ∧
      (minorJH3 3).det = 0 ∧ printedL564 3 (-2) 1 = -(5 / 3 : ℝ) := by
  refine ⟨2, le_rfl, ?_, ?_, ?_⟩
  · unfold thm33W0Coeff
    norm_num
  · unfold minorJH3
    simp [Matrix.det_fin_three]
    norm_num
  · unfold printedL564
    norm_num

end BioProblems.UnlimitedMultistabilityPhosphorylation
