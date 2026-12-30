import Mathlib

/-!
# Dynamics of Random Recurrent Networks with Correlated Low-Rank Structure

Formal specification for Friedrich Schuessler, Alexis Dubreuil, Francesca Mastrogiuseppe,
Srdjan Ostojic, and Omri Barak (2020), *Physical Review Research* 2(1):013111
(DOI:10.1103/PhysRevResearch.2.013111), arXiv:1909.04358 (`q-bio.NC`).

Encodes:
1. Arbitrary-dimension Matrix Determinant Lemma and resolvent outlier equation
   (Sec. III.A L282-L303), truncated `K = 2` real/complex-conjugate outliers (L360-L368),
   and exponential / `K`-exponential overlap series collapse (L377-L387, Appendix C L1346-L1354).
2. Exact general-`K` Cauchy-matrix least-squares norm identity (Sec. III.B L460-L486,
   Appendix D L1385-L1472), proving analytically for every `K : ℕ` what the paper verified
   analytically only for `K = 1, 2` and numerically for larger `K`, plus monotonicity in `g`.
3. Mean-field fixed-point correspondence `λ = 1 / ⟨φ'⟩`, driven feedback equation,
   arbitrary-dimension resolvent partial-fractions splitting, autonomous stability
   factorization (Sec. IV.B-C L662-L865, Appendix E L1648, Appendix F-G L1931-L2082), and
   an analytic proof of the universal stability (`Re(γ_±) < 1`) and bulk-hiding (`γ_- < r`)
   bounds observed numerically in Fig. 7.
4. Arbitrary-dimension rank-two outlier determinant equation, ring-attractor degeneracy,
   and exact universal rank-two stability determinant/trace factorization
   (Sec. V L898-L988, Appendix H L2115-L2205).
5. Verbatim audit, counterexamples, and corrected theorems for three published errata:
   (i) Appendix B L1296-L1301 factor-of-2 variance error (`4 g^4 / N + 4 g^4 / N^2` vs printed
   `2 g^4 / N`), (ii) Appendix E L1501-L1503 (repeated L1521, L1530) correlation-square error
   (`√(1 - ρ)` vs `√(1 - ρ^2)`), and (iii) Appendix F L1701-L1704 missing rank-one perturbation
   on the LHS of the stability characteristic determinant (together with Sec. IV.C L780 transpose).
-/

namespace BioProblems.CorrelatedLowRankRNNDynamics

/-- Explicit Cauchy-residue coefficients solving the least-squares outlier linear system
    `∑_β a_β / (λ_α - g^2 / λ_β) = 1` (Appendix D L1435-L1440). -/
noncomputable def cauchyResidue {K : ℕ} (g : ℝ) (lam : Fin K → ℝ) (beta : Fin K) : ℝ :=
  -(∏ alpha : Fin K, (g ^ 2 / lam beta - lam alpha)) /
    (∏ gamma ∈ Finset.univ.erase beta, (g ^ 2 / lam beta - g ^ 2 / lam gamma))

/-- Linear coefficient `c = 1 + q + κ^2 ⟨φ'''⟩ / ⟨φ'⟩` of the autonomous stability
    quadratic `γ^2 - c γ + q = 0` (Appendix G `eq:def_c`, L2063-L2068). -/
noncomputable def stabilityQuadC (q kappa dphi d3phi : ℝ) : ℝ :=
  1 + q + kappa ^ 2 * (d3phi / dphi)

/-- Mean-field rank-two stability matrix `Q̃_γ = λ⁻¹ (Q_{λγ} + A ΔQ κ κ^T)` with
    `ΔQ = γ Q_λ - Q_{λγ}` (Appendix H L2160-L2171). -/
noncomputable def rankTwoQtilde (lam gamma A : ℂ)
    (Qlg Ql : Matrix (Fin 2) (Fin 2) ℂ) (kv : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lam⁻¹ • (Qlg + A • Matrix.vecMulVec ((gamma • Ql - Qlg).mulVec kv) kv)

/-- Exact finite-`N` variance of `m^T J^T J m / N` for i.i.d. `m_i ~ N(0, 1)` and
    `J_{ij} ~ N(0, g^2 / N)` (correcting Appendix B L1296-L1301). -/
noncomputable def varMJTJmExact (g N : ℝ) : ℝ :=
  4 * g ^ 4 / N + 4 * g ^ 4 / N ^ 2

/-- Printed leading-order variance in Appendix B L1298: `2 g^4 / N`. -/
noncomputable def varMJTJmPrintedL1298 (g N : ℝ) : ℝ :=
  2 * g ^ 4 / N

/-- Variance of `N * n` produced by the printed Appendix E `eq:nx` (L1502, L1521, L1530)
    with `√(1 - ρ)` instead of `√(1 - ρ^2)`. -/
noncomputable def varNPrintedL1502 (sigmaN rho : ℝ) : ℝ :=
  sigmaN ^ 2 * (1 - rho) + sigmaN ^ 2 * rho ^ 2

/-- Variance of `N * n` produced by the corrected Cholesky representation with `√(1 - ρ^2)`. -/
noncomputable def varNCorrected (sigmaN rho : ℝ) : ℝ :=
  sigmaN ^ 2 * (1 - rho ^ 2) + sigmaN ^ 2 * rho ^ 2

/-- Actual Pearson correlation between `n` and `x` implied by the printed `eq:nx` (L1502). -/
noncomputable def corrNPrintedL1502 (rho : ℝ) : ℝ :=
  rho / Real.sqrt (1 - rho + rho ^ 2)

/-- Statement 1: Arbitrary-dimension Matrix Determinant Lemma and resolvent outlier equation
    (Sec. III.A L282-L303), truncated `K = 2` real and complex-conjugate outliers (L360-L368),
    and exponential / `K`-exponential overlap series collapse (L377-L387, Appendix C L1346-L1354). -/
def StatementOutlierSpectrumAndOverlaps : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (m v : Fin n → ℂ),
    IsUnit A.det →
    (A + Matrix.vecMulVec m v).det = (1 + dotProduct v (A⁻¹.mulVec m)) * A.det) ∧
  (∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) (m v : Fin n → ℂ) (z : ℂ),
    z ≠ 0 →
    IsUnit (J - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det →
    (((J + Matrix.vecMulVec m v) - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 ↔
      z = dotProduct v ((1 - z⁻¹ • J)⁻¹.mulVec m))) ∧
  (∀ theta0 theta1 : ℝ, 0 ≤ theta0 ^ 2 + 4 * theta1 →
    let s := Real.sqrt ((theta0 / 2) ^ 2 + theta1)
    let lp := theta0 / 2 + s
    let lm := theta0 / 2 - s
    lp ^ 2 - theta0 * lp - theta1 = 0 ∧
    lm ^ 2 - theta0 * lm - theta1 = 0 ∧
    lp + lm = theta0 ∧
    lp * lm = -theta1) ∧
  (∀ theta0 theta1 : ℝ, theta0 ^ 2 + 4 * theta1 < 0 →
    let omega := Real.sqrt (-theta1 - (theta0 / 2) ^ 2)
    let lp : ℂ := ((theta0 / 2 : ℝ) : ℂ) + (omega : ℂ) * Complex.I
    let lm : ℂ := ((theta0 / 2 : ℝ) : ℂ) - (omega : ℂ) * Complex.I
    0 < omega ∧
    lp ≠ 0 ∧ lm ≠ 0 ∧
    lp = (theta0 : ℂ) + (theta1 : ℂ) / lp ∧
    lm = (theta0 : ℂ) + (theta1 : ℂ) / lm ∧
    lp + lm = (theta0 : ℂ)) ∧
  (∀ theta0 b lam : ℂ, lam ≠ 0 → ‖b / lam‖ < 1 →
    (∑' k : ℕ, (theta0 * b ^ k) / lam ^ k) = theta0 * lam / (lam - b) ∧
    (lam = (∑' k : ℕ, (theta0 * b ^ k) / lam ^ k) ↔ lam = theta0 + b)) ∧
  (∀ (K : ℕ) (a b : Fin K → ℂ) (lam : ℂ),
    lam ≠ 0 →
    (∀ alpha : Fin K, ‖b alpha / lam‖ < 1) →
    (∑' k : ℕ, (∑ alpha : Fin K, a alpha * (b alpha) ^ k) / lam ^ k) =
      lam * ∑ alpha : Fin K, a alpha / (lam - b alpha) ∧
    (lam = (∑' k : ℕ, (∑ alpha : Fin K, a alpha * (b alpha) ^ k) / lam ^ k) ↔
      1 = ∑ alpha : Fin K, a alpha / (lam - b alpha)))

/-- Statement 2: Exact Cauchy Gram matrix geometric series (`eq:AAT` L1417-L1427), existence
    of the explicit residue solution, universal general-`K` exact least-squares norm identity
    `∑_β λ_β a_β = g^2 (∏_α λ_α^2 / g^2 - 1)` settling Appendix D L1435-L1470 for all `K : ℕ`,
    and strict decrease of the single-outlier Frobenius norm `√(λ^2 - g^2)` in `g` (L483-L486). -/
def StatementLeastSquaresCauchyNormExact : Prop :=
  (∀ N g lam1 lam2 : ℝ, lam1 ≠ 0 → lam2 ≠ 0 → |g ^ 2 / (lam1 * lam2)| < 1 →
    (N / (lam1 * lam2)) * (∑' k : ℕ, (g ^ 2 / (lam1 * lam2)) ^ k) =
      N / (lam1 * lam2 - g ^ 2)) ∧
  (∀ (K : ℕ) (g : ℝ) (lam : Fin K → ℝ),
    g ≠ 0 →
    Function.Injective lam →
    (∀ alpha : Fin K, lam alpha ≠ 0) →
    (∀ alpha beta : Fin K, lam alpha * lam beta ≠ g ^ 2) →
    (∀ alpha : Fin K,
      ∑ beta : Fin K, cauchyResidue g lam beta / (lam alpha - g ^ 2 / lam beta) = 1) ∧
    (∀ a : Fin K → ℝ,
      (∀ alpha : Fin K, ∑ beta : Fin K, a beta / (lam alpha - g ^ 2 / lam beta) = 1) →
      ∑ beta : Fin K, lam beta * a beta =
        g ^ 2 * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1)) ∧
    (∀ (N : ℝ) (c : Fin K → ℝ), 0 < N →
      (∀ alpha : Fin K, ∑ beta : Fin K, (N / (lam alpha * lam beta - g ^ 2)) * c beta = 1) →
      ∑ beta : Fin K, c beta =
        (g ^ 2 / N) * ((∏ alpha : Fin K, (lam alpha) ^ 2 / g ^ 2) - 1))) ∧
  (∀ g1 g2 lam : ℝ, 0 < g1 → g1 < g2 → g2 < |lam| →
    Real.sqrt (lam ^ 2 - g2 ^ 2) < Real.sqrt (lam ^ 2 - g1 ^ 2))

/-- Statement 3: Driven feedback equation (`eq:kappa` L1648), autonomous mean-field
    correspondence `λ = 1 / ⟨φ'⟩` (`eq:dphi`, `eq:eigval_dphi` L721-L735), arbitrary-dimension
    resolvent partial-fractions identity (L1931-L1951), autonomous stability factorization
    (`eq:gamma_auto` L2047, `eq:gamma_j` L833), and analytic proof of the universal stability
    (`Re(γ_±) < 1`) and bulk-hiding (`γ_- < r`) bounds for `γ_±` (L816-L825, L2059-L2082). -/
def StatementMeanFieldSelfConsistencyAndAutonomousStability : Prop :=
  (∀ kappa dphi Sm SI : ℝ, 1 - dphi * Sm ≠ 0 →
    (kappa = dphi * (kappa * Sm + SI) ↔ kappa = (dphi * SI) / (1 - dphi * Sm))) ∧
  (∀ kappa dphi S : ℝ, kappa ≠ 0 → 0 < dphi → dphi < 1 →
    (kappa = kappa * dphi * S ↔ (1 / dphi = S ∧ 1 < 1 / dphi))) ∧
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ),
    a ≠ 1 →
    IsUnit (1 - A).det →
    IsUnit (1 - a • A).det →
    (1 - a)⁻¹ • ((1 - A)⁻¹ - a • (1 - a • A)⁻¹) = (1 - a • A)⁻¹ * (1 - A)⁻¹) ∧
  (∀ lam gamma q kappa d3phi Sm : ℂ, lam ≠ 0 → gamma ≠ q → gamma ≠ 1 →
    (lam * gamma - Sm =
      (d3phi * kappa ^ 2 * lam * gamma / ((gamma - q) * (gamma - 1))) * (lam * gamma - Sm) ↔
      (lam * gamma - Sm) *
        (d3phi * kappa ^ 2 * lam * gamma / ((gamma - q) * (gamma - 1)) - 1) = 0) ∧
    (d3phi * kappa ^ 2 * lam * gamma / ((gamma - q) * (gamma - 1)) - 1 = 0 ↔
      gamma ^ 2 - (1 + q + kappa ^ 2 * lam * d3phi) * gamma + q = 0)) ∧
  (∀ (lam_i : ℝ) (lam_j : ℂ), 0 < lam_i →
    (1 < (lam_j / (lam_i : ℂ)).re ↔ lam_i < lam_j.re)) ∧
  (∀ x : ℝ,
    let phi := Real.tanh x
    let dphi := 1 - phi ^ 2
    let d2phi := -2 * phi * dphi
    0 < dphi ∧ dphi ≤ 1 ∧ d2phi * phi ≤ 0 ∧ d2phi * phi + dphi ^ 2 ≤ dphi ^ 2 ∧
    (x ≠ 0 → d2phi * phi < 0)) ∧
  (∀ q r kappa dphi d3phi : ℝ,
    0 < r → r ≤ 1 → 0 < q → q < r ^ 2 → kappa ≠ 0 → 0 < dphi → d3phi < 0 →
    -(kappa ^ 2 * (d3phi / dphi)) < 1 →
    let c := stabilityQuadC q kappa dphi d3phi
    q < c ∧ 0 < c ∧ c / 2 < 1 ∧
    ((c / 2) ^ 2 < q →
      let gp : ℂ := ((c / 2 : ℝ) : ℂ) + (Real.sqrt (q - (c / 2) ^ 2) : ℂ) * Complex.I
      gp ^ 2 - (c : ℂ) * gp + (q : ℂ) = 0 ∧ gp.re < 1 ∧ Complex.normSq gp < r ^ 2) ∧
    (q ≤ (c / 2) ^ 2 →
      let gp := c / 2 + Real.sqrt ((c / 2) ^ 2 - q)
      let gm := c / 2 - Real.sqrt ((c / 2) ^ 2 - q)
      gp ^ 2 - c * gp + q = 0 ∧ gm ^ 2 - c * gm + q = 0 ∧
      0 < gm ∧ gm ≤ gp ∧ gp < 1 ∧ gm < r))

/-- Statement 4: Arbitrary-dimension rank-two outlier determinant equation (`eq:eigvals_r2`
    L911-L928), symmetric ring-attractor degeneracy (`eq:kappa_ev`, `eq:delta_circle` L953-L988),
    and universal rank-two stability factorization (`eq:stab_eigvals_r2` L2160-L2205) valid for
    all `2 × 2` matrices `Q_{λγ}, Q_λ` and eigenvectors `Q_λ κ = λ κ`. -/
def StatementRankTwoStabilityFactorization : Prop :=
  (∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) (m u n1 v : Fin n → ℂ) (lam : ℂ),
    lam ≠ 0 →
    IsUnit (J - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det →
    let Mlam := (1 - lam⁻¹ • J)⁻¹
    let Qlam : Matrix (Fin 2) (Fin 2) ℂ :=
      !![dotProduct n1 (Mlam.mulVec m), dotProduct n1 (Mlam.mulVec u);
         dotProduct v (Mlam.mulVec m), dotProduct v (Mlam.mulVec u)]
    ((J + Matrix.vecMulVec m n1 + Matrix.vecMulVec u v) -
        lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (J - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det *
        lam⁻¹ ^ 2 * (lam ^ 2 - lam * Qlam.trace + Qlam.det) ∧
    (((J + Matrix.vecMulVec m n1 + Matrix.vecMulVec u v) -
        lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 ↔
      lam ^ 2 - lam * Qlam.trace + Qlam.det = 0)) ∧
  (∀ (lam Delta0 g mPhi2 theta : ℝ), g ^ 2 * mPhi2 ≤ Delta0 →
    let R := Real.sqrt (Delta0 - g ^ 2 * mPhi2)
    let kv : Fin 2 → ℝ := ![R * Real.cos theta, R * Real.sin theta]
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec kv = lam • kv ∧
    g ^ 2 * mPhi2 + kv 0 ^ 2 + kv 1 ^ 2 = Delta0) ∧
  (∀ (lam gamma A : ℂ) (Qlg Ql : Matrix (Fin 2) (Fin 2) ℂ) (kv : Fin 2 → ℂ),
    lam ≠ 0 →
    Ql.mulVec kv = lam • kv →
    let Qtilde := rankTwoQtilde lam gamma A Qlg Ql kv
    lam ^ 2 * (gamma ^ 2 - gamma * Qtilde.trace + Qtilde.det) =
      ((lam * gamma) ^ 2 - (lam * gamma) * Qlg.trace + Qlg.det) *
        (1 - A * dotProduct kv kv))

/-- Statement 5: Audit, counterexamples, and exact corrected theorems for three verbatim
    published errata in Schuessler et al. (2020, arXiv:1909.04358):
    (i) Appendix B L1296-L1301 factor-of-2 variance error (`4 g^4/N + 4 g^4/N^2` vs `2 g^4/N`),
    (ii) Appendix E `eq:nx` L1501-L1503 (repeated L1521, L1530) `√(1 - ρ)` vs `√(1 - ρ^2)`,
    (iii) Appendix F L1701-L1704 missing rank-one perturbation on LHS of the stability
    determinant lemma (together with Sec. IV.C L780 transpose `m n^T`). -/
def StatementPublishedErrataAudit : Prop :=
  (∀ g N : ℝ, g ≠ 0 → 0 < N →
    (g ^ 4 / N ^ 4) * (N ^ 2 + 2 * N) ^ 2 - g ^ 4 = varMJTJmExact g N ∧
    g ^ 4 * ((1 - 1 / N) * (1 + 2 / N) + 3 * (1 / N - 1 / N ^ 2) + 9 / N ^ 2 - 1) =
      varMJTJmExact g N ∧
    varMJTJmExact g N - varMJTJmPrintedL1298 g N = 2 * g ^ 4 / N + 4 * g ^ 4 / N ^ 2 ∧
    varMJTJmPrintedL1298 g N < varMJTJmExact g N ∧
    varMJTJmExact g N / varMJTJmPrintedL1298 g N = 2 + 2 / N) ∧
  (∀ sigmaN rho : ℝ, sigmaN ≠ 0 →
    varNPrintedL1502 sigmaN rho - sigmaN ^ 2 = sigmaN ^ 2 * rho * (rho - 1) ∧
    varNCorrected sigmaN rho = sigmaN ^ 2 ∧
    (rho ≠ 0 → rho ≠ 1 → varNPrintedL1502 sigmaN rho ≠ sigmaN ^ 2)) ∧
  (∀ sigmaN : ℝ, 0 < sigmaN →
    varNPrintedL1502 sigmaN (1 / 2) = (3 / 4) * sigmaN ^ 2 ∧
    varNPrintedL1502 sigmaN (-1) = 3 * sigmaN ^ 2 ∧
    corrNPrintedL1502 (1 / 2) = 1 / Real.sqrt 3 ∧
    corrNPrintedL1502 (1 / 2) ≠ 1 / 2 ∧
    (∀ rho : ℝ, -1 ≤ rho → rho ≤ 1 →
      sigmaN * rho / Real.sqrt (varNCorrected sigmaN rho) = rho)) ∧
  (((0 : Matrix (Fin 1) (Fin 1) ℂ) - (2 : ℂ) • 1).det ≠
    (1 + dotProduct (![1] : Fin 1 → ℂ)
      (((0 : Matrix (Fin 1) (Fin 1) ℂ) - (2 : ℂ) • 1)⁻¹.mulVec (![1] : Fin 1 → ℂ))) *
      ((0 : Matrix (Fin 1) (Fin 1) ℂ) - (2 : ℂ) • 1).det) ∧
  (∀ (n : ℕ) (J R' : Matrix (Fin n) (Fin n) ℂ) (m v : Fin n → ℂ) (gamma : ℂ),
    IsUnit (J * R' - gamma • (1 : Matrix (Fin n) (Fin n) ℂ)).det →
    (((J + Matrix.vecMulVec m v) * R') - gamma • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (1 + dotProduct (R'.transpose.mulVec v) ((J * R' - gamma • 1)⁻¹.mulVec m)) *
        (J * R' - gamma • (1 : Matrix (Fin n) (Fin n) ℂ)).det)

theorem nonvacuous :
    ∃ g N : ℝ, g ≠ 0 ∧ 0 < N ∧
      varMJTJmExact g N / varMJTJmPrintedL1298 g N = 2 + 2 / N ∧
      varNPrintedL1502 1 (1 / 2) = 3 / 4 := by
  refine ⟨1, 100, by norm_num, by norm_num, ?_, ?_⟩
  · unfold varMJTJmExact varMJTJmPrintedL1298
    norm_num
  · unfold varNPrintedL1502
    norm_num

end BioProblems.CorrelatedLowRankRNNDynamics
