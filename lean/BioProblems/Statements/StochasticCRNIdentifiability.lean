import Mathlib

/-!
# Identifiability of Stochastically Modelled Reaction Networks

Formal specification for German Enciso, Radek Erban, and Jinsu Kim (2021),
*European Journal of Applied Mathematics* 32(5):865-887
(DOI:10.1017/S0956792520000492), arXiv:2006.02272 (`math.PR, q-bio.MN`).

Encodes and audits five core results anchored to `arxiv.tex`:
1. Stochastic vs. deterministic identifiability of bursty birth-death networks
   (eqs. (1.1)-(1.3), L183-L220) and exact hyperplane time-rescaling / moment ODEs
   of reversible isomerization vs. bimolecular reactions (Example 3.2, eqs. (3.5)-(3.8),
   L1196-L1270).
2. Arbitrary-dimension, arbitrary-order simplex inference and identifiability:
   falling-factorial standard property and lexicographical triangularity (repairing
   the `<=` vs `<` typo at L815), Lemma 3.1 (L615-L645), Theorem 3.1 recursive
   inference algorithm (eq. (3.2), L767-L845) with Example 3.1 (L697-L760),
   Lemma 3.2 (L887-L919), and Theorem 3.2 (L925-L968).
3. Conservation-law hyperplane construction (Theorem 3.3, L1014-L1091), verbatim
   published erratum refutation of Theorem 3.4 (L1101-L1143) via the conservative
   `3 X_1 <-> 2 X_2` system with `v = (2, 3)` on `S_{(2,3), 7} = {(2, 1)}` (and the
   non-integer shift `(N' - N) / v_1` flaw at L1139-L1141), plus the repaired general
   Theorem 3.4 under the charged-state hypothesis.
4. Polynomial interpolation on arbitrary state sets (Lemma 4.1, Examples 4.1-4.2,
   L1314-L1619), verbatim published erratum refutation of L1398-L1400 (`D_2 = 0 != 2`)
   and Theorem 4.1 condition (4.4) (`|z_i| <= D_i(lambda_z)` is neither sufficient nor
   necessary, L1408-L1440), plus the exact necessary-and-sufficient repaired Theorem 4.1.
5. Verbatim published erratum refutation of the Definition 5.2 intensity distance
   `delta^I_U` (L1764-L1786, nonzero self-distance contradicting Examples 5.2-5.3),
   the corrected pseudometric `delta^{I,corr}_U` with exact identifiability separation
   on `S_N`, Proposition 5.1 uniform bound (L1913-L1936), Example 5.1 exact rate
   `81` (L1724-L1735), and the holding-time vs. cumulative-time audit (L1680, L1711).
-/

namespace BioProblems.StochasticCRNIdentifiability

/-- Deterministic and stochastic mean trajectory for the bursty birth-death family
    `∅ --(1/m)--> m X_1`, `X_1 --(1)--> ∅` with `X_1(0) = 0` (eq. (1.3), L200-L212). -/
noncomputable def burstMean (t : ℝ) : ℝ :=
  1 - Real.exp (-t)

/-- Exact CME variance of `∅ --(1/m)--> m X_1`, `X_1 --(1)--> ∅` with `X_1(0) = 0`,
    generalizing eq. (1.1) (`m = 1`, L214-L216) and eq. (1.2) (`m = 4`, L217-L219). -/
noncomputable def burstVariance (m : ℕ) (t : ℝ) : ℝ :=
  ((m : ℝ) + 1) / 2 - Real.exp (-t) - ((m : ℝ) - 1) / 2 * Real.exp (-2 * t)

/-- Exact mean `⟨X_1(t)⟩` of `X_1 <-> X_2` with `X(0) = (N, 0)` (eq. (3.8), L1242-L1250). -/
noncomputable def isomMean (N t : ℝ) : ℝ :=
  N / 2 * (1 + Real.exp (-2 * t))

/-- Exact variance `Var(X_1(t))` of `X_1 <-> X_2` with `X(0) = (N, 0)` (eq. (3.8), L1242-L1250). -/
noncomputable def isomVariance (N t : ℝ) : ℝ :=
  N / 4 * (1 - Real.exp (-4 * t))

/-- Transition rates of the bimolecular conservative network (eq. (3.7), L1225-L1231):
    `2 X_1 <-> X_1 + X_2 <-> 2 X_2` with all rate constants equal to 1. -/
def isomBimolRateFwd (x1 x2 : ℝ) : ℝ :=
  x1 * (x1 - 1) + x1 * x2

def isomBimolRateRev (x1 x2 : ℝ) : ℝ :=
  x1 * x2 + x2 * (x2 - 1)

/-- `L^1` norm `‖x‖_1 = ∑_i x_i` on the nonnegative integer lattice `ℕ^d` (L561). -/
def l1Norm {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, x i

/-- Weighted conservation order `v · x = ∑_i v_i x_i` (eq. (2.5), L566, L594). -/
def vOrder {d : ℕ} (v x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, v i * x i

/-- Finite simplex `S_N = {x ∈ ℕ^d | ‖x‖_1 ≤ N}` (eq. (2.4), L559-L563). -/
def simplexFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter (fun x => l1Norm x ≤ N)

/-- Set-level simplex `S_N ⊆ ℕ^d` (eq. (2.4), L559-L563). -/
def simplexSet (d N : ℕ) : Set (Fin d → ℕ) :=
  {x | l1Norm x ≤ N}

/-- Finite conservation hyperplane `S_{v, N} = {x ∈ ℕ^d | v · x = N}` for `v ∈ ℤ^d_{>0}`
    (eq. (2.5), L564-L567). -/
def hyperplaneFinset {d : ℕ} (v : Fin d → ℕ) (N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter (fun x => vOrder v x = N)

/-- Set-level conservation hyperplane `S_{v, N} ⊆ ℕ^d` (eq. (2.5), L564-L567). -/
def hyperplaneSet {d : ℕ} (v : Fin d → ℕ) (N : ℕ) : Set (Fin d → ℕ) :=
  {x | vOrder v x = N}

/-- Lexicographical strict order `u ≺ v` on `ℕ^d` (eq. (2.6), L576-L579). -/
def lexLt {d : ℕ} (u v : Fin d → ℕ) : Prop :=
  ∃ k : Fin d, u k < v k ∧ ∀ i : Fin d, i < k → u i = v i

instance instDecidableLexLt {d : ℕ} (u v : Fin d → ℕ) : Decidable (lexLt u v) := by
  unfold lexLt
  infer_instance

/-- Multivariate falling factorial `x^(y) = ∏_i x_i (x_i - 1) ... (x_i - y_i + 1)`
    in stochastic mass-action kinetics (eq. (2.3), L515-L521). -/
def multiFallingFact {d : ℕ} (x y : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((Nat.descFactorial (x i) (y i) : ℕ) : ℝ)

/-- Total mass-action transition rate for a fixed transition vector from rate-constant
    table `c` of order at most `N` (L495-L521). -/
def massActionRate {d : ℕ} (N : ℕ) (c : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) : ℝ :=
  ∑ y ∈ simplexFinset d N, c y * multiFallingFact x y

/-- Strict lower-order states `{w ∈ S_{‖y‖_1} | ‖w‖_1 < ‖y‖_1}` for recursive inference. -/
def lowerSimplex {d : ℕ} (y : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  (simplexFinset d (l1Norm y)).filter (fun w => l1Norm w < l1Norm y)

/-- Recursive mass-action rate-constant inference algorithm (eq. (3.2), L767-L785). -/
noncomputable def inferCoeff {d : ℕ} (lamStar : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) : ℝ :=
  (lamStar y - ∑ w ∈ (lowerSimplex y).attach,
    inferCoeff lamStar w.1 * multiFallingFact y w.1) / multiFallingFact y y
termination_by l1Norm y
decreasing_by
  exact (Finset.mem_filter.mp w.2).2

/-- Target transition rates on `S_2` from Example 3.1 / Figure 2 (L697-L760). -/
def ex31Target (x : Fin 2 → ℕ) : ℝ :=
  if x = ![0, 0] then 2
  else if x = ![0, 1] then 2
  else if x = ![0, 2] then 4
  else if x = ![1, 0] then 2
  else if x = ![1, 1] then 3
  else if x = ![2, 0] then 2
  else 0

/-- Expected inferred rate constants on `S_2` from Example 3.1 (L749-L760). -/
def ex31Expected (y : Fin 2 → ℕ) : ℝ :=
  if y = ![0, 0] then 2
  else if y = ![0, 2] then 1
  else if y = ![1, 1] then 1
  else 0

/-- Hyperplane mass-action rate constants constructed in Theorem 3.3 (L1045-L1060). -/
noncomputable def hyperplaneCoeff {d : ℕ} (v : Fin d → ℕ) (N : ℕ)
    (lam : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) : ℝ :=
  if vOrder v y = N then lam y / multiFallingFact y y else 0

/-- Conservation vector `v = (2, 3)` for the Theorem 3.4 counterexample. -/
def v23 : Fin 2 → ℕ := ![2, 3]

/-- Example 4.1 interpolation matrices `M` for `z^2 = (-1, 1)` and `z^3 = (0, -1)` (L1546-L1562). -/
def ex41MatZ2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 10, 10; 1, 11, 9; 1, 10, 9]

def ex41MatZ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 11, 8; 1, 10, 8; 1, 11, 7]

/-- Example 4.2 singular matrix `M` on `S_{(1,1), 2}` (L1610-L1618). -/
def ex42MatSing : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 0; 1, 1, 1; 1, 0, 2]

/-- Polynomial `lambda(1, x_2) = x_2^2 + 1` from the L1398-L1400 `D_2` example audit. -/
noncomputable def ex41ErrPoly : Polynomial ℝ :=
  Polynomial.X ^ 2 + 1

/-- Counterexample polynomial `lambda(x) = x^2 = x^(1) + x^(2)` refuting Theorem 4.1
    condition (4.4) sufficiency (L1424-L1439). -/
noncomputable def err41CounterPoly : Polynomial ℝ :=
  Polynomial.X ^ 2

def err41CounterCoeff (y : Fin 1 → ℕ) : ℝ :=
  if y 0 = 1 ∨ y 0 = 2 then 1 else 0

/-- Bimolecular dimerization polynomial `x^(2) = x^2 - x` refuting Theorem 4.1
    condition (4.4) necessity for `2 X_1 -> ∅` (`z = -2`). -/
noncomputable def dimerPoly : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.X

/-- Maximum of `0` and `f` over a finite set `s`. -/
noncomputable def finsetMax0 {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if h : s.Nonempty then max 0 (s.sup' h f) else 0

/-- Verbatim printed intensity distance `delta^I_U` from Definition 5.2 (L1774-L1784),
    where the second and third inner maxima mistakenly range over all `Z_1` and `Z_2`
    instead of `Z_1 \ Z_2` and `Z_2 \ Z_1`. -/
noncomputable def printedIntensityDist {d : ℕ} (U : Finset (Fin d → ℕ))
    (Z₁ Z₂ : Finset (Fin d → ℤ))
    (lam₁ lam₂ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) : ℝ :=
  finsetMax0 U fun x =>
    max (finsetMax0 (Z₁ ∩ Z₂) fun z => |lam₁ z x - lam₂ z x|)
      (max (finsetMax0 Z₁ fun z => lam₁ z x)
           (finsetMax0 Z₂ fun z => lam₂ z x))

/-- Corrected intensity distance `delta^{I,corr}_U` using set differences `Z_1 \ Z_2` and
    `Z_2 \ Z_1` (equivalently `max_{x ∈ U, z ∈ Z_1 ∪ Z_2} |lam₁_ext z x - lam₂_ext z x|`). -/
noncomputable def correctedIntensityDist {d : ℕ} (U : Finset (Fin d → ℕ))
    (Z₁ Z₂ : Finset (Fin d → ℤ))
    (lam₁ lam₂ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) : ℝ :=
  finsetMax0 U fun x =>
    max (finsetMax0 (Z₁ ∩ Z₂) fun z => |lam₁ z x - lam₂ z x|)
      (max (finsetMax0 (Z₁ \ Z₂) fun z => |lam₁ z x|)
           (finsetMax0 (Z₂ \ Z₁) fun z => |lam₂ z x|))

/-- Example 5.1 one-species transition rate `1 + 2 x_1 + 3 x_1(x_1 - 1)(x_1 - 2)` (L1724-L1729). -/
def ex51Rate (x : ℝ) : ℝ :=
  1 + 2 * x + 3 * x * (x - 1) * (x - 2)

/-- Statement 1: Bursty birth-death deterministic non-identifiability vs. exact CME variance
    identifiability (eqs. (1.1)-(1.3), L183-L220), together with exact hyperplane scaling
    and CME moment ODEs for conservative isomerization (Example 3.2, eqs. (3.5)-(3.8),
    L1196-L1270). -/
def StatementStochasticVsDeterministicBurstIdentifiability : Prop :=
  (burstMean 0 = 0 ∧
    ∀ t : ℝ, HasDerivAt burstMean (1 - burstMean t) t) ∧
  (∀ m : ℕ, 1 ≤ m →
    burstVariance m 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (burstVariance m)
      (-2 * burstVariance m t + burstMean t + (m : ℝ)) t)) ∧
  (∀ t : ℝ,
    burstVariance 1 t = burstMean t ∧
    burstVariance 4 t = (5 - 2 * Real.exp (-t) - 3 * Real.exp (-2 * t)) / 2) ∧
  (∀ m₁ m₂ : ℕ, ∀ t : ℝ, 0 < t →
    (burstVariance m₁ t = burstVariance m₂ t ↔ m₁ = m₂)) ∧
  (∀ x1 x2 N : ℝ, x1 + x2 = N →
    isomBimolRateFwd x1 x2 = (N - 1) * x1 ∧
    isomBimolRateRev x1 x2 = (N - 1) * x2) ∧
  (∀ N : ℝ,
    isomMean N 0 = N ∧
    isomVariance N 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (isomMean N) (N - 2 * isomMean N t) t) ∧
    (∀ t : ℝ, HasDerivAt (isomVariance N) (-4 * isomVariance N t + N) t))

/-- Statement 2: Arbitrary-dimension simplex inference and identifiability covering
    eqs. (2.2)-(2.3), (2.6), (3.2), (3.4) (repairing L815 `<`), Lemma 3.1 (L615-L645),
    Theorem 3.1 (L767-L845) with Example 3.1 (L697-L760), Lemma 3.2 (L887-L919), and
    Theorem 3.2 (L925-L968). -/
def StatementSimplexInferenceAndIdentifiability : Prop :=
  (∀ (d : ℕ) (x y : Fin d → ℕ),
    (0 < multiFallingFact x y ↔ ∀ i : Fin d, y i ≤ x i) ∧
    0 < multiFallingFact y y ∧
    (lexLt x y → (∃ i : Fin d, x i < y i) ∧ multiFallingFact x y = 0)) ∧
  (∀ (d N : ℕ) (c₁ c₂ : (Fin d → ℕ) → ℝ),
    (∀ x ∈ simplexFinset d N, massActionRate N c₁ x = massActionRate N c₂ x) →
    ∀ y ∈ simplexFinset d N, c₁ y = c₂ y) ∧
  (∀ (d N : ℕ) (lamStar : (Fin d → ℕ) → ℝ),
    (∀ x ∈ simplexFinset d N, massActionRate N (inferCoeff lamStar) x = lamStar x) ∧
    (∀ y ∈ simplexFinset d N,
      inferCoeff lamStar y =
        (lamStar y - ∑ w ∈ (simplexFinset d N).filter (fun w => lexLt w y),
          inferCoeff lamStar w * multiFallingFact y w) / multiFallingFact y y)) ∧
  (∀ (d N₁ N₂ : ℕ) (c₁ c₂ : (Fin d → ℕ) → ℝ), N₂ < N₁ →
    (∀ x ∈ simplexFinset d N₂, massActionRate N₁ c₁ x = massActionRate N₂ c₂ x) →
    ∀ y ∈ simplexFinset d N₂, c₂ y = c₁ y) ∧
  (∀ (d N N' : ℕ) (S : Set (Fin d → ℕ)) (c c' : (Fin d → ℕ) → ℝ),
    simplexSet d N ⊆ S →
    (∀ y ∈ simplexFinset d N, 0 ≤ c y) →
    (∀ y ∈ simplexFinset d N', 0 ≤ c' y) →
    (∀ y ∈ simplexFinset d N', 0 < c' y → ∃ w ∈ S, 0 < multiFallingFact w y) →
    (∀ x ∈ S, massActionRate N' c' x = massActionRate N c x) →
    ∀ y : Fin d → ℕ,
      (if l1Norm y ≤ N' then c' y else 0) = (if l1Norm y ≤ N then c y else 0)) ∧
  (∀ y ∈ simplexFinset 2 2, inferCoeff ex31Target y = ex31Expected y)

/-- Statement 3: Conservation-law hyperplane construction (Theorem 3.3, L1014-L1091),
    verbatim published erratum counterexample refuting Theorem 3.4 as stated (L1101-L1143)
    on `3 X_1 <-> 2 X_2` with `v = (2, 3)` and `N' = 7 > 6 = N`, and the repaired general
    Theorem 3.4 under the charged-state hypothesis. -/
def StatementConservationHyperplaneAndThm34Erratum : Prop :=
  (∀ (d N : ℕ) (v : Fin d → ℕ) (lam : (Fin d → ℕ) → ℝ),
    (∀ i : Fin d, 0 < v i) →
    (∀ x x' : Fin d → ℕ,
      x ∈ hyperplaneSet v N → x' ∈ hyperplaneSet v N → x ≠ x' →
      multiFallingFact x' x = 0) ∧
    (∀ x ∈ hyperplaneSet v N,
      massActionRate N (hyperplaneCoeff v N lam) x = lam x)) ∧
  ((2 : ℤ) * (-3) + 3 * 2 = 0 ∧
    vOrder v23 ![3, 0] = 6 ∧ vOrder v23 ![0, 2] = 6 ∧
    (∀ x : Fin 2 → ℕ, x ∈ hyperplaneSet v23 7 ↔ x = ![2, 1]) ∧
    multiFallingFact ![2, 1] ![3, 0] = 0 ∧
    multiFallingFact ![2, 1] ![0, 2] = 0 ∧
    (∀ (M : ℕ) (c' : (Fin 2 → ℕ) → ℝ),
      (∀ y ∈ simplexFinset 2 M, 0 ≤ c' y) →
      (∀ y ∈ simplexFinset 2 M, 0 < c' y → ∃ x ∈ hyperplaneSet v23 7, 0 < multiFallingFact x y) →
      (∀ x ∈ hyperplaneSet v23 7, massActionRate M c' x = 0) →
      ∀ y ∈ simplexFinset 2 M, c' y = 0) ∧
    (¬ ∃ u : Fin 2 → ℕ, vOrder v23 u = 7 - 6) ∧
    ¬ ((2 : ℕ) ∣ (9 - 6))) ∧
  (∀ (d N N' : ℕ) (v : Fin d → ℕ) (S : Set (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ),
    (∀ i : Fin d, 0 < v i) → N < N' → S ⊆ hyperplaneSet v N' →
    (∀ y, 0 ≤ c y) →
    (∀ y, N < vOrder v y → c y = 0) →
    (∃ x₀ ∈ S, ∃ y₀ ∈ simplexFinset d N, 0 < c y₀ ∧ 0 < multiFallingFact x₀ y₀) →
    ∃ c₁ c₂ : (Fin d → ℕ) → ℝ,
      c₁ ≠ c₂ ∧
      (∀ y, 0 ≤ c₁ y) ∧ (∀ y, 0 ≤ c₂ y) ∧
      (∀ y, N < vOrder v y → c₁ y = 0) ∧
      (∀ y, vOrder v y ≠ N' → c₂ y = 0) ∧
      (∀ y ∈ simplexFinset d N', 0 < c₁ y → ∃ x ∈ S, 0 < multiFallingFact x y) ∧
      (∀ y ∈ simplexFinset d N', 0 < c₂ y → ∃ x ∈ S, 0 < multiFallingFact x y) ∧
      (∀ x ∈ S, massActionRate N' c₁ x = massActionRate N c x) ∧
      (∀ x ∈ S, massActionRate N' c₂ x = massActionRate N c x))

/-- Statement 4: Polynomial interpolation on arbitrary state sets (Lemma 4.1, Examples 4.1-4.2,
    L1314-L1619), verbatim erratum refutation of L1398-L1400 (`D_2 = 0 != 2`) and Theorem 4.1
    condition (4.4) (`|z_i| <= D_i(lambda_z)` is neither sufficient nor necessary, L1408-L1440),
    and the exact repaired necessary-and-sufficient Theorem 4.1 characterization. -/
def StatementPolynomialInterpolationAndThm41Erratum : Prop :=
  (ex41MatZ2.det = -1 ∧
    ex41MatZ2.mulVec ![0, 0, 2] = ![20, 18, 18] ∧
    ex41MatZ3.det = 1 ∧
    ex41MatZ3.mulVec ![0, 3, 0] = ![33, 30, 33] ∧
    ex42MatSing.det = 0 ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      M.det ≠ 0 → ∃! c : Fin n → ℝ, M.mulVec c = b)) ∧
  (ex41ErrPoly.coeff 0 = 1 ∧ ex41ErrPoly.natTrailingDegree = 0 ∧
    ex41ErrPoly.natTrailingDegree ≠ 2) ∧
  ((∀ y, 0 ≤ err41CounterCoeff y) ∧
    (∀ x : Fin 1 → ℕ,
      massActionRate 2 err41CounterCoeff x = err41CounterPoly.eval ((x 0 : ℕ) : ℝ)) ∧
    Int.natAbs (-2 : ℤ) ≤ err41CounterPoly.natTrailingDegree ∧
    (0 < err41CounterCoeff ![1] ∧ ((![1] (0 : Fin 1) : ℕ) : ℤ) + (-2) < 0) ∧
    (∀ (M : ℕ) (c : (Fin 1 → ℕ) → ℝ),
      (∀ y ∈ simplexFinset 1 M, 0 ≤ c y) →
      (∀ y ∈ simplexFinset 1 M, 0 < c y → (0 : ℤ) ≤ (y 0 : ℤ) + (-2)) →
      massActionRate M c ![1] = 0 ∧
      massActionRate M c ![1] ≠ err41CounterPoly.eval ((![1] (0 : Fin 1) : ℕ) : ℝ)) ∧
    ((∀ x : ℕ, dimerPoly.eval (x : ℝ) = ((Nat.descFactorial x 2 : ℕ) : ℝ)) ∧
      dimerPoly.natTrailingDegree = 1 ∧
      dimerPoly.natTrailingDegree < Int.natAbs (-2 : ℤ))) ∧
  (∀ (d N : ℕ) (z : Fin d → ℤ) (c : (Fin d → ℕ) → ℝ),
    (∀ y ∈ simplexFinset d N, 0 ≤ c y) →
    ((∀ y ∈ simplexFinset d N, 0 < c y → ∀ i : Fin d, (0 : ℤ) ≤ (y i : ℤ) + z i) ↔
      (∀ x : Fin d → ℕ, (∃ i : Fin d, (x i : ℤ) + z i < 0) → massActionRate N c x = 0)))

/-- Statement 5: Verbatim erratum refutation of Definition 5.2 intensity distance `delta^I_U`
    (L1764-L1786, strictly positive self-distance and lower bound `>= 3` on Example 5.2),
    corrected pseudometric `delta^{I,corr}_U` with exact identifiability separation on `S_N`,
    Proposition 5.1 uniform-error bound (L1913-L1936), Example 5.1 exact value `81` (L1724-L1735),
    and holding-time vs. cumulative-time audit (L1680, L1711). -/
def StatementIntensityDistanceErratumAndConfidenceBound : Prop :=
  (∀ (d : ℕ) (U : Finset (Fin d → ℕ)) (Z : Finset (Fin d → ℤ))
      (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ),
    (∃ x ∈ U, ∃ z ∈ Z, 0 < lam z x) →
    0 < printedIntensityDist U Z Z lam lam) ∧
  (∀ (Z : Finset (Fin 2 → ℤ)) (lam : (Fin 2 → ℤ) → (Fin 2 → ℕ) → ℝ),
    ![(-1 : ℤ), 0] ∈ Z → lam ![(-1 : ℤ), 0] ![3, 0] = 3 →
    (3 : ℝ) ≤ printedIntensityDist (simplexFinset 2 3) Z Z lam lam) ∧
  (∀ (d : ℕ) (U : Finset (Fin d → ℕ)) (Z₁ Z₂ Z₃ : Finset (Fin d → ℤ))
      (lam₁ lam₂ lam₃ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ),
    0 ≤ correctedIntensityDist U Z₁ Z₂ lam₁ lam₂ ∧
    correctedIntensityDist U Z₁ Z₁ lam₁ lam₁ = 0 ∧
    correctedIntensityDist U Z₁ Z₂ lam₁ lam₂ = correctedIntensityDist U Z₂ Z₁ lam₂ lam₁ ∧
    ((∀ z ∉ Z₁, ∀ x ∈ U, lam₁ z x = 0) →
      (∀ z ∉ Z₂, ∀ x ∈ U, lam₂ z x = 0) →
      (∀ z ∉ Z₃, ∀ x ∈ U, lam₃ z x = 0) →
      correctedIntensityDist U Z₁ Z₃ lam₁ lam₃ ≤
        correctedIntensityDist U Z₁ Z₂ lam₁ lam₂ +
        correctedIntensityDist U Z₂ Z₃ lam₂ lam₃)) ∧
  (∀ (d N : ℕ) (Z₁ Z₂ : Finset (Fin d → ℤ))
      (c₁ c₂ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ),
    (correctedIntensityDist (simplexFinset d N) Z₁ Z₂
        (fun z => massActionRate N (c₁ z)) (fun z => massActionRate N (c₂ z)) = 0 ↔
      ∀ z ∈ Z₁ ∪ Z₂, ∀ y ∈ simplexFinset d N,
        (if z ∈ Z₁ then c₁ z y else 0) = (if z ∈ Z₂ then c₂ z y else 0))) ∧
  (∀ (d : ℕ) (U : Finset (Fin d → ℕ)) (Z₁ Z₂ : Finset (Fin d → ℤ))
      (lam₁ lam₂ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) (eps : ℝ),
    0 < eps →
    (∀ x ∈ U, ∀ z ∈ Z₁ ∪ Z₂,
      |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)| < eps) →
    correctedIntensityDist U Z₁ Z₂ lam₁ lam₂ < eps) ∧
  (ex51Rate 4 = 81 ∧
    ∀ tauPrev dt : ℝ, 0 < tauPrev → 0 < dt →
      dt < tauPrev + dt ∧ 1 / (tauPrev + dt) < 1 / dt)

theorem nonvacuous :
    ∃ m : ℕ, 1 ≤ m ∧ burstVariance m 0 = 0 ∧ ex51Rate 4 = 81 ∧
      vOrder v23 ![2, 1] = 7 := by
  refine ⟨4, by omega, ?_, ?_, ?_⟩
  · unfold burstVariance
    norm_num
  · unfold ex51Rate
    norm_num
  · unfold vOrder v23
    simp [Fin.sum_univ_two]

end BioProblems.StochasticCRNIdentifiability
