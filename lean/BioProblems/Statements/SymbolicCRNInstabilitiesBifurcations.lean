import Mathlib

/-!
# Symbolic Hunt of Instabilities and Bifurcations in Reaction Networks

Formal specification for Nicola Vassena (2025),
*Discrete and Continuous Dynamical Systems - B* 30(6):2183-2208
(DOI: `10.3934/dcdsb.2023190`, `arXiv:2303.03089`).

Encodes:
1. General Cauchy-Binet Child-Selection expansion of principal minors and fixed-sign
   characterization (Section 3-4.1: Definition 4.1 `L283-L287`, Remark 4.3 `L296`,
   Lemma 4.4 `L302-L306`, Theorem 4.5 `L309-L316`, Corollary 4.6 `L362-L370`).
2. Corrected `P_0^{(-)}` matrix characterization, general autocatalytic instability
   (Corollary 4.13 `L408-L410`), and a formal counterexample refuting the verbatim
   published biconditional in Corollary 4.7 (`L377-L382`, proof `L870-L875`) which
   omits `alpha_{J^(n)} = 0`.
3. General Michaelis-Menten realizability of any positive equilibrium flux and prescribed
   symbolic partial derivatives via real calculus `HasDerivAt` (Section 5: Eq. (5.1)
   `L474`, Theorem 5.1 `L479-L505`, Eq. (5.3)-(5.4) `L493-L501`).
4. Example I (3-species autocatalytic network, Section 6.1 `L510-L567`): full Cauchy-Binet
   characteristic polynomial, exact Hopf spectrum `+- i*sqrt(6), -3/2` at `r'_{1A} = 7/2`,
   formal refutation of the verbatim published L561 rate `f_0(x) = 96*x_A/(1+6*x_A)`
   (breaking equilibrium with drift `2/7 != 0`, breaking derivative `96/49 != 1`, and
   making the Jacobian strictly Hurwitz-stable), and verification of the Theorem 5.1
   corrected rate `f_0(x) = 196*x_A/(1+13*x_A)`.
5. Example II (5-species, 8-reaction network, Section 6.2 `L577-L760`): opposite-sign
   5-Child-Selections, exact saddle-node determinant `3/4 - (21/16)*r'_{7E}`, instability
   of `E_u = (1,1,1,1,1)` at `r'_{7E} = 1/2`, stable 4-Child-Selection `S[J^(4)]`
   containing unstable 3-Child-Selection `S[J^(3)]`, exact purely imaginary crossing of
   the Cauchy-Binet component `G[J^(4)](r'_{5D})` on `(1/2, 2)`, and exact `HasDerivAt`
   verification of both Michaelis-Menten realizations Eq. (6.7) `L654-L674` and Eq. (6.10)
   `L734-L754`.
-/

namespace BioProblems.SymbolicCRNInstabilitiesBifurcations

/-! ### General symbolic CRN and Child-Selection definitions (Sections 2-4) -/

/-- Symbolic `E x M` reactivity matrix `R` with entries `r'_{jm}` where `mask j m` holds
    (i.e. species `m` is a reactant of reaction `j`) and `0` otherwise (`L221-L226`). -/
def reactivityMatrix {M E : ℕ} (mask : Fin E → Fin M → Prop) [DecidableRel mask]
    (r' : Fin E → Fin M → ℝ) : Matrix (Fin E) (Fin M) ℝ :=
  Matrix.of (fun j m => if mask j m then r' j m else 0)

/-- Symbolic `M x M` Jacobian matrix `G(r') := S * R(r')` (`L228`). -/
def symbolicJacobian {M E : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
    (mask : Fin E → Fin M → Prop) [DecidableRel mask]
    (r' : Fin E → Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  S * reactivityMatrix mask r'

/-- Set of all valid `n`-Child-Selections `J : Fin n -> Fin E` on the ordered species subset
    `ι : Fin n -> Fin M`: injective maps such that `ι k` is a reactant of `J k` (`L252-L256`). -/
def childSelections {M E n : ℕ} (mask : Fin E → Fin M → Prop) [DecidableRel mask]
    (ι : Fin n → Fin M) : Finset (Fin n → Fin E) :=
  Finset.univ.filter (fun J => Function.Injective J ∧ ∀ k, mask (J k) (ι k))

/-- Behavior coefficient `alpha_{J^(n)} := det S[J^(n)]` (`L267-L269`). -/
def behaviorCoeff {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
    (ι : Fin n → Fin M) (J : Fin n → Fin E) : ℝ :=
  (S.submatrix ι J).det

/-- Cauchy-Binet component `G[J^(n)] := S[J^(n)] * R[J^(n)]` (`L283-L287`). -/
def cbComponent {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
    (r' : Fin E → Fin M → ℝ) (ι : Fin n → Fin M) (J : Fin n → Fin E) :
    Matrix (Fin n) (Fin n) ℝ :=
  S.submatrix ι J * Matrix.diagonal (fun k => r' (J k) (ι k))

/-- A symbolic expression `P(r')` is of fixed sign on positive symbols `r' > 0` if it is
    identically zero, always strictly positive, or always strictly negative (`L320-L322`). -/
def IsFixedSign {M E : ℕ} (P : (Fin E → Fin M → ℝ) → ℝ) : Prop :=
  (∀ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) → P r' = 0) ∨
  (∀ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) → 0 < P r') ∨
  (∀ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) → P r' < 0)

/-- An `M x M` real matrix `A` is a `P_0^{(-)}` matrix if every principal minor of order `n`
    satisfies `(-1)^n * det(A_{ι, ι}) >= 0` (`L373`, i.e., `-A` is a `P_0` matrix). -/
def IsP0Minus {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ (n : ℕ) (ι : Fin n → Fin M), Function.Injective ι →
    0 ≤ (-1 : ℝ) ^ n * (A.submatrix ι ι).det

/-! ### Counterexample network for Corollary 4.7 erratum (`L377-L382`, `L870-L875`) -/

/-- Stoichiometric matrix of the consistent 2-species, 6-reaction open reversible network:
    `1: A -> B`, `2: B -> A`, `3: A -> 0`, `4: B -> 0`, `5: 0 -> A`, `6: 0 -> B`. -/
def revNetS : Matrix (Fin 2) (Fin 6) ℝ :=
  !![-1,  1, -1,  0, 1, 0;
      1, -1,  0, -1, 0, 1]

/-- Reactant mask for `revNetS`: `A` is reactant of `0, 2`; `B` is reactant of `1, 3`;
    reactions `4, 5` are inflows with no reactants. -/
def revNetMask (j : Fin 6) (m : Fin 2) : Prop :=
  (j = 0 ∧ m = 0) ∨ (j = 1 ∧ m = 1) ∨ (j = 2 ∧ m = 0) ∨ (j = 3 ∧ m = 1)

instance : DecidableRel revNetMask := fun j m => by
  unfold revNetMask; infer_instance

/-! ### General Michaelis-Menten rate function (Section 5, Eq. (5.1) `L474`) -/

/-- Michaelis-Menten rate function `f_j(x) = a_j * prod_m (x_m / (1 + b^j_m * x_m))^(s^j_m)` (`L474`). -/
noncomputable def mmRate {M : ℕ} (s : Fin M → ℕ) (a : ℝ) (b : Fin M → ℝ) (x : Fin M → ℝ) : ℝ :=
  a * ∏ m : Fin M, (x m / (1 + b m * x m)) ^ s m

/-! ### Example I (Section 6.1, `L510-L567`) -/

/-- Stoichiometric matrix `S` of Example I (`L513-L518`): columns `(1, 2, 3, 0, F_B)`
    and rows `(A, B, C)`. -/
def ex1S : Matrix (Fin 3) (Fin 5) ℝ :=
  !![ 1,  1,  0, -1, 0;
     -2, -1,  1,  0, 1;
      0,  1, -1,  0, 0]

/-- Reactivity matrix `R` of Example I (`L539-L545`). -/
def ex1R (r0A r1A r1B r2B r3C : ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  !![r1A, r1B,   0;
       0, r2B,   0;
       0,   0, r3C;
     r0A,   0,   0;
       0,   0,   0]

/-- Symbolic Jacobian `G_1(r')` of Example I (`L540-L545`). -/
def ex1G (r0A r1A r1B r2B r3C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-r0A + r1A, r1B + r2B,    0;
      -2 * r1A, -2 * r1B - r2B, r3C;
             0,            r2B, -r3C]

/-- Printed Michaelis-Menten rates in Example I Eq. `\eqref{rf}` (`L555-L564`). -/
noncomputable def ex1F1 (xA xB : ℝ) : ℝ :=
  2744 * xA * xB ^ 2 / ((1 + xA) * (1 + 13 * xB) ^ 2)

noncomputable def ex1F2 (xB : ℝ) : ℝ := 49 * xB / (1 + 6 * xB)

noncomputable def ex1F3 (xC : ℝ) : ℝ := 49 * xC / (1 + 6 * xC)

/-- Verbatim printed `f_0(x) = 96 * x_A / (1 + 6 * x_A)` in L561 (published erratum). -/
noncomputable def ex1F0Printed (xA : ℝ) : ℝ := 96 * xA / (1 + 6 * xA)

/-- Theorem 5.1 corrected `f_0(x) = 196 * x_A / (1 + 13 * x_A)` for `rbar_0 = 14, rbar'_{0A} = 1`. -/
noncomputable def ex1F0Corrected (xA : ℝ) : ℝ := 196 * xA / (1 + 13 * xA)

/-! ### Example II (Section 6.2, `L577-L760`) -/

/-- Stoichiometric matrix `S` of Example II (`L581-L598`): rows `(A, B, C, D, E)`,
    columns `(1, 2, 3, 4, 5, 6, 7, F_D)`. -/
def ex2S : Matrix (Fin 5) (Fin 8) ℝ :=
  !![-1,  0,  1,  0,  0,  0,  0, 0;
      1, -1,  0,  0,  2,  0,  0, 0;
      1,  1, -1, -1,  0,  0,  0, 0;
      0,  0, -1,  0, -1, -1,  0, 1;
      0,  0,  0,  1,  0,  1, -1, 0]

/-- Reactivity matrix `R` of Example II (`L610-L618`). -/
def ex2R (r1A r2B r3C r3D r4C r5D r6D r6E r7E : ℝ) : Matrix (Fin 8) (Fin 5) ℝ :=
  !![r1A,   0,   0,   0,   0;
       0, r2B,   0,   0,   0;
       0,   0, r3C, r3D,   0;
       0,   0, r4C,   0,   0;
       0,   0,   0, r5D,   0;
       0,   0,   0, r6D, r6E;
       0,   0,   0,   0, r7E;
       0,   0,   0,   0,   0]

/-- Symbolic Jacobian `G_2(r')` of Example II Eq. `\eqref{symjex2}` (`L610-L618`). -/
def ex2G (r1A r2B r3C r3D r4C r5D r6D r6E r7E : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-r1A,    0,        r3C,             r3D,         0;
      r1A, -r2B,          0,         2 * r5D,         0;
      r1A,  r2B, -r3C - r4C,            -r3D,         0;
        0,    0,       -r3C, -r3D - r5D - r6D,     -r6E;
        0,    0,        r4C,             r6D, r6E - r7E]

/-- Example II 4-Child-Selection integer matrix `S[J^(4)]` for `J^(4)(A,B,C,D) = (1,2,3,5)` (`L688-L695`). -/
def ex2SJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1,  0,  1,  0;
      1, -1,  0,  2;
      1,  1, -1,  0;
      0,  0, -1, -1]

/-- Example II 3-Child-Selection integer matrix `S[J^(3)]` for `J^(3)(A,B,C) = (1,2,3)` (`L700-L705`). -/
def ex2SJ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,  0,  1;
      1, -1,  0;
      1,  1, -1]

/-- Example II Cauchy-Binet component `G[J^(4)](r'_{5D})` with `r'_{1A}=r'_{2B}=r'_{3C}=2` (`L711-L720`). -/
def ex2GJ4 (r5D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2,  0,  2,       0;
      2, -2,  0, 2 * r5D;
      2,  2, -2,       0;
      0,  0, -2,    -r5D]

/-- Equilibrium flux vector `rbar = (2, 4, 2, 4, 1, 2, 6, 5)` of Example II (`L653`, `L733`). -/
def ex2Flux : Fin 8 → ℝ := ![2, 4, 2, 4, 1, 2, 6, 5]

/-! ### Five Substantive Formal Statements -/

/-- Statement 1: General Cauchy-Binet Child-Selection expansion of every principal minor
    (Remark 4.3 `L296`, Lemma 4.4 `L302-L306`) and exact necessary-and-sufficient fixed-sign
    criterion in terms of behavior coefficients (Corollary 4.6 `L362-L370`). -/
def StatementCauchyBinetAndFixedSign : Prop :=
  (∀ {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
      (mask : Fin E → Fin M → Prop) [DecidableRel mask]
      (r' : Fin E → Fin M → ℝ) (ι : Fin n → Fin M),
    ((symbolicJacobian S mask r').submatrix ι ι).det =
      ∑ J ∈ childSelections mask ι, (cbComponent S r' ι J).det ∧
    (∀ J ∈ childSelections mask ι,
      (cbComponent S r' ι J).det = behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k))) ∧
  (∀ {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
      (mask : Fin E → Fin M → Prop) [DecidableRel mask]
      (ι : Fin n → Fin M), Function.Injective ι →
    (IsFixedSign (fun r' => ((symbolicJacobian S mask r').submatrix ι ι).det) ↔
      ∀ J₁ ∈ childSelections mask ι, ∀ J₂ ∈ childSelections mask ι,
        0 ≤ behaviorCoeff S ι J₁ * behaviorCoeff S ι J₂))

/-- Statement 2: Corrected general `P_0^{(-)}` characterization allowing `alpha_{J^(n)} = 0`,
    general autocatalytic instability (Corollary 4.13 `L408-L410`: positive trace and
    existence of an eigenvalue with strictly positive real part), and formal counterexample
    refuting the verbatim published biconditional of Corollary 4.7 (`L377-L382`, `L870-L875`). -/
def StatementP0MinusCharacterizationAndErratum : Prop :=
  (∀ {M E : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
      (mask : Fin E → Fin M → Prop) [DecidableRel mask],
    ((∀ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) →
        IsP0Minus (symbolicJacobian S mask r')) ↔
      (∀ (n : ℕ) (ι : Fin n → Fin M), Function.Injective ι →
        ∀ J ∈ childSelections mask ι, 0 ≤ (-1 : ℝ) ^ n * behaviorCoeff S ι J))) ∧
  (∀ {M E : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
      (mask : Fin E → Fin M → Prop) [DecidableRel mask]
      (j₀ : Fin E) (m₀ : Fin M),
    mask j₀ m₀ → 0 < S m₀ j₀ →
    ∃ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) ∧
      0 < (symbolicJacobian S mask r') m₀ m₀ ∧
      0 < (symbolicJacobian S mask r').trace ∧
      ∃ z : ℂ, Polynomial.aeval z (symbolicJacobian S mask r').charpoly = 0 ∧ 0 < z.re) ∧
  (revNetS.mulVec ![1, 1, 1, 1, 1, 1] = 0 ∧
    (∀ r' : Fin 6 → Fin 2 → ℝ, (∀ j m, 0 < r' j m) →
      IsP0Minus (symbolicJacobian revNetS revNetMask r') ∧
      0 < (symbolicJacobian revNetS revNetMask r').det) ∧
    (∃ J : Fin 2 → Fin 6,
      J ∈ childSelections revNetMask id ∧
      behaviorCoeff revNetS id J = 0 ∧
      behaviorCoeff revNetS id J ≠ (-1 : ℝ) ^ 2))

/-- Statement 3: General Michaelis-Menten realizability (Section 5, Theorem 5.1 `L479-L505`,
    Eq. (5.1)-(5.4) `L474-L501`): for any positive concentration `xbar`, equilibrium flux
    `rbar` (`S *ᵥ rbar = 0`), and prescribed partial derivatives `rbar'`, there exist
    `K > 0`, `a_j > 0`, and `b^j_m >= 0` (`> 0` on reactants) realizing `f_j(xbar) = K * rbar_j`,
    exact partial derivatives `rbar'_{jm}` (and `0` on non-reactants) via `HasDerivAt`, and
    preserving equilibrium `S *ᵥ f(xbar) = 0`. -/
def StatementMichaelisMentenRealizability : Prop :=
  ∀ {M E : ℕ} (S : Matrix (Fin M) (Fin E) ℝ) (s : Fin E → Fin M → ℕ)
    (xbar : Fin M → ℝ) (rbar : Fin E → ℝ) (rbar' : Fin E → Fin M → ℝ),
    (∀ m, 0 < xbar m) → (∀ j, 0 < rbar j) → (∀ j m, 0 < rbar' j m) →
    S.mulVec rbar = 0 →
    ∃ (K : ℝ) (a : Fin E → ℝ) (b : Fin E → Fin M → ℝ),
      0 < K ∧ (∀ j, 0 < a j) ∧ (∀ j m, 0 ≤ b j m) ∧
      (∀ j m, 0 < s j m → 0 < b j m) ∧
      (∀ j, mmRate (s j) (a j) (b j) xbar = K * rbar j) ∧
      (∀ j m, HasDerivAt (fun t => mmRate (s j) (a j) (b j) (Function.update xbar m t))
        (if s j m = 0 then 0 else rbar' j m) (xbar m)) ∧
      S.mulVec (fun j => mmRate (s j) (a j) (b j) xbar) = 0

/-- Statement 4: Example I (Section 6.1, `L510-L567`): exact Cauchy-Binet determinant and
    characteristic polynomial, exact Hopf spectrum `+- i*sqrt(6), -3/2` at `r'_{1A} = 7/2`,
    stability at `r'_{1A} = 1`, formal refutation of the verbatim L561 printed rate
    `f_0(x) = 96*x_A/(1+6*x_A)` (nonzero drift `2/7`, wrong derivative `96/49`, strictly
    Hurwitz-stable Jacobian with no purely imaginary eigenvalues), and verification of the
    Theorem 5.1 corrected rate `f_0(x) = 196*x_A/(1+13*x_A)`. -/
def StatementExampleOneHopfAndPrintedF0Erratum : Prop :=
  (∀ r0A r1A r1B r2B r3C : ℝ,
    ex1S * ex1R r0A r1A r1B r2B r3C = ex1G r0A r1A r1B r2B r3C ∧
    (ex1G r0A r1A r1B r2B r3C).det = -2 * r1A * r2B * r3C - 2 * r0A * r1B * r3C) ∧
  ((ex1S.submatrix id ![0, 1, 2]).det = -2 ∧
   (ex1S.submatrix id ![3, 1, 2]).det = 0 ∧
   (ex1S.submatrix id ![3, 0, 2]).det = -2) ∧
  (∀ z : ℂ,
    ((z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (ex1G 1 1 1 1 1).map (algebraMap ℝ ℂ)).det = 0 → z.re < 0) ∧
    ((z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (ex1G 1 (7 / 2) 1 1 1).map (algebraMap ℝ ℂ)).det =
      (z + (3 / 2 : ℂ)) * (z ^ 2 + 6))) ∧
  ((∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ((ex1G 1 (7 / 2) 1 1 1).map (algebraMap ℝ ℂ)).mulVec v =
        (Complex.I * (Real.sqrt 6 : ℂ)) • v) ∧
   (∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ((ex1G 1 (7 / 2) 1 1 1).map (algebraMap ℝ ℂ)).mulVec v = (-(3 / 2 : ℂ)) • v)) ∧
  (ex1F1 1 1 = 7 ∧ HasDerivAt (fun t => ex1F1 t 1) (7 / 2) 1 ∧
   HasDerivAt (fun t => ex1F1 1 t) 1 1 ∧
   ex1F2 1 = 7 ∧ HasDerivAt ex1F2 1 1 ∧
   ex1F3 1 = 7 ∧ HasDerivAt ex1F3 1 1 ∧
   ex1F0Printed 1 = 96 / 7 ∧ ex1F0Printed 1 ≠ 14 ∧
   (-ex1F0Printed 1 + ex1F1 1 1 + ex1F2 1 = 2 / 7) ∧
   HasDerivAt ex1F0Printed (96 / 49) 1 ∧
   (∀ z : ℂ,
     (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
       (ex1G (96 / 49) (7 / 2) 1 1 1).map (algebraMap ℝ ℂ)).det = 0 → z.re < 0) ∧
   ex1F0Corrected 1 = 14 ∧ HasDerivAt ex1F0Corrected 1 1 ∧
   ex1S.mulVec ![ex1F1 1 1, ex1F2 1, ex1F3 1, ex1F0Corrected 1, 14] = 0)

/-- Statement 5: Example II (Section 6.2, `L577-L760`): 5-species symbolic Jacobian and
    equilibrium flux, opposite-sign 5-Child-Selections (`det = -1` vs `+1`), exact
    saddle-node determinant `3/4 - (21/16)*r'_{7E}` with instability of `E_u = (1,1,1,1,1)`
    at `r'_{7E} = 1/2` (positive real eigenvalue in `(0, 1)`), stable 4-Child-Selection
    `S[J^(4)]` containing unstable 3-Child-Selection `S[J^(3)]`, exact purely imaginary
    eigenvalue crossing of `G[J^(4)](r'_{5D})` on `(1/2, 2)`, and exact `HasDerivAt`
    verification of both Michaelis-Menten realizations Eq. (6.7) and Eq. (6.10). -/
def StatementExampleTwoMultistationarityAndHopfCores : Prop :=
  (∀ r1A r2B r3C r3D r4C r5D r6D r6E r7E : ℝ,
    ex2S * ex2R r1A r2B r3C r3D r4C r5D r6D r6E r7E =
      ex2G r1A r2B r3C r3D r4C r5D r6D r6E r7E) ∧
  (ex2S.mulVec ex2Flux = 0 ∧
   (ex2S.submatrix id ![0, 1, 2, 4, 6]).det = -1 ∧
   (ex2S.submatrix id ![0, 1, 2, 4, 5]).det = 1) ∧
  ((∀ r7E : ℝ, (ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 r7E).det = 3 / 4 - 21 / 16 * r7E) ∧
   (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
     (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
       ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 (1 / 2)).det = 0)) ∧
  ((∀ z : ℂ,
     (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ex2SJ4.map (algebraMap ℝ ℂ)).det = 0 →
       z.re < 0) ∧
   (ex2SJ3.det = 1 ∧
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - ex2SJ3).det = 0) ∧
   (∀ r5D : ℝ, (ex2GJ4 r5D).det = 8 * r5D) ∧
   (∃ r5D : ℝ, 1 / 2 < r5D ∧ r5D < 2 ∧ ∃ omega : ℝ, 0 < omega ∧
     (((Complex.I * (omega : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
       (ex2GJ4 r5D).map (algebraMap ℝ ℂ)).det = 0))) ∧
  ((HasDerivAt (fun x : ℝ => 4 * x / (1 + x)) 1 1 ∧
    HasDerivAt (fun x : ℝ => 16 * x / (1 + 3 * x)) 1 1 ∧
    HasDerivAt (fun x : ℝ => 8 * (x / (1 + x)) * (1 / (1 + 1))) 1 1 ∧
    HasDerivAt (fun x : ℝ => 64 * x / (1 + 15 * x)) (1 / 4) 1 ∧
    HasDerivAt (fun x : ℝ => 32 * (x / (1 + 7 * x)) * (1 / (1 + 1))) (1 / 4) 1 ∧
    HasDerivAt (fun x : ℝ => 32 * (1 / (1 + 7 * 1)) * (x / (1 + x))) 1 1 ∧
    HasDerivAt (fun x : ℝ => 72 * x / (1 + 11 * x)) (1 / 2) 1) ∧
   (HasDerivAt (fun x : ℝ => 2 * x) 2 1 ∧
    HasDerivAt (fun x : ℝ => 8 * x / (1 + x)) 2 1 ∧
    HasDerivAt (fun x : ℝ => 8 * x * 1 / (1 + 3 * 1)) 2 1 ∧
    HasDerivAt (fun x : ℝ => 8 * 1 * x / (1 + 3 * x)) (1 / 2) 1 ∧
    HasDerivAt (fun x : ℝ => 2 * x / (1 + x)) (1 / 2) 1 ∧
    HasDerivAt (fun x : ℝ => 512 * (x / (1 + 63 * x)) * (1 / (1 + 3 * 1))) (1 / 32) 1 ∧
    HasDerivAt (fun x : ℝ => 512 * (1 / (1 + 63 * 1)) * (x / (1 + 3 * x))) (1 / 2) 1))

theorem nonvacuous :
    ∃ r1A r7E : ℝ, 0 < r1A ∧ 0 < r7E ∧
      (ex1G 1 r1A 1 1 1).det = -9 ∧
      (ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 r7E).det = 0 := by
  refine ⟨7 / 2, 4 / 7, by norm_num, by norm_num, ?_, ?_⟩
  · unfold ex1G
    simp [Matrix.det_fin_three]
    norm_num
  · let M := ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 (4 / 7)
    let v : Fin 5 → ℝ := ![-3, -1, -4, 1, 7 / 4]
    have hmv : M.mulVec v = 0 := by
      ext i
      fin_cases i <;>
      · simp [M, v, ex2G, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        norm_num
    have hdetv : M.det • v = 0 := by
      calc M.det • v = (M.det • (1 : Matrix (Fin 5) (Fin 5) ℝ)).mulVec v := by
            simp [Matrix.smul_mulVec]
        _ = (M.adjugate * M).mulVec v := by rw [Matrix.adjugate_mul]
        _ = M.adjugate.mulVec (M.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    have h3 := congrFun hdetv 3
    simpa [M, v] using h3

end BioProblems.SymbolicCRNInstabilitiesBifurcations
