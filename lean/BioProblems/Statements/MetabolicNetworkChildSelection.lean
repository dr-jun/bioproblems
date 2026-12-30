import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Good and Bad Children in Metabolic Networks

Formal specification for Nicola Vassena (2020), *Good and bad children in metabolic networks*,
Mathematical Biosciences and Engineering 17(6):7621-7644 (DOI:10.3934/mbe.2020388),
arXiv:1905.12272 (`goodandbadv3.tex`).

Encodes:
1. Proposition 2.1 (Cauchy-Binet Child Selection expansion of `det(S * R)`, L392-L406, L824-L842)
   together with Michaelis-Menten equilibrium-flux / slope independence vs Mass Action coupling
   (L266-L295);
2. Theorem 3.1 (signed minor identity `(-1)^M * det(S^J) = 1 + G - B` and trichotomy, L500-L538,
   L846-L873), completion-cycle parity characterizations (L673, L676-L678), and labeling invariance
   (Remark 4.4, L680-L682);
3. Corollary 4.2(1)-(5) in full arbitrary dimension (L686-L699, L886-L901), Examples 1 & 2
   (L437-L479), and formal audit + counterexample + correction of the verbatim published erratum
   at L899 (swapped `G, B` bounds and sign-flipped `1 - G + B >= 0` vs true `1 + G - B >= 0`);
4. Lemma 8.1 (`propSNB`, L927-L934) and Theorem 5.1 (Change of Stability for distance-1
   good/bad Child Selections, L710-L720, L905-L954), with rigorous quantitative `O(eps)`
   remainder bound (refining L951's loose `+ eps`) and constructive sign reversal & zero crossing;
5. Section 6 case study of the central carbon metabolism of *Escherichia coli* (Figure 3,
   L734-L785): exact 8-metabolite, 9-reaction TCA vs Glyoxylate subnetwork with complete
   classification of Child Selections, completion-cycle counts, exact closed-form Jacobian
   determinant `det(G) = (r19_ICT - r26_ICT) * prod_{m != ICT} r_{J1(m), m}`, and block-diagonal
   pathway decoupling.
-/

namespace BioProblems.MetabolicNetworkChildSelection

/-- Mass-action monomolecular rate `r_1(x) = k * x` (L272). -/
def massActionRate (k x : ℝ) : ℝ := k * x

/-- Michaelis-Menten monomolecular rate `r_1(x) = k * x / (1 + a * x)` (L284). -/
noncomputable def michaelisMentenRate (k a x : ℝ) : ℝ := k * x / (1 + a * x)

/-- Michaelis-Menten derivative `r_{1m}(x) = k / (1 + a * x)^2` (L288). -/
noncomputable def michaelisMentenDeriv (k a x : ℝ) : ℝ := k / (1 + a * x) ^ 2

/-- Definition 1 (L365-L368): A Child Selection is an injective map `J : Fin M → Fin N`
    assigning to each metabolite `m` an outgoing reaction `J m` (so `S m (J m) < 0`). -/
def IsChildSelection {M N : ℕ} (S : Matrix (Fin M) (Fin N) ℝ) (J : Fin M → Fin N) : Prop :=
  Function.Injective J ∧ ∀ m, S m (J m) < 0

/-- Finset of all Child Selections of stoichiometric matrix `S`. -/
noncomputable def childSelectionSet {M N : ℕ} (S : Matrix (Fin M) (Fin N) ℝ) :
    Finset (Fin M → Fin N) := by
  classical exact Finset.univ.filter (IsChildSelection S)

/-- Reshuffled `M × M` stoichiometric minor `S^J` whose `m`-th column is column `J m` of `S`
    (Proposition 2.1, L397). -/
def reshuffledMinor {M N : ℕ} {R : Type*} (S : Matrix (Fin M) (Fin N) R) (J : Fin M → Fin N) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i m => S i (J m)

/-- Structural sparsity condition of the `N × M` reactivity matrix `R` (L338-L344):
    `R j m = 0` whenever metabolite `m` is not an input of reaction `j`. -/
def IsReactivityMatrix {M N : ℕ} (S : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ) :
    Prop :=
  ∀ j m, ¬ (S m j < 0) → R j m = 0

/-- Strictly positive reactivity matrix: zero on non-inputs and strictly positive on all inputs
    (L240-L243, L338-L344). -/
def IsStrictReactivityMatrix {M N : ℕ} (S : Matrix (Fin M) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  IsReactivityMatrix S R ∧ ∀ j m, S m j < 0 → 0 < R j m

/-- Unit stoichiometric entries `A i j ∈ {-1, 0, 1}` with negative diagonal `A m m = -1`
    (Section 3, L497). -/
def IsUnitChildMatrix {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) : Prop :=
  (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧ ∀ m, A m m = -1

/-- Off-diagonal product `∏_{m : π(m) ≠ m} A_{π(m), m}` in the Leibniz expansion (L520, L524). -/
def offDiagProd {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) (π : Equiv.Perm (Fin M)) : ℤ :=
  ∏ m ∈ π.support, A (π m) m

/-- Number `ϑ(π)` of disjoint nontrivial permutation cycles of `π` (L514). -/
noncomputable def numCycles {M : ℕ} (π : Equiv.Perm (Fin M)) : ℕ :=
  π.cycleFactorsFinset.card

/-- Definition 2 (L517-L521): `π ≠ 1` is a good-completion if `offDiagProd A π = (-1)^ϑ(π)`. -/
def isGoodCompletion {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) (π : Equiv.Perm (Fin M)) : Prop :=
  π ≠ 1 ∧ offDiagProd A π = (-1 : ℤ) ^ numCycles π

/-- Definition 2 (L522-L525): `π ≠ 1` is a bad-completion if
    `offDiagProd A π = (-1)^(ϑ(π) - 1) = -((-1)^ϑ(π))`. -/
def isBadCompletion {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) (π : Equiv.Perm (Fin M)) : Prop :=
  π ≠ 1 ∧ offDiagProd A π = -((-1 : ℤ) ^ numCycles π)

/-- Count `G` of good-completions of `A` (Theorem 3.1, L532). -/
noncomputable def goodCount {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) : ℕ := by
  classical exact (Finset.univ.filter (isGoodCompletion A)).card

/-- Count `B` of bad-completions of `A` (Theorem 3.1, L532). -/
noncomputable def badCount {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) : ℕ := by
  classical exact (Finset.univ.filter (isBadCompletion A)).card

/-- Column `m` represents a monomolecular reaction `m → m'` or outflow `m → ∅`:
    `-1` on the diagonal, at most one `+1` off-diagonal entry, and `0` elsewhere (L190-L202). -/
def IsMonoOrOutflowCol {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) (m : Fin M) : Prop :=
  A m m = -1 ∧
  (∀ i, i ≠ m → A i m = 0 ∨ A i m = 1) ∧
  (∀ i j, i ≠ m → j ≠ m → A i m = 1 → A j m = 1 → i = j)

/-- Column `mA` represents a single synthesis bimolecular reaction `mA + mB → mC`
    with mother `mA` (Corollary 4.2(5), eq. (19), L694-L696). -/
def IsSynthesisCol {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ) (mA mB mC : Fin M) : Prop :=
  mA ≠ mB ∧ mA ≠ mC ∧ mB ≠ mC ∧
  A mA mA = -1 ∧ A mB mA = -1 ∧ A mC mA = 1 ∧
  ∀ i, i ≠ mA → i ≠ mB → i ≠ mC → A i mA = 0

/-- Example 1 (L437-L448): minimal 3-metabolite bad Child Selection (`det = +1`, `G = 0`, `B = 2`). -/
def example1Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 =>  0 | 0, 2 =>  1
    | 1, 0 =>  1 | 1, 1 => -1 | 1, 2 =>  0
    | 2, 0 =>  1 | 2, 1 =>  1 | 2, 2 => -1
    | _, _ =>  0

/-- Example 2 (L468-L479): minimal 3-metabolite good Child Selection (`det = -2`, `G = 1`, `B = 0`). -/
def example2Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 =>  1 | 0, 2 =>  0
    | 1, 0 => -1 | 1, 1 => -1 | 1, 2 =>  0
    | 2, 0 =>  1 | 2, 1 =>  0 | 2, 2 => -1
    | _, _ =>  0

/-- Counterexample matrix with two intersecting good 2-cycles (`det = -3`, `G = 2`, `B = 0`):
    well-behaves (`1 + G - B = 3 > 0`) while the printed L899 expression `1 - G + B = -1 < 0`
    falsely turns negative. -/
def twoGoodCyclesMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 =>  1 | 0, 2 =>  1
    | 1, 0 => -1 | 1, 1 => -1 | 1, 2 =>  0
    | 2, 0 => -1 | 2, 1 =>  0 | 2, 2 => -1
    | _, _ =>  0

/-- Hamming distance `d(J1, J2)` on Child Selections (Definition 5, L905-L907). -/
def csDist {M N : ℕ} (J1 J2 : Fin M → Fin N) : ℕ :=
  (Finset.univ.filter fun m => J1 m ≠ J2 m).card

/-- Canonical 3-parameter reactivity family `R(u, v, eps)` isolating a distance-1 pair
    `(J1, J2)` differing at metabolite `mb` (Theorem 5.1 proof construction, L938-L953). -/
noncomputable def canonicalReactivity {M N : ℕ}
    (S : Matrix (Fin M) (Fin N) ℝ) (J1 J2 : Fin M → Fin N) (mb : Fin M)
    (u v eps : ℝ) : Matrix (Fin N) (Fin M) ℝ := by
  classical
  exact Matrix.of fun j m =>
    if S m j < 0 then
      if m = mb then
        if j = J1 mb then u else if j = J2 mb then v else eps
      else
        if j = J1 m then 1 else eps
    else 0

/-- Exact `8 × 9` integer stoichiometric matrix of the *E. coli* TCA-Glyoxylate subnetwork
    (Section 6, Figure 3 `twonet`, L758-L780).
    Rows (`Fin 8`): 0=OAA, 1=CIT, 2=ICT, 3=Glyoxylate, 4=SUC, 5=FUM, 6=MAL, 7=AcCoA.
    Cols (`Fin 9`): 0=r17 (OAA+AcCoA→CIT), 1=r18 (CIT→ICT), 2=r19 (ICT→out [TCA]),
    3=r26 (ICT→Glyox+SUC [Glyoxylate]), 4=r27 (Glyox+AcCoA→MAL), 5=r21 (SUC→FUM),
    6=r22 (FUM→MAL), 7=r23 (MAL→OAA), 8=dd8 (AcCoA→out). -/
def ecoliStoichInt : Matrix (Fin 8) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 7 =>  1
    | 1, 0 =>  1 | 1, 1 => -1
    | 2, 1 =>  1 | 2, 2 => -1 | 2, 3 => -1
    | 3, 3 =>  1 | 3, 4 => -1
    | 4, 3 =>  1 | 4, 5 => -1
    | 5, 5 =>  1 | 5, 6 => -1
    | 6, 4 =>  1 | 6, 6 =>  1 | 6, 7 => -1
    | 7, 0 => -1 | 7, 4 => -1 | 7, 8 => -1
    | _, _ =>  0

/-- Real-valued stoichiometric matrix of the *E. coli* TCA-Glyoxylate subnetwork. -/
def ecoliStoich : Matrix (Fin 8) (Fin 9) ℝ :=
  ecoliStoichInt.map (Int.cast : ℤ → ℝ)

/-- *E. coli* TCA Child Selection `J1` with `J1(ICT) = r19` (col 2) (L763). -/
def ecoliJ1 : Fin 8 → Fin 9
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩

/-- *E. coli* Glyoxylate Child Selection `J2` with `J2(ICT) = r26` (col 3) (L763). -/
def ecoliJ2 : Fin 8 → Fin 9
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩

/-- Statement 1 (Proposition 2.1, L392-L406, L824-L842; Kinetic Decoupling, L266-L295):
    (a) Exact Cauchy-Binet Child Selection expansion of `det(S * R)` for arbitrary `M × N`
        stoichiometric matrix `S` and reactivity matrix `R`, and degeneracy `det(S * R) = 0`
        whenever `N < M`;
    (b) Mass action fixes `r'(x) = r(x)/x` rigidly, whereas Michaelis-Menten kinetics satisfies
        `HasDerivAt (r_MM k a) (k / (1 + a*x)^2) x`, `r'/r = 1 / ((1 + a*x)*x)`, and realizes
        every prescribed equilibrium flux `v > 0` and slope `d ∈ (0, v / xbar)` independently. -/
def StatementCauchyBinetChildSelection : Prop :=
  (∀ (M N : ℕ) (S : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ),
    IsReactivityMatrix S R →
    (S * R).det =
      ∑ J ∈ childSelectionSet S, (reshuffledMinor S J).det * ∏ m : Fin M, R (J m) m) ∧
  (∀ (M N : ℕ) (S : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ),
    N < M → IsReactivityMatrix S R → (S * R).det = 0) ∧
  (∀ k x : ℝ, 0 < x → HasDerivAt (massActionRate k) k x ∧ k = massActionRate k x / x) ∧
  (∀ k a x : ℝ, 0 < k → 0 < a → 0 < x →
    HasDerivAt (michaelisMentenRate k a) (michaelisMentenDeriv k a x) x ∧
    michaelisMentenDeriv k a x / michaelisMentenRate k a x = 1 / ((1 + a * x) * x)) ∧
  (∀ xbar v d : ℝ, 0 < xbar → 0 < v → 0 < d → d < v / xbar →
    ∃ k a : ℝ, 0 < k ∧ 0 < a ∧
      michaelisMentenRate k a xbar = v ∧ michaelisMentenDeriv k a xbar = d)

/-- Statement 2 (Theorem 3.1, L500-L538, L846-L873; Parity & Relabeling, L673-L682):
    For any `M × M` unit Child Selection matrix `A`:
    (a) Exact signed determinant identity `(-1)^M * det(A) = 1 + G - B` (eq. (27), L870)
        and the complete good / bad / zero behavior trichotomy (L534-L536);
    (b) Single-cycle parity characterization (Remark L676-L678): a nonzero cycle `c` is good
        iff its count of negative non-selected edges is odd (bad iff even);
    (c) Multi-cycle completion parity (L673): any nonzero completion `π ≠ 1` is good iff
        its number of good cycles has the same parity as `numCycles π`;
    (d) Metabolite relabeling invariance (Remark 4.4, L680-L682). -/
def StatementMainTheoremCompletions : Prop :=
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ), IsUnitChildMatrix A →
    (-1 : ℤ) ^ M * A.det = 1 + (goodCount A : ℤ) - (badCount A : ℤ) ∧
    (0 < (-1 : ℤ) ^ M * A.det ↔ (badCount A : ℤ) - 1 < (goodCount A : ℤ)) ∧
    ((-1 : ℤ) ^ M * A.det < 0 ↔ (goodCount A : ℤ) < (badCount A : ℤ) - 1) ∧
    (A.det = 0 ↔ (goodCount A : ℤ) = (badCount A : ℤ) - 1)) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ) (c : Equiv.Perm (Fin M)),
    IsUnitChildMatrix A → c.IsCycle → offDiagProd A c ≠ 0 →
    (isGoodCompletion A c ↔ Odd (c.support.filter fun m => A (c m) m = -1).card) ∧
    (isBadCompletion A c ↔ Even (c.support.filter fun m => A (c m) m = -1).card)) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ) (π : Equiv.Perm (Fin M)),
    IsUnitChildMatrix A → π ≠ 1 → offDiagProd A π ≠ 0 →
    (isGoodCompletion A π ↔
      Even ((by classical exact (π.cycleFactorsFinset.filter (isGoodCompletion A)).card) +
        numCycles π))) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ) (σ : Equiv.Perm (Fin M)),
    (A.submatrix σ σ).det = A.det)

/-- Statement 3 (Corollary 4.2(1)-(5), L686-L699, L886-L901; Examples 1 & 2, L437-L479;
    Published Erratum Audit at L899):
    (a) Corollary 4.2(1)-(4) and exact evaluation of Example 1 (`det = +1`, `G = 0`, `B = 2`, bad)
        and Example 2 (`det = -2`, `G = 1`, `B = 0`, good);
    (b) Corollary 4.2(5) in arbitrary dimension `M`: any Child Selection with only monomolecular /
        outflow columns and at most one synthesis reaction `mA + mB → mC` satisfies `det(A) = 0`
        if it contains a monomolecular cycle disjoint from `mA`, and if `det(A) ≠ 0` then
        `goodCount A ≤ 1`, `badCount A ≤ 1`, and `0 < (-1)^M * det(A)` (well-behaves);
    (c) Verbatim published erratum at L899: printed `1 - G + B` differs from true `1 + G - B`
        by `2 * (B - G)` and reverses sign on Example 1 (`1 - G + B = 3 > 0` vs true `-1 < 0`),
        vanishes on Example 2 (`1 - G + B = 0` vs true `2 > 0`), and turns falsely negative on
        `twoGoodCyclesMatrix` (`det = -3`, `G = 2`, `B = 0`, true `3 > 0` vs printed `-1 < 0`). -/
def StatementCorollary42AndPublishedErratumL899 : Prop :=
  (example1Matrix.det = 1 ∧ goodCount example1Matrix = 0 ∧ badCount example1Matrix = 2 ∧
    example2Matrix.det = -2 ∧ goodCount example2Matrix = 1 ∧ badCount example2Matrix = 0) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ), IsUnitChildMatrix A →
    (goodCount A = 0 ∧ badCount A = 0 → (-1 : ℤ) ^ M * A.det = 1) ∧
    (goodCount A = 1 ∧ badCount A = 0 → (-1 : ℤ) ^ M * A.det = 2) ∧
    (goodCount A = 0 ∧ badCount A = 1 → A.det = 0) ∧
    (goodCount A = 0 ∧ badCount A = 2 → (-1 : ℤ) ^ M * A.det = -1)) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ) (c : Equiv.Perm (Fin M)),
    c.IsCycle → (∀ m ∈ c.support, IsMonoOrOutflowCol A m) → offDiagProd A c ≠ 0 → A.det = 0) ∧
  (∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ) (mA mB mC : Fin M),
    IsSynthesisCol A mA mB mC →
    (∀ m, m ≠ mA → IsMonoOrOutflowCol A m) →
    A.det ≠ 0 →
    goodCount A ≤ 1 ∧ badCount A ≤ 1 ∧ 0 < (-1 : ℤ) ^ M * A.det) ∧
  ((∀ G B : ℕ, (1 - (G : ℤ) + (B : ℤ)) - (1 + (G : ℤ) - (B : ℤ)) = 2 * ((B : ℤ) - (G : ℤ))) ∧
    (1 - (goodCount example1Matrix : ℤ) + (badCount example1Matrix : ℤ) = 3 ∧
      (-1 : ℤ) ^ 3 * example1Matrix.det = -1) ∧
    (1 - (goodCount example2Matrix : ℤ) + (badCount example2Matrix : ℤ) = 0 ∧
      (-1 : ℤ) ^ 3 * example2Matrix.det = 2) ∧
    (twoGoodCyclesMatrix.det = -3 ∧ goodCount twoGoodCyclesMatrix = 2 ∧
      badCount twoGoodCyclesMatrix = 0 ∧
      1 - (goodCount twoGoodCyclesMatrix : ℤ) + (badCount twoGoodCyclesMatrix : ℤ) = -1 ∧
      (-1 : ℤ) ^ 3 * twoGoodCyclesMatrix.det = 3))

/-- Statement 4 (Lemma 8.1 `propSNB`, L927-L934; Theorem 5.1 Change of Stability, L710-L720,
    L905-L954; L951 quantitative remainder refinement):
    (a) `csDist` is a metric on Child Selections (reflexive, symmetric, triangle inequality);
    (b) Lemma 8.1: if `J1, J2` differ only at `mb`, every other `Jk ≠ J1, J2` admits `mk` with
        `Jk mk ≠ J1 mk ∧ Jk mk ≠ J2 mk`, and if `csDist Jk J1 = 1 ∧ csDist Jk J2 = 1` then
        uniquely `mk = mb`;
    (c) Theorem 5.1 (arbitrary `M, N`): if distance-1 Child Selections `J1` (good) and `J2` (bad)
        exist, then:
        (i) for every `u, v, delta > 0` there exists `eps > 0` such that `det(S * R(u, v, eps))`
            approximates `det(S^J1) * u + det(S^J2) * v` within `< delta` (rigorously refining
            L951's loose `+ eps`), and
        (ii) there exist strictly positive reactivity matrices `R+, R-, R0` achieving
             `det(S * R+) > 0`, `det(S * R-) < 0`, and exact saddle-node crossing `det(S * R0) = 0`. -/
def StatementChangeOfStabilityBifurcation : Prop :=
  (∀ (M N : ℕ) (J1 J2 J3 : Fin M → Fin N),
    (csDist J1 J2 = 0 ↔ J1 = J2) ∧
    csDist J1 J2 = csDist J2 J1 ∧
    csDist J1 J3 ≤ csDist J1 J2 + csDist J2 J3) ∧
  (∀ (M N : ℕ) (J1 J2 Jk : Fin M → Fin N) (mb : Fin M),
    J1 mb ≠ J2 mb → (∀ m, m ≠ mb → J1 m = J2 m) → Jk ≠ J1 → Jk ≠ J2 →
    (∃ mk, Jk mk ≠ J1 mk ∧ Jk mk ≠ J2 mk) ∧
    (csDist Jk J1 = 1 → csDist Jk J2 = 1 →
      Jk mb ≠ J1 mb ∧ Jk mb ≠ J2 mb ∧ ∀ mk, Jk mk ≠ J1 mk → Jk mk ≠ J2 mk → mk = mb)) ∧
  (∀ (M N : ℕ) (S : Matrix (Fin M) (Fin N) ℝ) (J1 J2 : Fin M → Fin N) (mb : Fin M),
    IsChildSelection S J1 → IsChildSelection S J2 →
    J1 mb ≠ J2 mb → (∀ m, m ≠ mb → J1 m = J2 m) →
    0 < (-1 : ℝ) ^ M * (reshuffledMinor S J1).det →
    (-1 : ℝ) ^ M * (reshuffledMinor S J2).det < 0 →
    (∀ u v delta : ℝ, 0 < u → 0 < v → 0 < delta →
      ∃ eps : ℝ, 0 < eps ∧
        |(S * canonicalReactivity S J1 J2 mb u v eps).det -
          ((reshuffledMinor S J1).det * u + (reshuffledMinor S J2).det * v)| < delta) ∧
    (∃ Rpos Rneg Rzero : Matrix (Fin N) (Fin M) ℝ,
      IsStrictReactivityMatrix S Rpos ∧ 0 < (S * Rpos).det ∧
      IsStrictReactivityMatrix S Rneg ∧ (S * Rneg).det < 0 ∧
      IsStrictReactivityMatrix S Rzero ∧ (S * Rzero).det = 0))

/-- Statement 5 (Section 6 *E. coli* TCA-Glyoxylate Case Study, Figure 3, L734-L785):
    (a) Complete classification of Child Selections of `ecoliStoich`: `J` is a Child Selection
        iff `J = ecoliJ1` (TCA branch, `ICT → r19`) or `J = ecoliJ2` (Glyoxylate branch,
        `ICT → r26`), with `csDist ecoliJ1 ecoliJ2 = 1` at `ICT = 2`;
    (b) Exact completion-cycle counts and determinants: `ecoliJ1` has `G = 0, B = 0, det = +1`
        (well-behaves), while `ecoliJ2` has `G = 0, B = 2, det = -1` (ill-behaves);
    (c) Exact closed-form Jacobian determinant for ANY reactivity matrix `R` of `ecoliStoich`:
        `det(ecoliStoich * R) = (R 2 2 - R 3 2) * R 0 0 * R 1 1 * R 4 3 * R 5 4 * R 6 5 * R 7 6 * R 8 7`
        (where `R 2 2 = r_{19,ICT}` and `R 3 2 = r_{26,ICT}`), proving that `xi = r_{19,ICT} - r_{26,ICT}`
        controls the exact sign change and `r_{17,AcCoA}`, `r_{27,AcCoA}` cancel identically;
    (d) Block-diagonal decoupling (L734-L741): for any upper block `A` (`M1 × M1`) and lower block
        `B` (`M2 × M2`), `(-1)^(M1 + M2) * det(fromBlocks A 0 0 B) = ((-1)^M1 * det A) * ((-1)^M2 * det B)`. -/
def StatementEColiTCAGlyoxylateSwitch : Prop :=
  (∀ J : Fin 8 → Fin 9, IsChildSelection ecoliStoich J ↔ J = ecoliJ1 ∨ J = ecoliJ2) ∧
  csDist ecoliJ1 ecoliJ2 = 1 ∧
  (goodCount (reshuffledMinor ecoliStoichInt ecoliJ1) = 0 ∧
    badCount (reshuffledMinor ecoliStoichInt ecoliJ1) = 0 ∧
    (reshuffledMinor ecoliStoichInt ecoliJ1).det = 1) ∧
  (goodCount (reshuffledMinor ecoliStoichInt ecoliJ2) = 0 ∧
    badCount (reshuffledMinor ecoliStoichInt ecoliJ2) = 2 ∧
    (reshuffledMinor ecoliStoichInt ecoliJ2).det = -1) ∧
  (∀ R : Matrix (Fin 9) (Fin 8) ℝ, IsReactivityMatrix ecoliStoich R →
    (ecoliStoich * R).det =
      (R ⟨2, by decide⟩ ⟨2, by decide⟩ - R ⟨3, by decide⟩ ⟨2, by decide⟩) *
      R ⟨0, by decide⟩ ⟨0, by decide⟩ * R ⟨1, by decide⟩ ⟨1, by decide⟩ *
      R ⟨4, by decide⟩ ⟨3, by decide⟩ * R ⟨5, by decide⟩ ⟨4, by decide⟩ *
      R ⟨6, by decide⟩ ⟨5, by decide⟩ * R ⟨7, by decide⟩ ⟨6, by decide⟩ *
      R ⟨8, by decide⟩ ⟨7, by decide⟩) ∧
  (∀ (M1 M2 : ℕ) (A : Matrix (Fin M1) (Fin M1) ℝ) (B : Matrix (Fin M2) (Fin M2) ℝ),
    (-1 : ℝ) ^ (M1 + M2) * (Matrix.fromBlocks A 0 0 B).det =
      ((-1 : ℝ) ^ M1 * A.det) * ((-1 : ℝ) ^ M2 * B.det))

theorem nonvacuous :
    example1Matrix.det = 1 ∧ example2Matrix.det = -2 ∧
    michaelisMentenRate 4 1 1 = 2 ∧ michaelisMentenDeriv 4 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_three, example1Matrix]
  · simp [Matrix.det_fin_three, example2Matrix]
  · unfold michaelisMentenRate; norm_num
  · unfold michaelisMentenDeriv; norm_num

end BioProblems.MetabolicNetworkChildSelection
