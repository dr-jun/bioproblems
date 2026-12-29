import Mathlib

/-!
# A Projection Argument for Differential Inclusions, with Applications to Persistence of Mass-Action Kinetics

Formal specification for Gopalkrishnan, Miller, and Shiu (2012/2013),
arXiv:1208.0874, SIGMA 9:025 (DOI:10.3842/SIGMA.2013.025).
Encodes uniform repulsion vs persistence for trajectory families (Remarks
r:repelled==>persistent L204-L205, r:why_can't_replace_repelling_with_persistent L745-L755),
subset and target monotonicity (Remark r:subsetTrajectory L291-L296), centered hypercube
shrinking and coordinate projection fiber collapse (L361-L434), charged vertices and
opposite faces of [0,1]^S (Definition d:charged L482-L495), and strongly endotactic
implies endotactic with reversible single-linkage endotacticity (Definition def:endotactic
L855-L889).
-/

namespace BioProblems.DifferentialInclusionMassActionPersistence

/-- A trajectory family modeled by distance profiles d(t) >= 0 to a closed target set V. -/
def FamilyRepelled (F : Set (ℝ → ℝ)) : Prop :=
  ∃ eps : ℝ, 0 < eps ∧ ∀ x ∈ F, ∀ t : ℝ, 0 ≤ t → eps ≤ x t

/-- Persistence relative to V: each individual trajectory stays uniformly bounded away from 0. -/
def FamilyPersistent (F : Set (ℝ → ℝ)) : Prop :=
  ∀ x ∈ F, ∃ eps : ℝ, 0 < eps ∧ ∀ t : ℝ, 0 ≤ t → eps ≤ x t

/-- Centered shrinking map eta_eps(t) = eps + (1 - 2*eps) * t on [0, 1] (L361-L399). -/
def centeredShrink (eps t : ℝ) : ℝ :=
  eps + (1 - 2 * eps) * t

/-- Coordinate projection pi_U : (S -> R) -> (U -> R) onto a subset U of Fin n (L428-L434). -/
def projCoord {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ) : U → ℝ :=
  fun u => x u.val

/-- Charged vertices of {0,1}^S for repulsing set R (Definition d:charged, L482-L490):
    vertices v : Fin n -> Bool with v i = false for every i not in R. -/
def chargedVertices {n : ℕ} (R : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v => ∀ i : Fin n, i ∉ R → v i = false)

/-- Charged face [0,1]^R x {0}^{S \ R} inside [0,1]^n (Definition d:charged, L485). -/
def chargedFace {n : ℕ} (R : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i, i ∉ R → x i = 0}

/-- Boundary of the unit hypercube [0,1]^n. -/
def cubeBoundary {n : ℕ} : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1}

/-- A finite reaction network on d species: finite list of pairs (source, product) in R^d. -/
structure ReactionNetwork (d : ℕ) where
  reactions : Finset ((Fin d → ℝ) × (Fin d → ℝ))

/-- Euclidean inner product in R^d. -/
def dotProd {d : ℕ} (w v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, w i * v i

/-- w-essential reactions: reactions y -> y' with <w, y' - y> != 0 (L835-L862). -/
def isEssential {d : ℕ} (w : Fin d → ℝ) (r : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  dotProd w (fun i => r.2 i - r.1 i) ≠ 0

/-- w-endotacticity (Definition def:endotactic part 1, L859-L863):
    every w-essential reaction whose source maximizes <w, y> among w-essential sources
    satisfies <w, y' - y> < 0. -/
def IsWEndotactic {d : ℕ} (N : ReactionNetwork d) (w : Fin d → ℝ) : Prop :=
  ∀ r ∈ N.reactions, isEssential w r →
    (∀ r' ∈ N.reactions, isEssential w r' → dotProd w r'.1 ≤ dotProd w r.1) →
    dotProd w (fun i => r.2 i - r.1 i) < 0

/-- Endotacticity (Definition def:endotactic part 3, L868). -/
def IsEndotactic {d : ℕ} (N : ReactionNetwork d) : Prop :=
  ∀ w : Fin d → ℝ, IsWEndotactic N w

/-- Strong endotacticity (Definition def:endotactic part 4, L870-L878). -/
def IsStronglyEndotactic {d : ℕ} (N : ReactionNetwork d) : Prop :=
  IsEndotactic N ∧
  ∀ w : Fin d → ℝ, (∃ r ∈ N.reactions, isEssential w r) →
    ∃ r ∈ N.reactions,
      dotProd w (fun i => r.2 i - r.1 i) < 0 ∧
      ∀ r' ∈ N.reactions, dotProd w r'.1 ≤ dotProd w r.1

/-- Statement 1: Uniform repulsion implies persistence (Remark r:repelled==>persistent, L204),
    and the converse fails for trajectory families (Remark L745-L755). -/
def StatementRepelledVsPersistent : Prop :=
  (∀ F : Set (ℝ → ℝ), FamilyRepelled F → FamilyPersistent F) ∧
  (∃ F : Set (ℝ → ℝ), FamilyPersistent F ∧ ¬ FamilyRepelled F)

/-- Statement 2: Subset monotonicity of repulsion and persistence (Remark r:subsetTrajectory, L291-L296). -/
def StatementSubsetMonotonicity : Prop :=
  ∀ F G : Set (ℝ → ℝ), F ⊆ G →
    (FamilyRepelled G → FamilyRepelled F) ∧
    (FamilyPersistent G → FamilyPersistent F)

/-- Statement 3: Centered hypercube shrinking maps [0,1] into [eps, 1-eps], fixes 1/2,
    is strictly monotone, and coordinate projection pi_U is surjective on (0,1)^S and
    collapses (S \ U)-fibers to single points (L361-L434). -/
def StatementHypercubeShrinkingAndProjection : Prop :=
  (∀ eps : ℝ, 0 < eps → eps < 1 / 2 →
    centeredShrink eps (1 / 2) = 1 / 2 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → eps ≤ centeredShrink eps t ∧ centeredShrink eps t ≤ 1 - eps) ∧
    (∀ t1 t2 : ℝ, t1 < t2 → centeredShrink eps t1 < centeredShrink eps t2)) ∧
  (∀ (n : ℕ) (U : Finset (Fin n)) (y : U → ℝ),
    (∀ u : U, 0 < y u ∧ y u < 1) →
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧ projCoord U x = y) ∧
  (∀ (n : ℕ) (U : Finset (Fin n)) (x z : Fin n → ℝ),
    (∀ i ∈ U, z i = x i) → projCoord U z = projCoord U x)

/-- Statement 4: Charged vertex count 2^|R|, origin always charged, and charged-set
    boundary dichotomy (Definition d:charged, L482-L495). -/
def StatementChargedVerticesAndFaces : Prop :=
  ∀ (n : ℕ) (R : Finset (Fin n)),
    (fun _ : Fin n => false) ∈ chargedVertices R ∧
    (chargedVertices R).card = 2 ^ R.card ∧
    ((∃ i : Fin n, i ∉ R) → chargedFace R ⊆ cubeBoundary) ∧
    (R = Finset.univ → chargedFace R ∩ cubeBoundary = cubeBoundary)

/-- Statement 5: Strongly endotactic implies endotactic (L870), and every single reversible
    reaction pair {y -> y', y' -> y} is strongly endotactic (Remark r:endotactic, L889). -/
def StatementEndotacticReactionNetworks : Prop :=
  (∀ (d : ℕ) (N : ReactionNetwork d), IsStronglyEndotactic N → IsEndotactic N) ∧
  (∀ (d : ℕ) (y y' : Fin d → ℝ),
    IsStronglyEndotactic ⟨{(y, y'), (y', y)}⟩)

theorem nonvacuous :
    ∃ (n : ℕ) (R : Finset (Fin n)), (chargedVertices R).card = 2 ^ R.card ∧ 0 < n :=
  ⟨2, {0}, by decide, by norm_num⟩

end BioProblems.DifferentialInclusionMassActionPersistence
