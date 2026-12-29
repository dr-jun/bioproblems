import Mathlib

/-!
# Tier Structure of Strongly Endotactic Reaction Networks

Formal specification for David F. Anderson, Daniele Cappelletti, Jinsu Kim, and Tung Nguyen (2018),
arXiv:1808.05328 (math.PR, q-bio.MN).
Encodes strongly endotactic reaction networks (Definition def:strongly_endotactic, L228-L234),
the exhaustive 6-region sweep test for the non-weakly-reversible network 0 -> 2A+B -> 4A+4B -> A
(Example ex:SE_transient, L246-L258), the tier preorder and equivalence classes (Definition def:tier,
L411-L423), proper vs transversal tier sequences on A <-> B <-> 2C (Example ex:tier_sequences,
L435-L451) together with the published sign erratum in L450-L451 (printed normal (2,-2,1) is
not orthogonal to S, true normal is (2,2,1) giving +6(e^{n+1}-e^n) instead of -2(e^{n+1}-e^n)),
and Proposition prop:WR_SE (strongly connected implies strongly endotactic, L238-L240).
-/

namespace BioProblems.StronglyEndotacticTierStructure

/-- Euclidean inner product on Fin d -> R. -/
def iprod {d : ℕ} (w v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, w i * v i

/-- Finite reaction network specified by a finite set of directed reactions (y, y'). -/
structure CRN (d : ℕ) where
  reactions : Finset ((Fin d → ℝ) × (Fin d → ℝ))

/-- w-maximal source complex (Definition L224-L226). -/
def IsWMaximal {d : ℕ} (G : CRN d) (w y : Fin d → ℝ) : Prop :=
  (∃ y', (y, y') ∈ G.reactions) ∧
  ∀ r ∈ G.reactions, iprod w r.1 ≤ iprod w y

/-- Strongly endotactic reaction network (Definition def:strongly_endotactic, L228-L234). -/
def IsStronglyEndotactic {d : ℕ} (G : CRN d) : Prop :=
  ∀ w : Fin d → ℝ,
    (∃ r ∈ G.reactions, iprod w (fun i => r.2 i - r.1 i) ≠ 0) →
    (∀ r ∈ G.reactions, IsWMaximal G w r.1 → iprod w (fun i => r.2 i - r.1 i) ≤ 0) ∧
    (∃ r ∈ G.reactions, IsWMaximal G w r.1 ∧ iprod w (fun i => r.2 i - r.1 i) < 0)

/-- Example ex:SE_transient (L246-L258): 0 -> 2A + B -> 4A + 4B -> A in R^2. -/
def c00 : Fin 2 → ℝ := ![0, 0]
def c21 : Fin 2 → ℝ := ![2, 1]
def c44 : Fin 2 → ℝ := ![4, 4]
def c10 : Fin 2 → ℝ := ![1, 0]

noncomputable def netSETransient : CRN 2 :=
  ⟨{(c00, c21), (c21, c44), (c44, c10)}⟩

/-- Proper tier sequence x_n and non-proper transversal tier sequence xHat_n from
    Example ex:tier_sequences (L439-L440) on A <-> B <-> 2C. -/
noncomputable def seqProper (n : ℕ) : Fin 3 → ℝ :=
  ![1 / (n : ℝ), 5 - 1 / (n : ℝ) - 1 / (2 * Real.sqrt (n : ℝ)), 1 / Real.sqrt (n : ℝ)]

noncomputable def seqHat (n : ℕ) : Fin 3 → ℝ :=
  ![Real.exp (n : ℝ), 2 * Real.exp (n : ℝ), 1 / (n : ℝ)]

/-- Stoichiometric spanning vectors v1 = (1, -1, 0), v2 = (0, -1, 2) for A <-> B <-> 2C. -/
def stoichV1 : Fin 3 → ℝ := ![1, -1, 0]
def stoichV2 : Fin 3 → ℝ := ![0, -1, 2]

/-- Printed vector (2, -2, 1) from L450-L451 vs true orthogonal normal (2, 2, 1). -/
def normalPrintedL450 : Fin 3 → ℝ := ![2, -2, 1]
def normalTrue : Fin 3 → ℝ := ![2, 2, 1]

/-- Reachability along directed reactions of a CRN. -/
def Reachable {d : ℕ} (G : CRN d) : (Fin d → ℝ) → (Fin d → ℝ) → Prop :=
  Relation.ReflTransGen (fun y y' => (y, y') ∈ G.reactions)

/-- Strong connectivity on all source complexes (Proposition prop:WR_SE, L238-L240). -/
def IsStronglyConnected {d : ℕ} (G : CRN d) : Prop :=
  (∀ r ∈ G.reactions, ∃ r' ∈ G.reactions, r'.1 = r.2) ∧
  (∀ r1 ∈ G.reactions, ∀ r2 ∈ G.reactions, Reachable G r1.1 r2.1)

/-- Statement 1: Example ex:SE_transient (0 -> 2A+B -> 4A+4B -> A) is strongly endotactic
    (exhaustive verification of the 6-region sweep test, L246-L258). -/
def StatementSETransientSweepTest : Prop :=
  IsStronglyEndotactic netSETransient

/-- Statement 2: Tier dominance preorder induced by any tier rank function r : C -> N
    is reflexive, transitive, total, and partitions complexes into equivalence classes (L411-L423). -/
def StatementTierOrderProperties : Prop :=
  ∀ {C : Type*} (rank : C → ℕ),
    let tle : C → C → Prop := fun y y' => rank y' ≤ rank y
    let teq : C → C → Prop := fun y y' => tle y y' ∧ tle y' y
    (∀ y, tle y y) ∧
    (∀ y1 y2 y3, tle y1 y2 → tle y2 y3 → tle y1 y3) ∧
    (∀ y1 y2, tle y1 y2 ∨ tle y2 y1) ∧
    Equivalence teq

/-- Statement 3: Exact stoichiometric increment and monomial ratio invariants of Example
    ex:tier_sequences (L435-L448): x_{n+1} - x_n in S, x_n^(-1,0,2) = 1, xHat_n^(-1,1,0) = 2. -/
def StatementExampleTierSequences : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let a := (1 / ((n : ℝ) + 1) - 1 / (n : ℝ))
    let b := (1 / (2 * Real.sqrt ((n : ℝ) + 1)) - 1 / (2 * Real.sqrt (n : ℝ)))
    (∀ i : Fin 3, seqProper (n + 1) i - seqProper n i = a * stoichV1 i + b * stoichV2 i) ∧
    (seqProper n 0)⁻¹ * (seqProper n 2) ^ 2 = 1 ∧
    (seqHat n 0)⁻¹ * seqHat n 1 = 2 ∧
    (seqHat n 1)⁻¹ * (seqHat n 2) ^ 2 = 1 / (2 * (n : ℝ) ^ 2 * Real.exp (n : ℝ))

/-- Statement 4: Published sign erratum in Example ex:tier_sequences (L450-L451):
    printed (2,-2,1) is NOT orthogonal to S (inner product 4 != 0 on both generators),
    true normal (2,2,1) IS orthogonal to S and yields 6*(e^(n+1)-e^n) + (1/(n+1)-1/n) > 0. -/
def StatementPublishedErratumL450 : Prop :=
  (iprod normalPrintedL450 stoichV1 = 4 ∧ iprod normalPrintedL450 stoichV2 = 4) ∧
  (iprod normalTrue stoichV1 = 0 ∧ iprod normalTrue stoichV2 = 0) ∧
  (∀ n : ℕ, 1 ≤ n →
    iprod (fun i => seqHat (n + 1) i - seqHat n i) normalTrue =
      6 * (Real.exp ((n : ℝ) + 1) - Real.exp (n : ℝ)) + (1 / ((n : ℝ) + 1) - 1 / (n : ℝ)) ∧
    0 < iprod (fun i => seqHat (n + 1) i - seqHat n i) normalTrue)

/-- Statement 5: Proposition prop:WR_SE (L238-L240): every strongly connected finite
    reaction network is strongly endotactic. -/
def StatementStronglyConnectedImpliesSE : Prop :=
  ∀ {d : ℕ} (G : CRN d), IsStronglyConnected G → IsStronglyEndotactic G

theorem nonvacuous :
    iprod normalTrue stoichV1 = 0 ∧ iprod normalTrue stoichV2 = 0 := by
  unfold iprod normalTrue stoichV1 stoichV2
  simp [Fin.sum_univ_three]

end BioProblems.StronglyEndotacticTierStructure
