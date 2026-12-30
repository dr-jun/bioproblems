import Mathlib

/-!
# Identifiability of SDEs for Reaction Networks

Formal specification for Louis Faul, Linard Hoessly, and Panqiu Xia (2026),
*European Journal of Applied Mathematics* 37(6):1487-1505
(DOI:10.1017/S0956792526100382), arXiv:2505.07638 (`math.PR`, `q-bio.MN`).

Encodes mass-action reaction networks and their Chemical Langevin Equation (CLE)
drift vector `A(x)` and diffusion matrix `B(x)` (L296-L357), together with:
1. Multivariable monomial independence on nonempty open sets (Lemma 7.2, L927-L936),
   the 3-way reaction-identifiability characterization (Theorem 3.3(1) L396-L401 &
   Theorem 5.6 L764-L777), ODE-to-SDE identifiability hierarchy (Lemma 5.7 L785-L791),
   subnetwork non-identifiability inheritance (Lemma 5.8 L815-L820), and strict
   separation via the cancer birth-death network (Example 5.8 L796-L808) and the
   1-species non-identifiable network (Examples 1.1/5.4 L262-L272, L732-L748).
2. Exact generator confoundability via positive cones `Cone_R(y)` (Theorem 5.9 L836-L838),
   strict trace positivity forcing identical source complexes (Remark 5.11 L855-L859,
   L975), ODE-to-SDE unconfoundability and common-reaction preservation (Lemmas 5.12-5.13
   L862-L871), Example 5.10 (L842-L853), and **Published Erratum #1**: formal refutation
   and De Morgan correction of Theorem 3.3(2) (L404), which misstates `∃ y` as `∀ y`.
3. General linear conjugacy under `G = D P` (positive diagonal scaling times species
   permutation), generalizing Proposition 3.7 (L550-L564, Eq. 3.4-3.6) and correcting
   Theorem 3.6 (L535-L546), plus **Published Erratum #2** (Example L571-L586 falsely
   claims `α' = α` instead of `α' = 2 α`, and L559 misprints `(N, κ')`) and **Published
   Erratum #3** (L537 requires matching all complexes instead of source complexes, and
   L540/L544 omit `Pᵀ` in `Cone^G_{R'}`).
4. Special identifiable classes (Section 4.1 L596-L614: arbitrary `n`-species `k`-unary
   networks, exact `≤ 2` outgoing-reactions characterization for simple 1-species RNs,
   and distinct-source networks), Counterexample 4.1 (L623-L648), and **Published
   Erratum #4** (L647 falsely asserts that removing `X → 4X + 3Y` yields ODE
   identifiability, whereas `l₂ = 2 l₁` makes it ODE-non-identifiable yet SDE-identifiable).
5. Example 3.4 (Craciun-Pantea Fig. 3, L413-L481) proving ODE confoundability vs SDE
   unconfoundability, gene-expression identifiability (`eq_gene`, L245), and **Published
   Erratum #5** (4 diffusion-matrix entry errors at L459, L473, L476 including an
   asymmetric printed `B_R` matrix).
-/

namespace BioProblems.ReactionNetworkSDEIdentifiability

/-- A chemical complex on `n` species is a nonnegative integer stoichiometry vector `y ∈ ℤ_{≥0}^n` (L299-L301). -/
abbrev Complex (n : ℕ) := Fin n → ℕ

/-- A chemical reaction `y → y'` consists of a source complex `src` and product complex `prod` (L303). -/
structure Reaction (n : ℕ) where
  src : Complex n
  prod : Complex n
deriving DecidableEq

/-- A finite reaction network on `n` species indexed by `d` reactions. -/
abbrev ReactionNet (n d : ℕ) := Fin d → Reaction n

/-- Strictly positive orthant predicate `v ∈ ℝ^m_{>0}` (L284). -/
def PosVec {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ i, 0 < v i

/-- Nontrivial reaction network: no trivial self-reaction `y → y`. -/
def NontrivialNet {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∀ r : Fin d, (net r).prod ≠ (net r).src

/-- Reaction vector `l_r = y' - y ∈ ℝ^n` (L307). -/
def reactionVec {n : ℕ} (r : Reaction n) : Fin n → ℝ :=
  fun i => (r.prod i : ℝ) - (r.src i : ℝ)

/-- Rank-one diffusion contribution `(y' - y) · (y' - y)ᵀ ∈ ℝ^{n × n}` (L285, L356). -/
def reactionOuter {n : ℕ} (r : Reaction n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => reactionVec r i * reactionVec r j

/-- Generalized reaction vector `(y' - y, (y' - y) · (y' - y)ᵀ)` in Eq. (3.1) (L398). -/
def genReactionVec {n : ℕ} (r : Reaction n) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (reactionVec r, reactionOuter r)

/-- Mass-action monomial `x^y = ∏_i x_i^{y_i}` in Eq. (2.2) (L325). -/
def monomialVal {n : ℕ} (y : Complex n) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, x i ^ y i

/-- CLE / ODE drift vector `A(x)` in Eqs. (2.1) & (2.4) (L321, L351). -/
def cleDrift {n d : ℕ} (net : ReactionNet n d) (κ : Fin d → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ r : Fin d, reactionVec (net r) i * κ r * monomialVal (net r).src x

/-- CLE diffusion matrix `B(x) = σ(x) σ(x)ᵀ` in Eq. (2.5) (L355-L356). -/
def cleDiffusion {n d : ℕ} (net : ReactionNet n d) (κ : Fin d → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ r : Fin d, reactionVec (net r) i * reactionVec (net r) j * κ r * monomialVal (net r).src x

/-- `y` is a source complex of `net`. -/
def IsSource {n d : ℕ} (net : ReactionNet n d) (y : Complex n) : Prop :=
  ∃ r : Fin d, (net r).src = y

/-- `y` appears as either a source or product complex of `net`. -/
def IsComplex {n d : ℕ} (net : ReactionNet n d) (y : Complex n) : Prop :=
  ∃ r : Fin d, (net r).src = y ∨ (net r).prod = y

/-- Global ODE reaction-identifiability on `ℝ^n_{>0}` (L786-L790). -/
def OdeReactionIdentifiable {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∀ κ κ' : Fin d → ℝ, PosVec κ → PosVec κ' →
    (∀ x : Fin n → ℝ, PosVec x → cleDrift net κ x = cleDrift net κ' x) →
    κ = κ'

/-- Global generator / CLE reaction-identifiability on `ℝ^n_{>0}` (L753, L768). -/
def GenReactionIdentifiable {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∀ κ κ' : Fin d → ℝ, PosVec κ → PosVec κ' →
    (∀ x : Fin n → ℝ, PosVec x →
      cleDrift net κ x = cleDrift net κ' x ∧
      cleDiffusion net κ x = cleDiffusion net κ' x) →
    κ = κ'

/-- Local generator reaction-identifiability on a nonempty bounded open subset `U ⊆ ℝ^n_{>0}` (L770). -/
def LocalGenReactionIdentifiable {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧
    (∀ x ∈ U, PosVec x) ∧
    ∀ κ κ' : Fin d → ℝ, PosVec κ → PosVec κ' →
      (∀ x ∈ U,
        cleDrift net κ x = cleDrift net κ' x ∧
        cleDiffusion net κ x = cleDiffusion net κ' x) →
      κ = κ'

/-- Source-wise linear independence of generalized reaction vectors Eq. (3.1) (L398, L772). -/
def GenVecLinearIndependent {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∀ y : Complex n,
    LinearIndependent ℝ (fun r : {r : Fin d // (net r).src = y} => genReactionVec (net r.1))

/-- Source-wise linear independence of ODE reaction vectors (Craciun-Pantea criterion, L789). -/
def OdeVecLinearIndependent {n d : ℕ} (net : ReactionNet n d) : Prop :=
  ∀ y : Complex n,
    LinearIndependent ℝ (fun r : {r : Fin d // (net r).src = y} => reactionVec (net r.1))

/-- Positive generator cone `Cone_R(y)` in Eq. (3.2) (L407, L975). -/
def genCone {n d : ℕ} (net : ReactionNet n d) (y : Complex n) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  { p | ∃ α : Fin d → ℝ, PosVec α ∧
      p.1 = (fun i => ∑ r : Fin d, if (net r).src = y then α r * reactionVec (net r) i else 0) ∧
      p.2 = Matrix.of (fun i j => ∑ r : Fin d, if (net r).src = y then
        α r * (reactionVec (net r) i * reactionVec (net r) j) else 0) }

/-- Two reaction networks are ODE-confoundable on `ℝ^n_{>0}` (L863). -/
def OdeConfoundable {n d₁ d₂ : ℕ} (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂) : Prop :=
  ∃ (κ₁ : Fin d₁ → ℝ) (κ₂ : Fin d₂ → ℝ), PosVec κ₁ ∧ PosVec κ₂ ∧
    ∀ x : Fin n → ℝ, PosVec x → cleDrift net₁ κ₁ x = cleDrift net₂ κ₂ x

/-- Two reaction networks are generator / SDE-confoundable on `ℝ^n_{>0}` (L755, L837). -/
def GenConfoundable {n d₁ d₂ : ℕ} (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂) : Prop :=
  ∃ (κ₁ : Fin d₁ → ℝ) (κ₂ : Fin d₂ → ℝ), PosVec κ₁ ∧ PosVec κ₂ ∧
    ∀ x : Fin n → ℝ, PosVec x →
      cleDrift net₁ κ₁ x = cleDrift net₂ κ₂ x ∧
      cleDiffusion net₁ κ₁ x = cleDiffusion net₂ κ₂ x

/-! ### Linear Conjugacy Operators `G = D P` (Section 3.1, L535-L564) -/

/-- Matrix `G = D P` where `D = diag(c)` (`c > 0`) and `(P z)_i = z (σ i)` (L536-L537). -/
def linConjMatrix {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = σ i then c i else 0

/-- Inverse `G⁻¹ = Pᵀ D⁻¹` mapping `x ↦ z = G⁻¹ x` (L1069). -/
noncomputable def linConjInv {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ j = i then (c j)⁻¹ else 0

/-- Action of `Pᵀ` on a complex `y`, satisfying `(G z)^y = c^y · z^{Pᵀ y}`. -/
def permComplex {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Complex n) : Complex n :=
  fun j => y (σ.symm j)

/-- Transformed positive cone `Cone^G_{R'}(ỹ)` summing over `ỹ → y' ∈ R'` (L544). -/
def genConeTransformed {n d : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (net : ReactionNet n d) (yTilde : Complex n) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  { p | ∃ β : Fin d → ℝ, PosVec β ∧
      p.1 = (linConjMatrix c σ).mulVec
        (fun i => ∑ r : Fin d, if (net r).src = yTilde then β r * reactionVec (net r) i else 0) ∧
      p.2 = linConjMatrix c σ *
        Matrix.of (fun i j => ∑ r : Fin d, if (net r).src = yTilde then
          β r * (reactionVec (net r) i * reactionVec (net r) j) else 0) *
        (linConjMatrix c σ).transpose }

/-- Pair `(net₁, κ₁)` and `(net₂, κ₂)` are linearly conjugated via `h(x) = G⁻¹ x` on `ℝ^n_{>0}`
    iff `G⁻¹ A₁(G z) = A₂(z)` and `G⁻¹ B₁(G z) (G⁻¹)ᵀ = B₂(z)` for all `z ∈ ℝ^n_{>0}` (L520, L1069-L1096). -/
def LinearlyConjugatedRates {n d₁ d₂ : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (net₁ : ReactionNet n d₁) (κ₁ : Fin d₁ → ℝ)
    (net₂ : ReactionNet n d₂) (κ₂ : Fin d₂ → ℝ) : Prop :=
  ∀ z : Fin n → ℝ, PosVec z →
    let G := linConjMatrix c σ
    let Ginv := linConjInv c σ
    Ginv.mulVec (cleDrift net₁ κ₁ (G.mulVec z)) = cleDrift net₂ κ₂ z ∧
    Ginv * cleDiffusion net₁ κ₁ (G.mulVec z) * Ginv.transpose = cleDiffusion net₂ κ₂ z

/-! ### `k`-Unary Reaction Networks (Section 4.1, Item 1, L599-L606) -/

/-- Zero complex `∅`. -/
def zeroComplex (n : ℕ) : Complex n := fun _ => 0

/-- Single-species stoichiometric complex `k_i S_i`. -/
def kBasisComplex {n : ℕ} (k : Fin n → ℕ) (i : Fin n) : Complex n :=
  fun m => if m = i then k i else 0

/-- A reaction belongs to the `k`-unary class: `∅ → k_i S_i`, `k_i S_i → ∅`, or `k_i S_i → k_j S_j` (`i ≠ j`) (L605). -/
def IsKUnaryReaction {n : ℕ} (k : Fin n → ℕ) (r : Reaction n) : Prop :=
  (∃ i : Fin n, r.src = zeroComplex n ∧ r.prod = kBasisComplex k i) ∨
  (∃ i : Fin n, r.src = kBasisComplex k i ∧ r.prod = zeroComplex n) ∨
  (∃ i j : Fin n, i ≠ j ∧ r.src = kBasisComplex k i ∧ r.prod = kBasisComplex k j)

/-! ### Concrete Paper Networks (Examples 1.1, 3.4, 3.9, 4.1, 5.8, 5.10, Eq. 1.1) -/

/-- Example 1.1 / 5.4 (L264-L269, L732-L748): `∅ → 2S`, `∅ → S`, `S → ∅`, `∅ → 3S`. -/
def ex11Net : ReactionNet 1 4 :=
  ![⟨![0], ![2]⟩, ⟨![0], ![1]⟩, ⟨![1], ![0]⟩, ⟨![0], ![3]⟩]

/-- Example 5.8 (`ex_ODE_yes_SDE_no`, L796-L808): cancer birth-death `S → ∅`, `S → 2S`. -/
def exCancerBDNet : ReactionNet 1 2 :=
  ![⟨![1], ![0]⟩, ⟨![1], ![2]⟩]

/-- Example 5.10 (`example_cofoundability`, L842-L853): two 1-species confoundable RNs. -/
def ex510Net1 : ReactionNet 1 3 :=
  ![⟨![0], ![1]⟩, ⟨![0], ![4]⟩, ⟨![1], ![0]⟩]

def ex510Net2 : ReactionNet 1 3 :=
  ![⟨![0], ![2]⟩, ⟨![0], ![3]⟩, ⟨![1], ![0]⟩]

/-- Counterexample networks refuting the verbatim L404 `∀ y` quantifier in Theorem 3.3(2):
    `N₁ = {∅ → S, S → 2S}` and `N₂ = {∅ → S, S → 3S}`. -/
def erratumThm33Net1 : ReactionNet 1 2 :=
  ![⟨![0], ![1]⟩, ⟨![1], ![2]⟩]

def erratumThm33Net2 : ReactionNet 1 2 :=
  ![⟨![0], ![1]⟩, ⟨![1], ![3]⟩]

/-- Example 3.9 (L571-L586): `S₁ → 3 S₁` vs `S₁ → 2 S₁`. -/
def exLinConjNet1 : ReactionNet 1 1 := ![⟨![1], ![3]⟩]
def exLinConjNet2 : ReactionNet 1 1 := ![⟨![1], ![2]⟩]

/-- 2-species swap networks refuting unpermuted `Cone^G_{R'}(y)` in Theorem 3.6 (L540, L544):
    `S₁ → 2 S₁` vs `S₂ → 2 S₂`. -/
def erratumSwapNet1 : ReactionNet 2 1 := ![⟨![1, 0], ![2, 0]⟩]
def erratumSwapNet2 : ReactionNet 2 1 := ![⟨![0, 1], ![0, 2]⟩]

/-- Example 4.1 (`non_ident_generator_multi_dim`, L623-L648):
    `X → 2X+Y`, `X → 3X+2Y`, `X → 4X+3Y`. -/
def ex41Net : ReactionNet 2 3 :=
  ![⟨![1, 0], ![2, 1]⟩, ⟨![1, 0], ![3, 2]⟩, ⟨![1, 0], ![4, 3]⟩]

/-- Reduced Example 4.1 (L647) with `X → 4X+3Y` removed: `X → 2X+Y`, `X → 3X+2Y`. -/
def ex41ReducedNet : ReactionNet 2 2 :=
  ![⟨![1, 0], ![2, 1]⟩, ⟨![1, 0], ![3, 2]⟩]

/-- Example 3.4 (`e.ident_diff`, Craciun-Pantea Fig. 3, L413-L481): two 4-species RNs from `A₀`. -/
def ex34Net1 : ReactionNet 4 3 :=
  ![⟨![1, 0, 0, 0], ![0, 1, 1, 0]⟩,
    ⟨![1, 0, 0, 0], ![0, 2, 0, 0]⟩,
    ⟨![1, 0, 0, 0], ![0, 0, 0, 2]⟩]

def ex34Net2 : ReactionNet 4 3 :=
  ![⟨![1, 0, 0, 0], ![0, 1, 0, 1]⟩,
    ⟨![1, 0, 0, 0], ![0, 0, 2, 0]⟩,
    ⟨![1, 0, 0, 0], ![0, 0, 0, 2]⟩]

/-- Verbatim printed diffusion matrix for `R` in Example 3.4 (L459-L463), containing `-α₃` at `(0, 3)`. -/
def ex34PrintedMat1 (α₁ α₂ α₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![α₁ + α₂ + α₃, -α₁ - 2 * α₂, -α₁, -α₃;
     -α₁ - 2 * α₂, α₁ + 4 * α₂, α₁, 0;
     -α₁, α₁, α₁, 0;
     -2 * α₃, 0, 0, 4 * α₃]

/-- Verbatim printed diffusion matrix for `R'` in Example 3.4 (L473-L477), containing `-α₁ - 2α₂`
    at `(0, 3)` and `(3, 0)` and `α₂ + 4α₃` at `(3, 3)`. -/
def ex34PrintedMat2 (α₁ α₂ α₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![α₁ + α₂ + α₃, -α₁, -2 * α₂, -α₁ - 2 * α₂;
     -α₁, α₁, 0, α₁;
     -2 * α₂, 0, 4 * α₂, 0;
     -α₁ - 2 * α₂, α₁, 0, α₂ + 4 * α₃]

/-- Motivating gene-expression network Eq. (1.1) (L245): `∅ ⇌ S₁`, `S₂ → ∅`, `S₁ → S₁ + S₂`. -/
def eqGeneNet : ReactionNet 2 4 :=
  ![⟨![0, 0], ![1, 0]⟩,
    ⟨![1, 0], ![0, 0]⟩,
    ⟨![0, 1], ![0, 0]⟩,
    ⟨![1, 0], ![1, 1]⟩]

/-! ### Five Main Formal Statements -/

/-- Statement 1: Multivariable monomial independence on nonempty open sets (Lemma 7.2, L927-L936),
    3-way reaction-identifiability characterization (Theorem 3.3(1) L396-L401 & Theorem 5.6
    L764-L777), ODE-to-SDE identifiability hierarchy (Lemma 5.7 L785-L791), subnetwork
    non-identifiability inheritance (Lemma 5.8 L815-L820), strict separation via the cancer
    birth-death network (Example 5.8 L796-L808), and Example 1.1/5.4 non-identifiability (L264-L269). -/
def StatementReactionIdentifiabilityEquiv : Prop :=
  (∀ (n : ℕ) (Y : Finset (Complex n)) (c : Complex n → ℝ) (U : Set (Fin n → ℝ)),
    IsOpen U → U.Nonempty →
    (∀ x ∈ U, ∑ y ∈ Y, c y * monomialVal y x = 0) →
    ∀ y ∈ Y, c y = 0) ∧
  (∀ (n d : ℕ) (net : ReactionNet n d),
    (GenReactionIdentifiable net ↔ LocalGenReactionIdentifiable net) ∧
    (LocalGenReactionIdentifiable net ↔ GenVecLinearIndependent net)) ∧
  (∀ (n d : ℕ) (net : ReactionNet n d),
    OdeReactionIdentifiable net → GenReactionIdentifiable net) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂)
    (ι : Fin d₁ → Fin d₂),
    Function.Injective ι → (∀ r, net₂ (ι r) = net₁ r) →
    ¬ GenReactionIdentifiable net₁ → ¬ GenReactionIdentifiable net₂) ∧
  (GenReactionIdentifiable exCancerBDNet ∧ ¬ OdeReactionIdentifiable exCancerBDNet) ∧
  (¬ GenReactionIdentifiable ex11Net ∧
    ∀ s : ℝ, 0 < s →
      cleDrift ex11Net ![1, 4, 1, 2] ![s] 0 = 12 - s ∧
      cleDiffusion ex11Net ![1, 4, 1, 2] ![s] 0 0 = s + 26 ∧
      cleDrift ex11Net ![4, 1, 1, 1] ![s] 0 = 12 - s ∧
      cleDiffusion ex11Net ![4, 1, 1, 1] ![s] 0 0 = s + 26)

/-- Statement 2: Strict diffusion-trace positivity (Remark 5.11 L855-L859, L975), exact
    generator confoundability equivalence (Theorem 5.9 L836-L838), ODE-to-SDE unconfoundability
    & common-reaction preservation (Lemmas 5.12-5.13 L862-L871), Example 5.10 (L842-L853),
    and Published Erratum #1 refuting the verbatim `∀ y` quantifier in Theorem 3.3(2) (L404)
    together with the corrected `∃ y` unconfoundability equivalence. -/
def StatementConfoundabilityAndThm33Erratum : Prop :=
  (∀ (n d : ℕ) (net : ReactionNet n d), NontrivialNet net →
    ∀ (y : Complex n), IsSource net y →
      ∀ p ∈ genCone net y, 0 < Matrix.trace p.2) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂),
    NontrivialNet net₁ → NontrivialNet net₂ →
    (GenConfoundable net₁ net₂ ↔
      (∀ y, IsSource net₁ y ↔ IsSource net₂ y) ∧
      (∀ y, IsSource net₁ y → (genCone net₁ y ∩ genCone net₂ y).Nonempty))) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂),
    ¬ OdeConfoundable net₁ net₂ → ¬ GenConfoundable net₁ net₂) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂) (r₀ : Reaction n),
    GenConfoundable net₁ net₂ →
    GenConfoundable (Fin.cons r₀ net₁) (Fin.cons r₀ net₂)) ∧
  (GenConfoundable ex510Net1 ex510Net2 ∧
    ∀ s : ℝ, 0 < s →
      cleDrift ex510Net1 ![5, 1, 1] ![s] 0 = 9 - s ∧
      cleDiffusion ex510Net1 ![5, 1, 1] ![s] 0 0 = s + 21 ∧
      cleDrift ex510Net2 ![3, 1, 1] ![s] 0 = 9 - s ∧
      cleDiffusion ex510Net2 ![3, 1, 1] ![s] 0 0 = s + 21) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂),
    NontrivialNet net₁ → NontrivialNet net₂ →
    (¬ GenConfoundable net₁ net₂ ↔
      (¬ ∀ y, IsSource net₁ y ↔ IsSource net₂ y) ∨
      ∃ y, IsSource net₁ y ∧ genCone net₁ y ∩ genCone net₂ y = ∅)) ∧
  (¬ GenConfoundable erratumThm33Net1 erratumThm33Net2 ∧
    (∀ y, IsSource erratumThm33Net1 y ↔ IsSource erratumThm33Net2 y) ∧
    IsSource erratumThm33Net1 ![0] ∧
    (genCone erratumThm33Net1 ![0] ∩ genCone erratumThm33Net2 ![0]).Nonempty)

/-- Statement 3: Exact linear conjugacy characterization under `G = D P` generalizing
    Proposition 3.7 (L550-L564, Eq. 3.4-3.6) and correcting Theorem 3.6 (L535-L546),
    ODE non-conjugacy implication (Lemma 3.10 L588-L591), Published Erratum #2 refuting
    Example 3.9's claimed `α' = α` (proving `c₁ = 2 ∧ α' = 2 α` is necessary and sufficient),
    and Published Erratum #3 refuting L537 (all complexes vs source complexes) and L540/L544
    (unpermuted `Cone^G_{R'}(y)` via the 2-species swap). -/
def StatementLinearConjugacyAndErrata : Prop :=
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂)
    (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    NontrivialNet net₁ → NontrivialNet net₂ → PosVec c →
    ((∃ κ₁ κ₂, PosVec κ₁ ∧ PosVec κ₂ ∧ LinearlyConjugatedRates c σ net₁ κ₁ net₂ κ₂) ↔
      (∀ y, IsSource net₁ y ↔ IsSource net₂ (permComplex σ y)) ∧
      (∀ y, IsSource net₁ y →
        (genCone net₁ y ∩ genConeTransformed c σ net₂ (permComplex σ y)).Nonempty))) ∧
  (∀ (n d₁ d₂ : ℕ) (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂)
    (c : Fin n → ℝ) (κ₁ : Fin d₁ → ℝ) (β : Fin d₂ → ℝ),
    PosVec c → PosVec κ₁ → PosVec β →
    (∀ y, IsSource net₁ y ↔ IsSource net₂ y) →
    (∀ y : Complex n,
      (fun i => ∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) =
      (linConjMatrix c 1).mulVec
        (fun i => ∑ r : Fin d₂, if (net₂ r).src = y then β r * reactionVec (net₂ r) i else 0) ∧
      Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
        κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
      linConjMatrix c 1 *
        Matrix.of (fun i j => ∑ r : Fin d₂, if (net₂ r).src = y then
          β r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) *
        (linConjMatrix c 1).transpose) →
    LinearlyConjugatedRates c 1 net₁ κ₁ net₂ (fun r => β r * monomialVal (net₂ r).src c)) ∧
  (∀ α α' c₁ : ℝ, 0 < α → 0 < α' → 0 < c₁ →
    (LinearlyConjugatedRates ![c₁] 1 exLinConjNet1 ![α] exLinConjNet2 ![α'] ↔
      c₁ = 2 ∧ α' = 2 * α)) ∧
  (∀ α c₁ : ℝ, 0 < α → 0 < c₁ →
    ¬ LinearlyConjugatedRates ![c₁] 1 exLinConjNet1 ![α] exLinConjNet2 ![α]) ∧
  (IsComplex exLinConjNet1 ![3] ∧ ¬ IsComplex exLinConjNet2 (permComplex 1 ![3])) ∧
  (LinearlyConjugatedRates ![1, 1] (Equiv.swap 0 1) erratumSwapNet1 ![1] erratumSwapNet2 ![1] ∧
    genCone erratumSwapNet1 ![1, 0] ∩
      genConeTransformed ![1, 1] (Equiv.swap 0 1) erratumSwapNet2 ![1, 0] = ∅)

/-- Statement 4: Special reaction-identifiable classes (Section 4.1 L596-L614: arbitrary `n`-species
    `k`-unary networks, exact `≤ 2` outgoing-reactions characterization for simple 1-species RNs,
    and distinct-source networks), Counterexample 4.1 (L623-L648), and Published Erratum #4
    refuting L647's claim that removing `X → 4X + 3Y` makes the network ODE reaction-identifiable. -/
def StatementSpecialClassesAndEx41Erratum : Prop :=
  (∀ (n d : ℕ) (k : Fin n → ℕ) (net : ReactionNet n d),
    (∀ i, 0 < k i) → Function.Injective net → (∀ r, IsKUnaryReaction k (net r)) →
    OdeReactionIdentifiable net ∧ GenReactionIdentifiable net) ∧
  (∀ (d : ℕ) (net : ReactionNet 1 d),
    Function.Injective net → NontrivialNet net →
    (GenReactionIdentifiable net ↔
      ∀ y : Complex 1, Fintype.card {r : Fin d // (net r).src = y} ≤ 2)) ∧
  (∀ (n d : ℕ) (net : ReactionNet n d),
    NontrivialNet net → Function.Injective (fun r => (net r).src) →
    OdeReactionIdentifiable net ∧ GenReactionIdentifiable net) ∧
  (¬ GenReactionIdentifiable ex41Net ∧
    ∀ x y : ℝ, 0 < x → 0 < y →
      cleDrift ex41Net ![2, 7, 5] ![x, y] = ![31 * x, 31 * x] ∧
      cleDrift ex41Net ![5, 4, 6] ![x, y] = ![31 * x, 31 * x] ∧
      cleDiffusion ex41Net ![2, 7, 5] ![x, y] = !![75 * x, 75 * x; 75 * x, 75 * x] ∧
      cleDiffusion ex41Net ![5, 4, 6] ![x, y] = !![75 * x, 75 * x; 75 * x, 75 * x]) ∧
  (GenReactionIdentifiable ex41ReducedNet ∧
    ¬ OdeReactionIdentifiable ex41ReducedNet ∧
    ∀ x y : ℝ, 0 < x → 0 < y →
      cleDrift ex41ReducedNet ![3, 1] ![x, y] = ![5 * x, 5 * x] ∧
      cleDrift ex41ReducedNet ![1, 2] ![x, y] = ![5 * x, 5 * x])

/-- Statement 5: Example 3.4 (Craciun-Pantea Fig. 3, L413-L481) proving ODE confoundability vs
    SDE unconfoundability, Published Erratum #5 auditing all 4 diffusion-matrix entry errors
    at L459/L473/L476 (including asymmetry of printed `B_R`), and ODE + SDE reaction-identifiability
    of the motivating gene-expression network Eq. (1.1) (L245). -/
def StatementExample34ConfoundabilityAndMatrixErrata : Prop :=
  (OdeConfoundable ex34Net1 ex34Net2 ∧
    ∀ x : Fin 4 → ℝ, PosVec x →
      cleDrift ex34Net1 ![2 / 9, 1 / 6, 11 / 18] x =
        ![-(x 0), (5 / 9) * x 0, (2 / 9) * x 0, (11 / 9) * x 0] ∧
      cleDrift ex34Net2 ![5 / 9, 1 / 9, 1 / 3] x =
        ![-(x 0), (5 / 9) * x 0, (2 / 9) * x 0, (11 / 9) * x 0]) ∧
  ¬ GenConfoundable ex34Net1 ex34Net2 ∧
  (∀ α₁ α₂ α₃ : ℝ, 0 < α₁ → 0 < α₂ → 0 < α₃ →
    let B1 := cleDiffusion ex34Net1 ![α₁, α₂, α₃] ![1, 1, 1, 1]
    let B2 := cleDiffusion ex34Net2 ![α₁, α₂, α₃] ![1, 1, 1, 1]
    B1 = B1.transpose ∧
    B1 0 3 = -2 * α₃ ∧
    ex34PrintedMat1 α₁ α₂ α₃ ≠ (ex34PrintedMat1 α₁ α₂ α₃).transpose ∧
    B1 0 3 - ex34PrintedMat1 α₁ α₂ α₃ 0 3 = -α₃ ∧
    B2 = B2.transpose ∧
    B2 0 3 = -α₁ - 2 * α₃ ∧
    B2 3 0 = -α₁ - 2 * α₃ ∧
    B2 3 3 = α₁ + 4 * α₃ ∧
    B2 0 3 - ex34PrintedMat2 α₁ α₂ α₃ 0 3 = 2 * (α₂ - α₃) ∧
    B2 3 0 - ex34PrintedMat2 α₁ α₂ α₃ 3 0 = 2 * (α₂ - α₃) ∧
    B2 3 3 - ex34PrintedMat2 α₁ α₂ α₃ 3 3 = α₁ - α₂) ∧
  (OdeReactionIdentifiable eqGeneNet ∧ GenReactionIdentifiable eqGeneNet)

theorem nonvacuous :
    ∃ α c₁ : ℝ, 0 < α ∧ 0 < c₁ ∧
      cleDrift ex11Net ![1, 4, 1, 2] ![1] 0 = 11 ∧
      cleDiffusion ex11Net ![1, 4, 1, 2] ![1] 0 0 = 27 ∧
      c₁ = 2 ∧ 2 * α = 2 := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_, ?_, rfl, by norm_num⟩
  · simp [cleDrift, ex11Net, reactionVec, monomialVal, Fin.sum_univ_four]
    norm_num
  · simp [cleDiffusion, ex11Net, reactionVec, monomialVal, Fin.sum_univ_four]
    norm_num

end BioProblems.ReactionNetworkSDEIdentifiability
