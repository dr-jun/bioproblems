import Mathlib

/-!
# Catalysis in Reaction Networks

Formal specification for Manoj Gopalkrishnan (2011),
*Bulletin of Mathematical Biology* 73(12):2962-2982
(DOI:10.1007/s11538-011-9655-3), arXiv:1006.3627 (`q-bio.MN, math.AC`).

Anchors all definitions, core theorems, biochemical examples, and four verbatim published
errata to exact lines of `CatalysisRevised2.tex`:
- Section 2 (L104-L184): Chemical reaction networks, weak reversibility, mass-action kinetics
  `dx/dt = psi(x) * A_k * Y`, stoichiometric subspace `S_G`, associated event-system `E_G`,
  and Example 2.1 ODE erratum (`L171-L182`: printed `-k_{3,4} y^3` vs exact `-3 k_{3,4} y^3`).
- Section 3 (L191-L275): Event-graph `G_bar`, catalytic networks (Def. 3.2, L238-L240),
  Lemma 3.1 (`lem:evtgraph`, L252-L264), Lemma 3.2 (`lem:saturated`, L268-L275),
  Example 3.2 (`L197-L204`) refuting the `L272` single-edge saturation generating-set erratum,
  and Example 3.3 (`L216-L224`) parallel-leakage non-catalytic network.
- Section 4 (L302-L440): Siphons and critical siphons (Def. 4.2, L302-L304), Qian-Winfree
  synthetic DNA seesaw gate (`Seesaw1`, L318-L336, noting `L321` omits `fuel` when counting
  five species), Main Theorem 4.1 (`thm:norelsiph`, L340-L342, L434-L440), Lemma 4.3
  (`lem:samesiphons`, L366-L375), Lemma 4.4 (`lem:linal`, L381-L388) with `L385` `z_1`
  indexing erratum, and Lemma 4.5 (`lem:relsiph`, L396-L407).
- Section 5 (L452-L506): Lemma 5.1 (`lem:primesat`, L452-L457), Theorem 5.1 (`thm:primesat`,
  L459-L464), Atomic networks (Def. 5.1, L478-L480), Lemma 5.3 (`atomicisprime`, L484-L495),
  and Example 5.1 (`ex:constructive`, L501-L503).
- Section 6 (L510-L560): Example 6.1 (`example4`, L512-L519), strictly catalytic networks
  (Def. 6.1, L523-L525) refuting the `L527` reversed implication ("every catalytic network is
  strictly catalytic"), autocatalytic networks (Def. 6.2, L537-L545), and Example 6.3
  (`L547-L554`) two-species mutual autocatalysis.
-/

namespace BioProblems.CatalysisReactionNetworks

/-- A chemical reaction network (CRN) with `s` species and `n` complexes (Def. 2.1, L104-L120). -/
structure CRN (s n : ℕ) where
  /-- Complex-by-species stoichiometry matrix `Y` (row `i` is `y_i`, L120). -/
  Y : Fin n → Fin s → ℕ
  /-- Directed reaction edges `E(G) ⊆ V × V` (L109). -/
  edge : Fin n → Fin n → Prop

/-- Weakly-reversible CRN: every directed edge lies on a directed return path (L102, L112). -/
def IsWeaklyReversible {s n : ℕ} (G : CRN s n) : Prop :=
  ∀ i j : Fin n, G.edge i j → Relation.ReflTransGen G.edge j i

/-- Underlying undirected CRN `U_G` obtained by symmetrizing all edges (Notation 2.1(6), L124). -/
def undirectedCRN {s n : ℕ} (G : CRN s n) : CRN s n where
  Y := G.Y
  edge := fun i j => G.edge i j ∨ G.edge j i

/-- Convert a finite exponent vector `Fin s → ℕ` to a `Finsupp` exponent for `MvPolynomial`. -/
noncomputable def toExp {s : ℕ} (v : Fin s → ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

/-- Monic monomial `∏_i x_i^{v_i}` in `ℝ[x_1, ..., x_s]` (Notation 2.1(5), L123). -/
noncomputable def monom {s : ℕ} (v : Fin s → ℕ) : MvPolynomial (Fin s) ℝ :=
  MvPolynomial.monomial (toExp v) 1

/-- Coordinatewise gcd exponent vector `gcd(M, N)` (L239). -/
def monomGcd {s : ℕ} (u v : Fin s → ℕ) : Fin s → ℕ :=
  fun i => min (u i) (v i)

/-- Exponent vector of `M / gcd(M, N)` (L239). -/
def monomDivGcd {s : ℕ} (u v : Fin s → ℕ) : Fin s → ℕ :=
  fun i => u i - min (u i) (v i)

/-- Directed edge `(N * psi_i, N * psi_j)` in the event-graph `G_bar` (Def. 3.1, L228-L230). -/
def EventEdge {s n : ℕ} (G : CRN s n) (u v : Fin s → ℕ) : Prop :=
  ∃ (r : Fin s → ℕ) (i j : Fin n), G.edge i j ∧ u = r + G.Y i ∧ v = r + G.Y j

/-- Path-connectivity in the event-graph `G_bar` (Def. 3.1-3.2, L228-L240). -/
def EventReach {s n : ℕ} (G : CRN s n) : (Fin s → ℕ) → (Fin s → ℕ) → Prop :=
  Relation.ReflTransGen (EventEdge G)

/-- Associated event-system ideal `(E_G) ⊆ ℝ[x_1, ..., x_s]` (Def. 2.5, L151-L161). -/
noncomputable def eventIdeal {s n : ℕ} (G : CRN s n) : Ideal (MvPolynomial (Fin s) ℝ) :=
  Ideal.span { p | ∃ i j : Fin n, G.edge i j ∧ p = monom (G.Y i) - monom (G.Y j) }

/-- Product of all variables `x_1 * x_2 * ... * x_s` (L269). -/
noncomputable def prodAllVars (s : ℕ) : MvPolynomial (Fin s) ℝ :=
  ∏ i : Fin s, MvPolynomial.X i

/-- Ideal saturation `I : f^∞ = {g | ∃ k > 0, f^k * g ∈ I}` (L266). -/
def idealSaturation {R : Type*} [CommRing R] (I : Ideal R) (f : R) : Ideal R where
  carrier := { g | ∃ k : ℕ, 0 < k ∧ f ^ k * g ∈ I }
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    intro a b ⟨k1, hk1, h1⟩ ⟨k2, hk2, h2⟩
    refine ⟨k1 + k2, by omega, ?_⟩
    have hsplit : f ^ (k1 + k2) * (a + b) =
        f ^ k2 * (f ^ k1 * a) + f ^ k1 * (f ^ k2 * b) := by
      rw [pow_add]
      ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  smul_mem' := by
    intro c x ⟨k, hk, hx⟩
    refine ⟨k, hk, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact I.mul_mem_left c hx

/-- Saturation of `I` with respect to `x_1 * ... * x_s` (Lemma 3.2, L269). -/
noncomputable def saturateByProd {s : ℕ} (I : Ideal (MvPolynomial (Fin s) ℝ)) :
    Ideal (MvPolynomial (Fin s) ℝ) :=
  idealSaturation I (prodAllVars s)

/-- Verbatim single-edge saturate ideal claimed in L272:
    `<(N - M) / gcd(M, N) | (M, N) ∈ E(G_bar)>`. -/
noncomputable def edgeSaturateIdeal {s n : ℕ} (G : CRN s n) : Ideal (MvPolynomial (Fin s) ℝ) :=
  Ideal.span { p | ∃ u v : Fin s → ℕ, EventEdge G u v ∧
    p = monom (monomDivGcd v u) - monom (monomDivGcd u v) }

/-- Catalytic weakly-reversible CRN (Def. 3.2, L238-L240). -/
def IsCatalytic {s n : ℕ} (G : CRN s n) : Prop :=
  ∃ M N : Fin s → ℕ, EventReach G M N ∧
    ¬ EventReach G (monomDivGcd M N) (monomDivGcd N M)

/-- Strictly catalytic weakly-reversible CRN (Def. 6.1, L523-L525). -/
def IsStrictlyCatalytic {s n : ℕ} (G : CRN s n) : Prop :=
  ∃ M N : Fin s → ℕ, EventReach G M N ∧
    ∀ k : ℕ, 0 < k → ¬ EventReach G (k • monomDivGcd M N) (k • monomDivGcd N M)

/-- Autocatalytic weakly-reversible CRN (Def. 6.2, L537-L543). -/
def IsAutocatalytic {s n : ℕ} (G : CRN s n) : Prop :=
  ∃ (i : Fin s) (a : ℕ) (M N : Fin s → ℕ),
    0 < a ∧
    M i = 0 ∧
    monom (a • Pi.single i 1) * (monom M - monom (Pi.single i 1 + N)) ∈ eventIdeal G ∧
    ∀ k : ℕ, 0 < k →
      monom (k • M) - monom (k • (Pi.single i 1 + N)) ∉ eventIdeal G

/-- Siphon of a CRN `G` (Def. 4.2, L302-L304). -/
def IsSiphon {s n : ℕ} (G : CRN s n) (Z : Finset (Fin s)) : Prop :=
  Z.Nonempty ∧
  ∀ i j : Fin n, G.edge i j →
    (∃ k ∈ Z, 0 < G.Y j k) → (∃ l ∈ Z, 0 < G.Y i l)

/-- Stoichiometric subspace `S_G = span{y_j - y_i | (i, j) ∈ E(G)}` (Def. 2.3, L137-L139). -/
noncomputable def stoichSubspace {s n : ℕ} (G : CRN s n) : Submodule ℝ (Fin s → ℝ) :=
  Submodule.span ℝ { v | ∃ i j : Fin n, G.edge i j ∧
    v = fun k => (G.Y j k : ℝ) - (G.Y i k : ℝ) }

/-- The invariant polyhedron `(z + S) ∩ ℝ_{>=0}^s` intersects the positive orthant `ℝ_{>0}^s` (L144). -/
def IntersectsPosOrthant {s : ℕ} (S : Submodule ℝ (Fin s → ℝ)) (z : Fin s → ℝ) : Prop :=
  ∃ b : Fin s → ℝ, (∀ k, 0 < b k) ∧ b - z ∈ S

/-- Critical siphon of a CRN `G` (Def. 4.2, L302-L304). -/
def IsCriticalSiphon {s n : ℕ} (G : CRN s n) (Z : Finset (Fin s)) : Prop :=
  IsSiphon G Z ∧
  ∃ z : Fin s → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, k ∈ Z ↔ z k = 0) ∧
    IntersectsPosOrthant (stoichSubspace G) z

/-- Real variety `V_ℝ(E_G)` (L390). -/
def InRealVariety {s n : ℕ} (G : CRN s n) (α : Fin s → ℝ) : Prop :=
  ∀ p ∈ eventIdeal G, MvPolynomial.eval α p = 0

/-- `Z`-siphon-point `α ∈ V_ℝ(E_G) ∩ ℝ_{>=0}^s` (Def. 4.3, L392-L394). -/
def IsSiphonPoint {s n : ℕ} (G : CRN s n) (Z : Finset (Fin s)) (α : Fin s → ℝ) : Prop :=
  Z.Nonempty ∧ (∀ k, 0 ≤ α k) ∧ InRealVariety G α ∧ (∀ k, k ∈ Z ↔ α k = 0)

/-- Critical `Z`-siphon-point (Def. 4.3, L392-L394). -/
def IsCriticalSiphonPoint {s n : ℕ} (G : CRN s n) (Z : Finset (Fin s)) (α : Fin s → ℝ) : Prop :=
  IsSiphonPoint G Z α ∧ IntersectsPosOrthant (stoichSubspace G) α

/-- Atom of a weakly-reversible CRN: species `x_i` isolated in `G_bar` (Def. 5.1, L478-L480). -/
def IsAtom {s n : ℕ} (G : CRN s n) (i : Fin s) : Prop :=
  ∀ u : Fin s → ℕ, EventReach G (Pi.single i 1) u → u = Pi.single i 1

/-- Atomic monomial: every species appearing with positive exponent is an atom (Def. 5.1, L479). -/
def IsAtomicMonomial {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ) : Prop :=
  ∀ i : Fin s, 0 < u i → IsAtom G i

/-- Atomic CRN: every connected component of `G_bar` contains a unique atomic monomial (L479). -/
def IsAtomic {s n : ℕ} (G : CRN s n) : Prop :=
  ∀ u : Fin s → ℕ, ∃! a : Fin s → ℕ, IsAtomicMonomial G a ∧ EventReach G u a

/-! ### Concrete Benchmark Networks and Mass-Action Matrices from `CatalysisRevised2.tex` -/

/-- Example 2.1 (L171-L181): monomial row vector `psi(x, y) = (x*y^2, x^4, y^3, 1)`. -/
def ex21Psi (x y : ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![x * y ^ 2, x ^ 4, y ^ 3, 1]

/-- Example 2.1 (L171-L176): negative Laplacian `A_k` for the 4-complex cycle. -/
def ex21Ak (k12 k23 k34 k41 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-k12, k12, 0, 0;
     0, -k23, k23, 0;
     0, 0, -k34, k34;
     k41, 0, 0, -k41]

/-- Example 2.1 (L176-L181): stoichiometry matrix `Y` for `(xy^2, x^4, y^3, 1)`. -/
def ex21Y : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 2; 4, 0; 0, 3; 0, 0]

/-- Example 2.1 exact mass-action ODE `psi(x) * A_k * Y` (L131, L171-L181). -/
def ex21ODE (k12 k23 k34 k41 x y : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  ex21Psi x y * ex21Ak k12 k23 k34 k41 * ex21Y

/-- Printed `dy/dt` in Example 2.1 (L182): erroneously omits factor 3 on `-k_{3,4} y^3`. -/
def ex21PrintedYdot (k12 k23 k34 k41 x y : ℝ) : ℝ :=
  -2 * k12 * x * y ^ 2 + 3 * k23 * x ^ 4 - k34 * y ^ 3 + 2 * k41

/-- Example 3.2 (L197-L204): `x + y <-> p`, `p + q <-> x + z` on `(x, y, p, q, z)`. -/
def ex32CRN : CRN 5 4 where
  Y := ![
    ![1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 1]
  ]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

/-- Example 3.3 (L216-L224): `x <-> p`, `y <-> q`, `x + y + w <-> p + q + w` on `(x, y, p, q, w)`. -/
def ex33CRN : CRN 5 6 where
  Y := ![
    ![1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0],
    ![1, 1, 0, 0, 1],
    ![0, 0, 1, 1, 1]
  ]
  edge := fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)

/-- Example 4.2 (`Seesaw1`, L321-L325): 6-species DNA seesaw gate on
    `(gate:output, input, gate:input, output, fuel, gate:fuel)` (L321 omits `fuel` in count). -/
def seesaw6CRN : CRN 6 4 where
  Y := ![
    ![1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 0, 0, 1]
  ]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

/-- Example 4.2 (`Seesaw1`, L333): 5-species self-amplifying seesaw gate (`output = input`) on
    `(gate:output, input, gate:input, fuel, gate:fuel)`. -/
def seesawAuto5CRN : CRN 5 4 where
  Y := ![
    ![1, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 1]
  ]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

/-- Example 5.1 (`ex:constructive`, L501-L503): `x <-> 2x`. -/
def ex51ConstructiveCRN : CRN 1 2 where
  Y := ![![1], ![2]]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

/-- Example 6.1 (`example4`, L512-L519): `2x <-> 0`, `x + y <-> y` on `(x, y)`. -/
def ex61CRN : CRN 2 4 where
  Y := ![
    ![2, 0],
    ![0, 0],
    ![1, 1],
    ![0, 1]
  ]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

/-- Example 6.3 (L547-L554): two-species mutual autocatalysis `y <-> 2x`, `2y <-> x` on `(x, y)`. -/
def ex63CRN : CRN 2 4 where
  Y := ![
    ![0, 1],
    ![2, 0],
    ![0, 2],
    ![1, 0]
  ]
  edge := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

/-! ### Five Core Formal Statements -/

/-- Statement 1 (Section 3: Lemma 3.1 `lem:evtgraph` L252-L264, Lemma 3.2 `lem:saturated`
    L268-L275, and Published Erratum #2 at L272 on Example 3.2 L197-L204):
    For any weakly-reversible CRN `G`:
    (1) `M - N ∈ (E_G) ↔ EventReach G M N`;
    (2) `G` is catalytic iff `(E_G) < (E_G) : (x_1 ... x_s)^∞`;
    (3) For Example 3.2 (`x+y <-> p, p+q <-> x+z`), the single-edge saturate ideal claimed in L272
        equals `(E_G)` itself and misses `yq - z ∈ (E_G) : (xypqz)^∞`, refuting the L272 claim. -/
def StatementEventGraphAndSaturation : Prop :=
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    ∀ M N : Fin s → ℕ, monom M - monom N ∈ eventIdeal G ↔ EventReach G M N) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    (IsCatalytic G ↔ eventIdeal G < saturateByProd (eventIdeal G))) ∧
  (IsWeaklyReversible ex32CRN ∧
    edgeSaturateIdeal ex32CRN = eventIdeal ex32CRN ∧
    monom ![0, 1, 0, 1, 0] - monom ![0, 0, 0, 0, 1] ∈ saturateByProd (eventIdeal ex32CRN) ∧
    monom ![0, 1, 0, 1, 0] - monom ![0, 0, 0, 0, 1] ∉ edgeSaturateIdeal ex32CRN)

/-- Statement 2 (Section 4: Lemma 4.3 `lem:samesiphons` L366-L375, Lemma 4.4 `lem:linal`
    L381-L388 with Published Erratum #3 at L385, and Lemma 4.5 `lem:relsiph` L396-L407):
    (1) Weakly-reversible `G` and `U_G` share the exact same siphons and critical siphons;
    (2) Support-indicator projection lemma: if `z ∈ (b + S) ∩ ℝ_{>=0}^s` with `b > 0`,
        then its `{0,1}` support indicator `α` lies in an invariant polyhedron meeting `ℝ_{>0}^s`;
    (3) Refutation of the printed L385 bound `|λ (b_i - z_1)| < 1` (using `z_1` instead of `z_i`):
        at `b = (1, 1)`, `z = (1, 10)`, `λ = 1`, `|λ (b_i - z_0)| < 1` holds for all `i`, yet
        `α_1 + λ (b_1 - z_1) = -8 < 0`;
    (4) For weakly-reversible `G` and nonempty `Z`, `Z` is a (critical) siphon iff there exists
        a (critical) `Z`-siphon-point `α ∈ V_ℝ(E_G) ∩ ℝ_{>=0}^s`. -/
def StatementSiphonEquivalenceAndLinalAudit : Prop :=
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    ∀ Z : Finset (Fin s),
      (IsSiphon G Z ↔ IsSiphon (undirectedCRN G) Z) ∧
      (IsCriticalSiphon G Z ↔ IsCriticalSiphon (undirectedCRN G) Z)) ∧
  (∀ {s : ℕ} (S : Submodule ℝ (Fin s → ℝ)) (b z : Fin s → ℝ),
    (∀ i, 0 < b i) → (∀ i, 0 ≤ z i) → z - b ∈ S →
    let α : Fin s → ℝ := fun i => if 0 < z i then 1 else 0
    IntersectsPosOrthant S α) ∧
  (let b : Fin 2 → ℝ := ![1, 1]
   let z : Fin 2 → ℝ := ![1, 10]
   let α : Fin 2 → ℝ := fun i => if 0 < z i then 1 else 0
   let lam : ℝ := 1
   (∀ i : Fin 2, 0 < b i) ∧ (∀ i : Fin 2, 0 ≤ z i) ∧ 0 < lam ∧
   (∀ i : Fin 2, |lam * (b i - z 0)| < 1) ∧
   α 1 + lam * (b 1 - z 1) = -8 ∧ α 1 + lam * (b 1 - z 1) < 0) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    ∀ Z : Finset (Fin s),
      (IsSiphon G Z ↔ ∃ α, IsSiphonPoint G Z α) ∧
      (IsCriticalSiphon G Z ↔ ∃ α, IsCriticalSiphonPoint G Z α))

/-- Statement 3 (Section 4 & 6: Main Theorem 4.1 `thm:norelsiph` L340-L342, L434-L440,
    Strict Catalysis Strengthening L523-L528, Autocatalysis Implication L545, and
    Published Erratum #4 at L527 via Example 6.1 `example4` L512-L519):
    (1) Every weakly-reversible CRN admitting a critical siphon is strictly catalytic, hence catalytic;
    (2) Every strictly catalytic CRN is catalytic, and every autocatalytic weakly-reversible CRN
        is strictly catalytic;
    (3) Example 6.1 (`2x <-> 0, x + y <-> y`) is weakly-reversible, catalytic, NOT strictly
        catalytic (refuting the printed L527 claim "every catalytic network is strictly catalytic"),
        and admits no critical siphons (disproving the converse of Theorem 4.1). -/
def StatementCriticalSiphonCatalysisAndStrictHierarchy : Prop :=
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    (∃ Z : Finset (Fin s), IsCriticalSiphon G Z) →
    IsStrictlyCatalytic G ∧ IsCatalytic G) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsStrictlyCatalytic G → IsCatalytic G) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G →
    IsAutocatalytic G → IsStrictlyCatalytic G) ∧
  (IsWeaklyReversible ex61CRN ∧
    IsCatalytic ex61CRN ∧
    ¬ IsStrictlyCatalytic ex61CRN ∧
    ∀ Z : Finset (Fin 2), ¬ IsCriticalSiphon ex61CRN Z)

/-- Statement 4 (Section 5: Lemma 5.1 `lem:primesat` L452-L457, Theorem 5.1 `thm:primesat`
    L459-L464, Lemma 5.3 `atomicisprime` L484-L495, and Example 5.1 `ex:constructive` L501-L503):
    (1) For any prime ideal `I ⊆ ℝ[x_1, ..., x_s]` and `f ∉ I`, `I = I : f^∞`;
    (2) If `(E_G)` is prime for a weakly-reversible CRN `G`, then `G` is non-catalytic and has
        no critical siphons;
    (3) If a weakly-reversible CRN `G` is atomic, then `(E_G)` is prime, hence `G` is non-catalytic
        and has no critical siphons;
    (4) Constructive Example 5.1 (`x <-> 2x`) is weakly-reversible, has non-prime `(E_G)`,
        is autocatalytic, and admits `{0}` as a critical siphon. -/
def StatementAtomsPrimeIdealsAndNonCatalysis : Prop :=
  (∀ {s : ℕ} (I : Ideal (MvPolynomial (Fin s) ℝ)) (f : MvPolynomial (Fin s) ℝ),
    I.IsPrime → f ∉ I → I = idealSaturation I f) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G → (eventIdeal G).IsPrime →
    ¬ IsCatalytic G ∧ ∀ Z : Finset (Fin s), ¬ IsCriticalSiphon G Z) ∧
  (∀ {s n : ℕ} (G : CRN s n), IsWeaklyReversible G → IsAtomic G →
    (eventIdeal G).IsPrime ∧ ¬ IsCatalytic G ∧ ∀ Z : Finset (Fin s), ¬ IsCriticalSiphon G Z) ∧
  (IsWeaklyReversible ex51ConstructiveCRN ∧
    ¬ (eventIdeal ex51ConstructiveCRN).IsPrime ∧
    IsAutocatalytic ex51ConstructiveCRN ∧
    IsCriticalSiphon ex51ConstructiveCRN {0})

/-- Statement 5 (Sections 2, 3, 4 & 6: Example 2.1 Mass-Action ODE & Published Erratum #1 L171-L182,
    Example 3.3 Parallel-Leakage Non-Catalysis L216-L224, Example 4.2 Qian-Winfree Synthetic DNA
    Seesaw Gate L318-L336, and Example 6.3 Two-Species Mutual Autocatalysis L547-L554):
    (1) Exact Example 2.1 ODE equals `(3 k12 x y^2 - 4 k23 x^4 + k41, -2 k12 x y^2 + 3 k23 x^4 - 3 k34 y^3 + 2 k41)`,
        differing from the printed L182 `dy/dt` (`-k34 y^3`) by `-2 k34 y^3 ≠ 0` when `k34 > 0, y > 0`;
    (2) Example 3.3 (`x <-> p, y <-> q, x+y+w <-> p+q+w`) is weakly-reversible and non-catalytic;
    (3) 6-species DNA seesaw gate (`Seesaw1`) is weakly-reversible and catalytic, with non-critical
        siphon `{input, gate:input}`, whereas setting `output = input` (`seesawAuto5CRN`) turns
        `{input, gate:input}` into a critical siphon and makes the network autocatalytic;
    (4) Example 6.3 (`y <-> 2x, 2y <-> x`) is weakly-reversible, has critical siphon `{x, y}`,
        and is autocatalytic. -/
def StatementBiochemicalBenchmarksAndODEAudit : Prop :=
  (∀ k12 k23 k34 k41 x y : ℝ,
    ex21ODE k12 k23 k34 k41 x y 0 0 = 3 * k12 * x * y ^ 2 - 4 * k23 * x ^ 4 + k41 ∧
    ex21ODE k12 k23 k34 k41 x y 0 1 =
      -2 * k12 * x * y ^ 2 + 3 * k23 * x ^ 4 - 3 * k34 * y ^ 3 + 2 * k41 ∧
    ex21ODE k12 k23 k34 k41 x y 0 1 - ex21PrintedYdot k12 k23 k34 k41 x y = -2 * k34 * y ^ 3 ∧
    (0 < k34 → 0 < y → ex21ODE k12 k23 k34 k41 x y 0 1 ≠ ex21PrintedYdot k12 k23 k34 k41 x y)) ∧
  (IsWeaklyReversible ex33CRN ∧ ¬ IsCatalytic ex33CRN) ∧
  (IsWeaklyReversible seesaw6CRN ∧
    IsCatalytic seesaw6CRN ∧
    IsSiphon seesaw6CRN ({1, 2} : Finset (Fin 6)) ∧
    ¬ IsCriticalSiphon seesaw6CRN ({1, 2} : Finset (Fin 6)) ∧
    IsWeaklyReversible seesawAuto5CRN ∧
    IsCriticalSiphon seesawAuto5CRN ({1, 2} : Finset (Fin 5)) ∧
    IsAutocatalytic seesawAuto5CRN) ∧
  (IsWeaklyReversible ex63CRN ∧
    IsCriticalSiphon ex63CRN ({0, 1} : Finset (Fin 2)) ∧
    IsAutocatalytic ex63CRN)

theorem nonvacuous :
    ex21ODE 1 1 1 1 1 1 0 1 = 0 ∧
    ex21PrintedYdot 1 1 1 1 1 1 = 2 ∧
    ex21ODE 1 1 1 1 1 1 0 1 ≠ ex21PrintedYdot 1 1 1 1 1 1 := by
  unfold ex21ODE ex21Psi ex21Ak ex21Y ex21PrintedYdot
  simp [Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

end BioProblems.CatalysisReactionNetworks
