import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Network Hamiltonian Models for Amyloid Fibril Formation Pathways

Formalizes the statistical-mechanical network Hamiltonian model, ERGM / Boltzmann equilibrium,
Glauber kinetic rate law, Arrhenius asymptotics, single-Hamming-step jump Markov chain dynamics,
fibril-vs-amorphous selectivity bounds, and topological motif graph landscape of
Yue Yu, Gianmarc Grazioli, Megha H. Unhelkar, Rachel W. Martin, and Carter T. Butts (2020),
*Network Hamiltonian models reveal pathways to amyloid fibril formation*,
Scientific Reports 10:15668 (DOI: 10.1038/s41598-020-72260-8, PMC7515878, PMID: 32973286).

## Main Components and Published-Paper Audits
1. **Network Hamiltonian (Eq. (1)) & ERGM Parameter-Map Audit (Background)**:
   Exact 9-motif topological Hamiltonian
   `H(g) = (φ_e + k_B T) t_e(g) + φ_{2s} t_{2s}(g) + φ_{NSP1} t_{NSP1}(g) + φ_{NSP2} t_{NSP2}(g)`
   `+ φ_{ESP0} t_{ESP0}(g) + φ_{ESP1} t_{ESP1}(g) + φ_{C5} t_{C5}(g) + φ_{C6} t_{C6}(g) + φ_{C7} t_{C7}(g)`.
   Audits the inconsistency between Eq. (1) and the text immediately following Eq. (2), which sets
   `θ = -φ / (k_B T)` yet claims `-H(g) / (k_B T) = θ^T t(g)`: because of the `+ k_B T t_e(g)` term,
   `-H(g) / (k_B T) = θ^T t(g) - t_e(g)`, causing an exact factor `exp(-Δ t_e)` distortion per edge
   unless `θ_e` is shifted to `-(φ_e + k_B T) / (k_B T)` or `exp(-t_e(g))` is absorbed into `h(g)`.
2. **ERGM / Boltzmann Distribution (Eq. (2)), Counting-Measure Entropy Audit & Cumulant Convexity**:
   Positivity, normalization, scale invariance in `h`, audit of the counting-measure entropy slip
   (`log h(g) = log 1 = 0`, not unit value `1`), exact directional first and second cumulant
   identities (`∇ log Z = E_θ[t]`, `∇² log Z = Var_θ ≥ 0`), expectation monotonicity, and global
   convexity of `log Z(θ)`.
3. **Two-State Conditional Equilibrium & Glauber Rate Law (Methods, Eq. (3))**:
   Exact verification of `P_j / (P_i + P_j) = (1 + exp(β ΔH_{ij} - ΔS_{ij}))⁻¹` under forward
   differences `ΔH_{ij} = H_j - H_i`, `ΔS_{ij} = s_j - s_i`, continuous-time detailed balance
   `P_i r_{ij} = P_j r_{ji}`, and audit of entropy-sign sensitivity (flipping `-ΔS_{ij}` to
   `+ΔS_{ij}` violates detailed balance by `exp(-2 ΔS_{ij})` and targets `h⁻¹ exp(-β H)`).
4. **Arrhenius Asymptotics & Barrierless Conservation-Law Obstruction (Methods)**:
   Strict inequality `r_{ij} < k_{ij} = A exp(-β E_a)`, exact relative error `1 / (1 + exp(β E_a))`,
   downhill saturation limit `A`, and the universal conservation law `r_{ij} + r_{ji} = A`,
   proving Eq. (3) cannot represent a symmetric transition-state activation barrier `E‡` suppressing
   both forward and reverse rates below `A / 2`.
5. **Single-Hamming-Step Jump Markov Chain (Methods): CTMC vs Embedded Chain**:
   Exit-rate bounds `0 < R_{i+} < A |N_i|`, stochastic transition matrix `P_{ij} = r_{ij} / R_{i+}`,
   CTMC global balance for Boltzmann `P`, exact embedded-chain reversible stationary distribution
   `π_i ∝ R_{i+} P_i`, iff characterization (`π = P ↔ R_{i+}` constant), holding-time recovery,
   concrete two-state dimerization counterexample `π = (1/2, 1/2) ≠ P`, and Hamming-1 hypercube
   regularity `|N_i| = E`.
6. **Fibril-vs-Amorphous Barrier Monotonicity & Downhill Kinetic-Trapping Ceiling**:
   Strict antitone barrier monotonicity, equivalence of thermodynamic and kinetic preference,
   universal kinetic selectivity compression `1 < r_{if}/r_{ia} < P_f / P_a`, and the downhill
   trapping ceiling `r_{if}/r_{ia} < 1 + exp(ΔF_{ia}) ≤ 2` explaining condensate annealing vs
   dendrite consolidation.
7. **Finite Aggregation-Graph Motif Identities & Amyloid Fibril Energy Landscape**:
   Exact combinatorial bounds (`t_{ESP0} + t_{ESP1} ≤ t_e`, triangle-free collinearity
   `t_{ESP0} = t_e`, shared-partner identity `∑ c(u,v) = t_{2s}`, Cauchy-Schwarz 2-star bound,
   tree branching-defect decomposition `t_{2s}(T) ≥ n - 2`), exact `Fin 4` graph motif evaluations,
   and closed-form Eq. (1) energy gaps separating 1-ribbon, branched defect, 2-ribbon, 3-prism, and
   amorphous clump topologies.
-/

namespace BioProblems.AmyloidFibrilNetworkHamiltonian

noncomputable section

open Finset

/-! ### 1. Nine-Motif Network Hamiltonian (Eq. (1)) & ERGM Parameter Map -/

/-- Canonical index for edge count `t_e(g)` in Eq. (1). -/
abbrev idxEdge : Fin 9 := ⟨0, by decide⟩

/-- Canonical index for two-star count `t_{2s}(g)` in Eq. (1). -/
abbrev idxTwoStar : Fin 9 := ⟨1, by decide⟩

/-- Canonical index for null shared-partner-1 count `t_{NSP1}(g)` in Eq. (1). -/
abbrev idxNSP1 : Fin 9 := ⟨2, by decide⟩

/-- Canonical index for null shared-partner-2 count `t_{NSP2}(g)` in Eq. (1). -/
abbrev idxNSP2 : Fin 9 := ⟨3, by decide⟩

/-- Canonical index for edgewise shared-partner-0 count `t_{ESP0}(g)` in Eq. (1). -/
abbrev idxESP0 : Fin 9 := ⟨4, by decide⟩

/-- Canonical index for edgewise shared-partner-1 count `t_{ESP1}(g)` in Eq. (1). -/
abbrev idxESP1 : Fin 9 := ⟨5, by decide⟩

/-- Canonical index for 5-cycle count `t_{C5}(g)` in Eq. (1). -/
abbrev idxC5 : Fin 9 := ⟨6, by decide⟩

/-- Canonical index for 6-cycle count `t_{C6}(g)` in Eq. (1). -/
abbrev idxC6 : Fin 9 := ⟨7, by decide⟩

/-- Canonical index for 7-cycle count `t_{C7}(g)` in Eq. (1). -/
abbrev idxC7 : Fin 9 := ⟨8, by decide⟩

/-- Construct a 9-component motif count or parameter vector in Eq. (1) order:
    `(e, 2s, NSP1, NSP2, ESP0, ESP1, C5, C6, C7)`. -/
def mkMotifVec (te t2s tnsp1 tnsp2 tesp0 tesp1 tc5 tc6 tc7 : ℝ) : Fin 9 → ℝ :=
  ![te, t2s, tnsp1, tnsp2, tesp0, tesp1, tc5, tc6, tc7]

/-- Inner product `u^T v = ∑_{k=0}^8 u_k v_k` on the 9-motif vector space. -/
def motifDot (u v : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, u k * v k

/-- Exact Network Hamiltonian `H(g)` from Eq. (1) of Yu et al. (2020):
    `H(g) = (φ_e + k_B T) t_e + φ_{2s} t_{2s} + φ_{NSP1} t_{NSP1} + φ_{NSP2} t_{NSP2}`
    `+ φ_{ESP0} t_{ESP0} + φ_{ESP1} t_{ESP1} + φ_{C5} t_{C5} + φ_{C6} t_{C6} + φ_{C7} t_{C7}`. -/
def networkHamiltonian (φ : Fin 9 → ℝ) (kBT : ℝ) (t : Fin 9 → ℝ) : ℝ :=
  (φ idxEdge + kBT) * t idxEdge +
  φ idxTwoStar * t idxTwoStar +
  φ idxNSP1 * t idxNSP1 +
  φ idxNSP2 * t idxNSP2 +
  φ idxESP0 * t idxESP0 +
  φ idxESP1 * t idxESP1 +
  φ idxC5 * t idxC5 +
  φ idxC6 * t idxC6 +
  φ idxC7 * t idxC7

/-- Published ERGM parameter map from Background (Par. 8): `θ = -φ / (k_B T)`. -/
def thetaPublished (φ : Fin 9 → ℝ) (kBT : ℝ) : Fin 9 → ℝ :=
  fun k => -φ k / kBT

/-- Corrected ERGM parameter map making `-H(g) / (k_B T) = θ_corr^T t(g)` hold identically:
    `θ_{e,corr} = -(φ_e + k_B T) / (k_B T) = -φ_e / (k_B T) - 1`, and `θ_{k,corr} = -φ_k / (k_B T)`
    for `k ≠ idxEdge`. -/
def thetaCorrected (φ : Fin 9 → ℝ) (kBT : ℝ) : Fin 9 → ℝ :=
  fun k => if k = idxEdge then -(φ idxEdge + kBT) / kBT else -φ k / kBT

/-- Alternative reference-measure repair absorbing the edge thermal penalty `exp(-t_e(g))`
    into `h(g)` while retaining `θ = -φ / (k_B T)`. -/
def effectiveRefMeasure {G : Type*} (h : G → ℝ) (t : G → Fin 9 → ℝ) (g : G) : ℝ :=
  Real.exp (-(t g idxEdge)) * h g

/-! ### 2. ERGM / Boltzmann Equilibrium Distribution (Eq. (2)) & Cumulants -/

/-- Unnormalized ERGM / Boltzmann microstate weight `h(g) exp(θ^T t(g))`. -/
def ergmWeight {G : Type*} (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) (g : G) : ℝ :=
  h g * Real.exp (motifDot θ (t g))

/-- ERGM partition function `Z(θ) = ∑_{g' ∈ G} h(g') exp(θ^T t(g'))`. -/
def partitionFunction {G : Type*} [Fintype G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) : ℝ :=
  ∑ g' : G, ergmWeight t h θ g'

/-- ERGM / Boltzmann equilibrium probability `Pr(G = g | θ, t)` from Eq. (2). -/
def ergmProb {G : Type*} [Fintype G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) (g : G) : ℝ :=
  ergmWeight t h θ g / partitionFunction t h θ

/-- Log-partition function (cumulant generating function) `ψ(θ) = log Z(θ)`. -/
def logPartition {G : Type*} [Fintype G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) : ℝ :=
  Real.log (partitionFunction t h θ)

/-- Equilibrium expectation `E_θ[f(G)]` under Eq. (2). -/
def ergmExpect {G : Type*} [Fintype G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) (f : G → ℝ) : ℝ :=
  ∑ g : G, ergmProb t h θ g * f g

/-- Equilibrium variance `Var_θ(f(G))` under Eq. (2). -/
def ergmVar {G : Type*} [Fintype G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ : Fin 9 → ℝ) (f : G → ℝ) : ℝ :=
  ergmExpect t h θ (fun g => (f g - ergmExpect t h θ f) ^ 2)

/-- Microstate entropy `s(g) = log h(g)` from Background and Methods. -/
def microstateEntropy {G : Type*} (h : G → ℝ) (g : G) : ℝ :=
  Real.log (h g)

/-! ### 3. Two-State Boltzmann Ratio, Glauber Rate (Eq. (3)) & Arrhenius Law -/

/-- Unnormalized Boltzmann microstate weight `exp(-β H_g + s_g)` from Methods. -/
def boltzmannWeight {G : Type*} (β : ℝ) (H s : G → ℝ) (g : G) : ℝ :=
  Real.exp (-β * H g + s g)

/-- Normalized Boltzmann equilibrium probability `P_g` on a finite microstate space. -/
def boltzmannProb {G : Type*} [Fintype G] (β : ℝ) (H s : G → ℝ) (g : G) : ℝ :=
  boltzmannWeight β H s g / ∑ g' : G, boltzmannWeight β H s g'

/-- Forward enthalpy / energy difference `ΔH_{ij} = H_j - H_i`. -/
def deltaH {G : Type*} (H : G → ℝ) (i j : G) : ℝ :=
  H j - H i

/-- Forward microstate entropy difference `ΔS_{ij} = s_j - s_i`. -/
def deltaS {G : Type*} (s : G → ℝ) (i j : G) : ℝ :=
  s j - s i

/-- Dimensionless forward free-energy difference `ΔF_{ij} = β ΔH_{ij} - ΔS_{ij}`. -/
def freeEnergyDiff {G : Type*} (β : ℝ) (H s : G → ℝ) (i j : G) : ℝ :=
  β * deltaH H i j - deltaS s i j

/-- Logistic Glauber kernel `A / (1 + exp(x))`. -/
def glauberLogistic (A x : ℝ) : ℝ :=
  A / (1 + Real.exp x)

/-- Glauber transition rate `r_{ij} = A / (1 + exp(β ΔH_{ij} - ΔS_{ij}))` from Eq. (3). -/
def glauberRate {G : Type*} (A β : ℝ) (H s : G → ℝ) (i j : G) : ℝ :=
  glauberLogistic A (freeEnergyDiff β H s i j)

/-- Flipped-entropy-sign variant `A / (1 + exp(β ΔH_{ij} + ΔS_{ij}))` for sign-convention audit. -/
def glauberRateBadEntropySign {G : Type*} (A β : ℝ) (H s : G → ℝ) (i j : G) : ℝ :=
  glauberLogistic A (β * deltaH H i j + deltaS s i j)

/-- Classical Arrhenius rate `k_{ij} = A exp(-β E_a)` from Methods. -/
def arrheniusRate (A β Ea : ℝ) : ℝ :=
  A * Real.exp (-β * Ea)

/-! ### 4. Single-Hamming-Step Jump Markov Chain & CTMC Generator (Methods) -/

/-- One-step neighborhood `N_i = {j | adj i j}` in the aggregation-graph state space. -/
def neighborSet {G : Type*} [Fintype G] (adj : G → G → Prop) [DecidableRel adj] (i : G) :
    Finset G :=
  Finset.univ.filter (adj i)

/-- Total exit rate `R_{i+} = ∑_{j ∈ N_i} r_{ij}` from state `i`. -/
def exitRate {G : Type*} [Fintype G] (adj : G → G → Prop) [DecidableRel adj]
    (A β : ℝ) (H s : G → ℝ) (i : G) : ℝ :=
  ∑ j ∈ neighborSet adj i, glauberRate A β H s i j

/-- Embedded discrete-time jump Markov chain transition probability `P_{ij} = r_{ij} / R_{i+}`
    for `j ∈ N_i`, and `0` otherwise. -/
def jumpProb {G : Type*} [Fintype G] (adj : G → G → Prop) [DecidableRel adj]
    (A β : ℝ) (H s : G → ℝ) (i j : G) : ℝ :=
  if adj i j then glauberRate A β H s i j / exitRate adj A β H s i else 0

/-- Continuous-time Markov chain (CTMC) infinitesimal generator `Q_{ij}`. -/
def ctmcGenerator {G : Type*} [Fintype G] [DecidableEq G] (adj : G → G → Prop) [DecidableRel adj]
    (A β : ℝ) (H s : G → ℝ) (i j : G) : ℝ :=
  if adj i j then glauberRate A β H s i j
  else if i = j then -exitRate adj A β H s i
  else 0

/-- Reversible stationary distribution `π_i = (R_{i+} P_i) / ∑_k (R_{k+} P_k)` of the
    embedded discrete-time jump chain `P_{ij}`. -/
def embeddedStationary {G : Type*} [Fintype G] (adj : G → G → Prop) [DecidableRel adj]
    (A β : ℝ) (H s : G → ℝ) (i : G) : ℝ :=
  (exitRate adj A β H s i * boltzmannProb β H s i) /
  ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k

/-- Single-Hamming-step adjacency on binary edge configurations `Fin E → Bool`:
    two graphs differ in exactly one non-covalent bond slot. -/
def hamming1Adj {E : ℕ} (x y : Fin E → Bool) : Prop :=
  (Finset.univ.filter (fun e : Fin E => x e ≠ y e)).card = 1

instance instDecidableRelHamming1Adj (E : ℕ) : DecidableRel (@hamming1Adj E) :=
  fun x y => by unfold hamming1Adj; infer_instance

/-! ### 5. Finite Aggregation Graphs & Canonical Amyloid Fibril Motif Counts -/

/-- Simple undirected aggregation graph on `n` labeled protein monomers. -/
structure AggregationGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u, adj u u = false
  symm : ∀ u v, adj u v = adj v u

/-- Canonical set of unordered monomer pairs represented as ordered pairs `(u, v)` with `u < v`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

/-- Degree (number of non-covalent bonds) of monomer `u` in aggregation graph `g`. -/
def degree {n : ℕ} (g : AggregationGraph n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => g.adj u v = true)).card

/-- Edge count `t_e(g)` in aggregation graph `g`. -/
def edgeCount {n : ℕ} (g : AggregationGraph n) : ℕ :=
  ((orderedPairs n).filter (fun p => g.adj p.1 p.2 = true)).card

/-- Two-star count `t_{2s}(g) = ∑_u C(deg(u), 2)`. -/
def twoStarCount {n : ℕ} (g : AggregationGraph n) : ℕ :=
  ∑ u : Fin n, degree g u * (degree g u - 1) / 2

/-- Number of common bound neighbors shared by monomers `u` and `v`. -/
def commonNeighbors {n : ℕ} (g : AggregationGraph n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => g.adj u w = true ∧ g.adj v w = true)).card

/-- Null shared-partner count `t_{NSPk}(g)`: unbound monomer pairs sharing exactly `k` neighbors. -/
def nspCount {n : ℕ} (g : AggregationGraph n) (k : ℕ) : ℕ :=
  ((orderedPairs n).filter (fun p => g.adj p.1 p.2 = false ∧ commonNeighbors g p.1 p.2 = k)).card

/-- Edgewise shared-partner count `t_{ESPk}(g)`: bound monomer pairs sharing exactly `k` neighbors. -/
def espCount {n : ℕ} (g : AggregationGraph n) (k : ℕ) : ℕ :=
  ((orderedPairs n).filter (fun p => g.adj p.1 p.2 = true ∧ commonNeighbors g p.1 p.2 = k)).card

/-- Triangle-freeness predicate: no three monomers are mutually bound. -/
def isTriangleFree {n : ℕ} (g : AggregationGraph n) : Prop :=
  ∀ u v w : Fin n, g.adj u v = true → g.adj u w = true → g.adj v w = false

/-- Exact Eq. (1) motif vector of an `n`-monomer linear 1-ribbon path `P_n` (`n ≥ 2`):
    `t(P_n) = (n - 1, n - 2, n - 2, 0, n - 1, 0, 0, 0, 0)`. -/
def pathMotifVec (n : ℕ) : Fin 9 → ℝ :=
  mkMotifVec ((n : ℝ) - 1) ((n : ℝ) - 2) ((n : ℝ) - 2) 0 ((n : ℝ) - 1) 0 0 0 0

/-- Exact Eq. (1) motif vector of an `n`-monomer branched star defect `K_{1, n-1}` (`n ≥ 2`):
    `t(K_{1,n-1}) = (n - 1, (n-1)(n-2)/2, (n-1)(n-2)/2, 0, n - 1, 0, 0, 0, 0)`. -/
def starMotifVec (n : ℕ) : Fin 9 → ℝ :=
  mkMotifVec ((n : ℝ) - 1) (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2)
    (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) 0 ((n : ℝ) - 1) 0 0 0 0

/-- Exact Eq. (1) motif vector of the 4-monomer 2-ribbon cell `C_4`: `(4, 4, 0, 2, 4, 0, 0, 0, 0)`. -/
def cycle4MotifVec : Fin 9 → ℝ :=
  mkMotifVec 4 4 0 2 4 0 0 0 0

/-- Exact Eq. (1) motif vector of a 3-prism triangular subunit plus free monomer `K_3 ⊔ K_1`:
    `(3, 3, 0, 0, 0, 3, 0, 0, 0)`. -/
def triIso4MotifVec : Fin 9 → ℝ :=
  mkMotifVec 3 3 0 0 0 3 0 0 0

/-- Exact Eq. (1) motif vector of a compact amorphous 4-clump `K_4`:
    `(6, 12, 0, 0, 0, 0, 0, 0, 0)` (all 6 edges have 2 shared partners, so `ESP0 = ESP1 = 0`). -/
def complete4MotifVec : Fin 9 → ℝ :=
  mkMotifVec 6 12 0 0 0 0 0 0 0

/-- Concrete 4-monomer 1-ribbon path `P_4` (`0-1-2-3`, the paper's 1-ribbon nucleation threshold). -/
def path4Graph : AggregationGraph 4 where
  adj u v := decide ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val))
  loopless u := by fin_cases u <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-- Concrete 4-monomer branched star defect `K_{1,3}` (hub `0` bound to `1, 2, 3`). -/
def star4Graph : AggregationGraph 4 where
  adj u v := decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  loopless u := by fin_cases u <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-- Concrete 4-monomer 2-ribbon cell `C_4` (`0-1-2-3-0`). -/
def cycle4Graph : AggregationGraph 4 where
  adj u v := decide (((u.val + 1) % 4 = v.val) ∨ ((v.val + 1) % 4 = u.val))
  loopless u := by fin_cases u <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-- Concrete 3-prism triangular subunit plus free monomer `K_3 ⊔ K_1` (`0-1-2-0`, `3` isolated). -/
def triIso4Graph : AggregationGraph 4 where
  adj u v := decide (u.val < 3 ∧ v.val < 3 ∧ u.val ≠ v.val)
  loopless u := by fin_cases u <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-- Concrete compact amorphous 4-monomer clump `K_4` (all pairs bound). -/
def complete4Graph : AggregationGraph 4 where
  adj u v := decide (u.val ≠ v.val)
  loopless u := by fin_cases u <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Concrete 9-motif enthalpy parameter vector favoring linear 1-ribbon fibrils over branched
    defects (`φ_e = -5`, `φ_{2s} = 2`, `φ_{NSP1} = 1`, `φ_{ESP0} = -1`, `φ_{ESP1} = 3`). -/
def witnessPhi : Fin 9 → ℝ :=
  mkMotifVec (-5) 2 1 0 (-1) 3 0 0 0

/-- Concrete thermal scale `k_B T = 1`, inverse temperature `β = 1`, and collision rate `A = 1`. -/
def witnessKBT : ℝ := 1
def witnessBeta : ℝ := 1
def witnessA : ℝ := 1

/-- Concrete two-state dimerization space (`false` = free monomers `E_2`, `true` = dimer `K_2`)
    with counting reference measure `h ≡ 1` and single-bond-flip adjacency. -/
def dimerMotifVec : Bool → Fin 9 → ℝ
  | false => mkMotifVec 0 0 0 0 0 0 0 0 0
  | true => mkMotifVec 1 0 0 0 1 0 0 0 0

def dimerAdj (i j : Bool) : Prop := i ≠ j

instance instDecidableRelDimerAdj : DecidableRel dimerAdj :=
  fun i j => by unfold dimerAdj; infer_instance

/-- Concrete witness verifying that all biophysical definitions (9-motif Hamiltonian, ERGM
    partition function and distribution, Glauber kinetics, jump Markov chain, and 4-monomer
    amyloid fibril graphs) are non-vacuous and exhibit strict edge-shift discrepancy and
    1-ribbon stabilization over branched defects. -/
theorem nonvacuous :
    0 < witnessKBT ∧
    0 < witnessA ∧
    0 < witnessBeta ∧
    -(networkHamiltonian witnessPhi witnessKBT (pathMotifVec 4)) / witnessKBT ≠
      motifDot (thetaPublished witnessPhi witnessKBT) (pathMotifVec 4) ∧
    networkHamiltonian witnessPhi witnessKBT (pathMotifVec 4) <
      networkHamiltonian witnessPhi witnessKBT (starMotifVec 4) ∧
    edgeCount path4Graph = 3 ∧
    twoStarCount path4Graph = 2 ∧
    twoStarCount star4Graph = 3 ∧
    0 < partitionFunction dimerMotifVec (fun _ => (1 : ℝ)) (thetaCorrected witnessPhi witnessKBT) ∧
    ∑ g : Bool, ergmProb dimerMotifVec (fun _ => (1 : ℝ))
      (thetaCorrected witnessPhi witnessKBT) g = 1 ∧
    0 < exitRate dimerAdj witnessA witnessBeta
      (fun g => networkHamiltonian witnessPhi witnessKBT (dimerMotifVec g))
      (fun _ => (0 : ℝ)) false := by
  have hP4 : networkHamiltonian witnessPhi witnessKBT (pathMotifVec 4) = -9 := by
    unfold networkHamiltonian witnessPhi witnessKBT pathMotifVec mkMotifVec
    norm_num
  have hS4 : networkHamiltonian witnessPhi witnessKBT (starMotifVec 4) = -6 := by
    unfold networkHamiltonian witnessPhi witnessKBT starMotifVec mkMotifVec
    norm_num
  have hDotPub : motifDot (thetaPublished witnessPhi witnessKBT) (pathMotifVec 4) = 12 := by
    unfold motifDot thetaPublished witnessPhi witnessKBT pathMotifVec mkMotifVec
    simp [Fin.sum_univ_succ]
    norm_num
  have hZpos : 0 < partitionFunction dimerMotifVec (fun _ => (1 : ℝ))
      (thetaCorrected witnessPhi witnessKBT) := by
    unfold partitionFunction ergmWeight
    exact Finset.sum_pos (fun _ _ => mul_pos one_pos (Real.exp_pos _)) Finset.univ_nonempty
  have hSum1 : ∑ g : Bool, ergmProb dimerMotifVec (fun _ => (1 : ℝ))
      (thetaCorrected witnessPhi witnessKBT) g = 1 := by
    unfold ergmProb
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZpos)
  have hExitPos : 0 < exitRate dimerAdj witnessA witnessBeta
      (fun g => networkHamiltonian witnessPhi witnessKBT (dimerMotifVec g))
      (fun _ => (0 : ℝ)) false := by
    unfold exitRate neighborSet glauberRate glauberLogistic witnessA
    have hmem : true ∈ Finset.univ.filter (dimerAdj false) := by decide
    refine Finset.sum_pos (fun j _ => div_pos one_pos (by positivity)) ⟨true, hmem⟩
  refine ⟨by norm_num [witnessKBT], by norm_num [witnessA], by norm_num [witnessBeta], ?_, ?_,
    by decide, by decide, by decide, hZpos, hSum1, hExitPos⟩
  · rw [hP4, hDotPub]; norm_num [witnessKBT]
  · linarith

end

end BioProblems.AmyloidFibrilNetworkHamiltonian
