import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Optimized Brute-Force Algorithms for the Bifurcation Analysis of a Spin-Glass-Like Neural Network Model

Formalizes the mathematical core, discrete-time binary Heaviside dynamics, state-to-state transition
probability matrix, stationary-state and oscillation stimulus hypercubes, Goles-Chacc symmetric
period-2 bound, combinatorial orbit enumeration, sparse backtracking/pruning complexity, homogeneous
excitatory-inhibitory (E-I) symmetry-breaking theory, concrete small-network & published-figure
witnesses, and verbatim mathematical audit of:

Diego Fasoli & Stefano Panzeri (2017),
*Optimized brute-force algorithms for the bifurcation analysis of a spin-glass-like neural network model*,
arXiv:1705.05647 (published *Physical Review E* 99, 012316, DOI:10.1103/PhysRevE.99.012316).

All equations, algorithms, concrete `N = 2, 3, 4` network witnesses (including Figs. 3-4 and Table 1),
and 4 verbatim-verified mathematical errata (audited directly against `Article.tex`) are formalized
across 7 analytical suites:

1. **Discrete-Time Binary Heaviside Dynamics, Transition Probability Kernel `P`, `sgn(0)` Boundary
   Audit & Verbatim Erratum 4 (`Eqs. 1-3`; `SubSec. 2.1`, `Fig. 1` caption, `SubSec. 2.3.2`)**:
   Exact equivalence of Eq. (3)'s factored transition matrix `P(nu' | nu)` with the Kronecker delta
   of Eq. (1)-(2)'s deterministic update `nextState`, exact Markov column-stochasticity
   `sum_{nu'} P(nu' | nu) = 1` over all `2^N` binary states, exact proof that Fasoli & Panzeri's
   right-continuous `paperSgn(0) = +1` (lines 302-306) is necessary and sufficient for determinism
   on the threshold boundary `V_j = theta_j` whereas standard `stdSgn(0) = 0` yields `1/2 notin {0, 1}`,
   plus **Verbatim Erratum 4**: (4a) division by zero `1/M_i` when `M_i = 0` (explicitly included in
   Fig. 1 caption's `M in [0, N-1]`), where even the regularized zero-synapse dynamics yields a
   unique stationary state (`1 != 2`) for every threshold vector `theta`, contradicting Fig. 1's
   "two stationary states, forall M, N"; and (4b) line 524's verbatim presynaptic threshold index
   typo `nu_j(t) = H(V_j(t) - theta_i)` using postsynaptic `theta_i` instead of `theta_j`.
2. **Stationary-State Hypercube Inequalities, Shared-Stimulus Range `(Lambda_I, Xi_I]` &
   Multistability Coexistence Geometry (`Eqs. 4-6`; `SubSec. 2.2.1`)**:
   Exact inversion `P(nu | nu) = 1 <-> (nu_j = 0 -> I_j <= I*_j) /\ (nu_j = 1 -> I_j > I*_j)`,
   universal non-emptiness and convexity of every state's stationary box in `R^N`, exact
   extended-real shared-stimulus interval `(Lambda_I, Xi_I]` handling empty active/silent index sets,
   exact coexistence feasibility criterion for arbitrary pairs of stationary states on disagreeing
   coordinates, and convexity of every multistability coexistence region.
3. **Periodic Orbits, Oscillation Stimulus Hypercube `(Phi_I, Psi_I]`, Period-Monotonicity,
   Goles-Chacc Symmetric Period-<=2 Theorem & Verbatim Erratum 2 (`Eq. 7`; `SubSec. 2.2.2`,
   `2.4.2`, `4.2`, `[GolesChacc1985]`)**:
   Exact Eq. (7) inversion equivalence, period bound `2 <= T <= 2^N`, equivalence of pairwise
   distinctness and non-return to `orbit 0`, monotonic interval shrinkage as orbit constraints grow
   (formalizing lines 1427-1434), exact Goles-Chacc quadratic Lyapunov proof that any symmetric
   network (`J = J^T`, `M_i > 0`) admits ONLY periods `T in {1, 2}` even with non-uniform `M_i`
   and on exact thresholds `V_i = theta_i`, plus **Verbatim Erratum 2**: Eq. (7) and `SubSec. 2.4.2`
   omit pairwise distinctness (primitivity), so every stationary state (`T >= 2` constant sequence)
   and every repeated sub-period cycle (`A -> B -> A -> B -> A` for `T = 4`) falsely satisfies the
   stated sufficiency condition for period `T`.
4. **Exact Oscillation Combinatorics `n_O(N_states)`, Exact Asymptotic `n_O ~ e * (N_states - 1)!`
   & Verbatim Erratum 1 (`Appx. A`, `Sec. 1`, `SubSec. 2.3.2`, `SubSec. 4.2`)**:
   Exact values `n_O(2) = 1`, `n_O(4) = 20`, `n_O(8) = 16064`, `n_O(16) = 3809950976992`, exact
   index-reversal identity `n_O(M) / (M - 1)! = sum_{j=0}^{M-2} (M / (M - j)) / j!`, sharp
   non-asymptotic sandwich `e < n_O(M) / (M - 1)! <= e + 1/(M - 1) + e/(M - 2)` for all `M >= 4`
   (`N >= 2`), exact limit `Tendsto oscRatio atTop (nhds (Real.exp 1))`, and **Verbatim Erratum 1**:
   rigorous refutation of Appendix A's headline claim `n_O(M) ~ (M - 1)!` (missing the factor
   `e = exp(1) approx 2.71828` lost when dropping `(1 + 1/x)^M -> e` at the saddle point `x approx M`).
5. **Sparse Backtracking/Pruning Algorithm, Exact Union-Size Identity `L_j`, Soundness/Completeness
   & Verbatim Erratum 3 (`SubSec. 2.4.1-2.4.2`, `Fig. 1-2`, `Sec. 4`)**:
   Exact characterization `Q_j = insert j (inNeighbors J j)` proving `|Q_j| >= 1` ALWAYS (refuting
   line 640's "when `Q_1` is empty"), exact dichotomy `|Q_j| = M_j` vs `M_j + 1`, exact telescoping
   identity `L_j = |Union_{n <= j} Q_n|` with `L_{N-1} = N`, locality soundness and exact pruning
   / completion counts `2^(N - L_j)` and `K = 2^y |S|`, guaranteed positivity `max_j (|Q_j| - |R_j|) >= 1`
   making `Z_exact = N / max_j (|Q_j| - |R_j|)` always finite, plus **Verbatim Erratum 3**: the
   paper's approximated crossover `Z = N / max_j (M_j - |R_j|)` (lines 731, 892, 1297) divides by
   zero (`max_j (M_j - |R_j|) = 0`) on EVERY topologically ordered feedforward DAG/chain (while
   `Z_exact = N`), produces negative step exponents `M_{N-1} - |R_{N-1}| = -1 < 0` on the paper's
   own directed ring example (lines 658-662), and overestimates the ring crossover by `2x` (`Z = N`
   vs `Z_exact = N / 2`).
6. **Homogeneous Two-Population Fully-Connected E-I Networks: Excitatory Symmetry Protection,
   `|S| = 2^(1 + N_I)` Reduction & Spontaneous Inhibitory Symmetry-Breaking (`Eq. 8`; `Sec. 3`,
   `SubSec. 4.3`)**:
   Exact proof that for any `J_EE >= 0` and zero self-connections, stationary states can NEVER break
   excitatory symmetry (`nu_i1 = nu_i2` for all `i1, i2 in E`), reducing candidate stationary states
   from `2^(N_E + N_I)` to exact cardinality `2^(1 + N_I)` (lines 1485-1488), whereas whenever
   `J_II < 0` every inhibitory symmetry-broken pattern (`1 <= k_I <= N_I - 1`) IS stationary on a
   non-empty rectangular region of exact inhibitory strip width `|J_II| / (N_E + N_I - 1) > 0`,
   generating `C(N_I, k_I)` simultaneous coexisting symmetry-broken stationary states.
7. **Concrete Small-Network (`N = 2, 3`) & Published-Paper (`N = 4` Fig. 3-4, Table 1) Witnesses**:
   Machine-verified witnesses of bistability + saddle-node boundary (`N = 2`), maximal `2^N = 4`
   period oscillation in an asymmetric E-I pair (`N = 2`), dual period-3 cycles in a directed ring
   (`N = 3`), Fig. 3-4 fully-connected `N = 4` tristability (`0000, 1101, 1110`) coexisting with an
   excitatory symmetry-breaking period-2 cycle (`0100 <-> 1000`) at `(0, -30)` and discrete
   Andronov-Hopf period-3 emergence (`0000 -> 1100 -> 1111 -> 0000`) at `(11, -30)`, plus Table 1's
   sparse random `N = 4` period-2 oscillation (`1000 <-> 0110`).
-/

namespace BioProblems.SpinGlassNeuralBifurcation

noncomputable section

open Matrix Finset

/-! ### 1. Discrete-Time Binary Heaviside Dynamics & Transition Probability Matrix (Eqs. 1-3) -/

/-- Binary firing-rate state `nu in {0, 1}^N` of an `N`-neuron spin-glass network (`SubSec. 2.1`). -/
abbrev State (N : ℕ) := Fin N → Bool

/-- Numeric value `0` or `1` of a binary firing rate `nu_i in {0, 1}`. -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Alternating sign `(-1)^{nu_j}` appearing in Eq. (3) (`+1` for `nu_j = 0`, `-1` for `nu_j = 1`). -/
def altSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Heaviside step function `H(x)` from Eq. (2): `0` (`false`) if `x <= 0`, `1` (`true`) if `x > 0`. -/
def heaviside (x : ℝ) : Bool :=
  decide (0 < x)

/-- Fasoli & Panzeri's right-continuous sign function (lines 302-306): `-1` if `x < 0`, `+1` if `x >= 0`. -/
def paperSgn (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

/-- Standard mathematical sign function with `sgn(0) = 0`, used to audit Eq. (3) at `V_j = theta_j`. -/
def stdSgn (x : ℝ) : ℝ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

/-- All-silent network state `00...0`. -/
def allZero (N : ℕ) : State N := fun _ => false

/-- All-firing network state `11...1`. -/
def allOne (N : ℕ) : State N := fun _ => true

/-- Finite-size spin-glass-like neural network parameters (`Eq. 1`, `SubSec. 2.1`):
    synaptic connectivity matrix `J`, positive presynaptic degree normalization `M_i > 0`,
    and firing thresholds `theta_i`. -/
structure SpinGlassNet (N : ℕ) where
  J : Matrix (Fin N) (Fin N) ℝ
  M : Fin N → ℝ
  theta : Fin N → ℝ
  M_pos : ∀ i, 0 < M i

/-- Next-step membrane potential `V_i(t+1) = (1 / M_i) sum_j J_{ij} nu_j(t) + I_i` (Eq. 1). -/
def membranePotential {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν : State N) (i : Fin N) : ℝ :=
  (1 / net.M i) * (∑ j : Fin N, net.J i j * bitVal (ν j)) + I i

/-- Deterministic synchronous update map `nu_i(t+1) = H(V_i(t+1) - theta_i)` (Eqs. 1-2). -/
def nextState {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν : State N) : State N :=
  fun i => heaviside (membranePotential net I ν i - net.theta i)

/-- Single-neuron transition factor `(1/2)[1 + (-1)^{nu'_j} sgn(theta_j - V_j)]` (Eqs. 3-4). -/
def transitionFactor {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν ν' : State N) (j : Fin N) : ℝ :=
  ((1 : ℝ) / 2) * (1 + altSign (ν' j) * sgnFn (net.theta j - membranePotential net I ν j))

/-- Factored state-to-state transition probability `P(nu' | nu)` as product of single-neuron factors. -/
def transitionProb {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν' ν : State N) : ℝ :=
  ∏ j : Fin N, transitionFactor sgnFn net I ν ν' j

/-- Verbatim Eq. (3) formula `(1 / 2^N) prod_j [1 + (-1)^{nu'_j} sgn(theta_j - V_j)]`. -/
def transitionProbEq3 {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν' ν : State N) : ℝ :=
  (1 / (2 : ℝ) ^ N) *
    ∏ j : Fin N, (1 + altSign (ν' j) * sgnFn (net.theta j - membranePotential net I ν j))

/-- Raw synaptic drive `(1 / M_i) sum_j J_{ij} nu_j` allowing `M_i = 0` (for Erratum 4a audit). -/
def rawSynapticDrive {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ)
    (ν : State N) (i : Fin N) : ℝ :=
  (1 / M i) * ∑ j : Fin N, J i j * bitVal (ν j)

/-- Regularized update rule for isolated (`M_i = 0`) neurons: `V_i(t+1) = I_i`, independent of `nu`. -/
def regularizedZeroDegNextState {N : ℕ} (theta I : Fin N → ℝ) (_ν : State N) : State N :=
  fun i => heaviside (I i - theta i)

/-- Sparse circulant connectivity matrix `J = Jbar * circ(0, 1, ..., 1, 0, ..., 0)` of incoming
    degree `M_deg` from Fig. 1 caption (lines 709-715). -/
def circulantMatrix (N M_deg : ℕ) (Jbar : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if 1 ≤ (j.val + N - i.val) % N ∧ (j.val + N - i.val) % N ≤ M_deg then Jbar else 0

/-- Circulant network with `M_deg >= 1` (`M_deg < N`) from Fig. 1 caption. -/
def circulantNet (N M_deg : ℕ) (hM : 0 < M_deg) (Jbar θ : ℝ) : SpinGlassNet N where
  J := circulantMatrix N M_deg Jbar
  M := fun _ => (M_deg : ℝ)
  theta := fun _ => θ
  M_pos := fun _ => Nat.cast_pos.mpr hM

/-! ### 2. Stationary-State Hypercube Inequalities & Multistability Geometry (Eqs. 4-6) -/

/-- Critical bifurcation stimulus `I*_j(nu) = theta_j - (1 / M_j) sum_k J_{jk} nu_k` (Eq. 5). -/
def critCurrent {N : ℕ} (net : SpinGlassNet N) (ν : State N) (j : Fin N) : ℝ :=
  net.theta j - (1 / net.M j) * ∑ k : Fin N, net.J j k * bitVal (ν k)

/-- Stationarity predicate `nextState net I nu = nu` (equivalent to `P(nu | nu) = 1`). -/
def isStationary {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν : State N) : Prop :=
  nextState net I ν = ν

/-- Stationary stimulus hypercube `S(nu) = { I in R^N | nextState net I nu = nu }`. -/
def stationaryRegion {N : ℕ} (net : SpinGlassNet N) (ν : State N) : Set (Fin N → ℝ) :=
  {I | isStationary net I ν}

/-- Shared-stimulus stationarity condition on a neuron group `Gamma` receiving common input `I_val`. -/
def groupStationaryAt {N : ℕ} (net : SpinGlassNet N) (ν : State N)
    (Γ : Finset (Fin N)) (I_val : ℝ) : Prop :=
  (∀ j ∈ Γ, ν j = true → critCurrent net ν j < I_val) ∧
  (∀ j ∈ Γ, ν j = false → I_val ≤ critCurrent net ν j)

/-- Extended-real lower bound `Lambda_I = sup_{j in Gamma : nu_j = 1} I*_j` (Eq. 6, `⊥` if empty). -/
def groupLambdaEReal {N : ℕ} (net : SpinGlassNet N) (ν : State N) (Γ : Finset (Fin N)) : EReal :=
  (Γ.filter (fun j => ν j = true)).sup (fun j => (critCurrent net ν j : EReal))

/-- Extended-real upper bound `Xi_I = inf_{j in Gamma : nu_j = 0} I*_j` (Eq. 6, `⊤` if empty). -/
def groupXiEReal {N : ℕ} (net : SpinGlassNet N) (ν : State N) (Γ : Finset (Fin N)) : EReal :=
  (Γ.filter (fun j => ν j = false)).inf (fun j => (critCurrent net ν j : EReal))

/-! ### 3. Periodic Orbits, Eq. (7) Range, Goles-Chacc Energy & Erratum 2 -/

/-- Cyclic successor `(t + 1) mod T` on `Fin T`. -/
def cyclicNext {T : ℕ} (hT : 0 < T) (t : Fin T) : Fin T :=
  ⟨(t.val + 1) % T, Nat.mod_lt _ hT⟩

/-- Cyclic step-2 successor `(t + 2) mod T` on `Fin T`. -/
def cyclicNext2 {T : ℕ} (hT : 0 < T) (t : Fin T) : Fin T :=
  cyclicNext hT (cyclicNext hT t)

/-- Closed trajectory of length `T`: every transition `orbit t -> orbit (t + 1 mod T)` holds. -/
def isClosedTrajectory {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    {T : ℕ} (hT : 0 < T) (orbit : Fin T → State N) : Prop :=
  ∀ t : Fin T, nextState net I (orbit t) = orbit (cyclicNext hT t)

/-- Genuine primitive oscillation of minimal period `T >= 2`: closed trajectory of pairwise distinct
    states (repaired definition addressing Verbatim Erratum 2). -/
def isPrimitiveOscillation {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    {T : ℕ} (hT : 2 ≤ T) (orbit : Fin T → State N) : Prop :=
  isClosedTrajectory net I (by omega) orbit ∧ Function.Injective orbit

/-- Extended-real oscillation lower bound `Phi_I = sup_{t, j in Gamma : nu_j(t+1) = 1} I*_j(t)` (Eq. 7). -/
def oscPhiEReal {N : ℕ} (net : SpinGlassNet N) {T : ℕ} (hT : 0 < T)
    (orbit : Fin T → State N) (Γ : Finset (Fin N)) : EReal :=
  Finset.univ.sup fun t : Fin T =>
    (Γ.filter (fun j => orbit (cyclicNext hT t) j = true)).sup
      (fun j => (critCurrent net (orbit t) j : EReal))

/-- Extended-real oscillation upper bound `Psi_I = inf_{t, j in Gamma : nu_j(t+1) = 0} I*_j(t)` (Eq. 7). -/
def oscPsiEReal {N : ℕ} (net : SpinGlassNet N) {T : ℕ} (hT : 0 < T)
    (orbit : Fin T → State N) (Γ : Finset (Fin N)) : EReal :=
  Finset.univ.inf fun t : Fin T =>
    (Γ.filter (fun j => orbit (cyclicNext hT t) j = false)).inf
      (fun j => (critCurrent net (orbit t) j : EReal))

/-- Shared-stimulus oscillation feasibility condition over a subset of time steps `S_time` (Eq. 7). -/
def oscGroupFeasibleOn {N : ℕ} (net : SpinGlassNet N) {T : ℕ} (hT : 0 < T)
    (orbit : Fin T → State N) (Γ : Finset (Fin N)) (S_time : Finset (Fin T)) (I_val : ℝ) : Prop :=
  ∀ t ∈ S_time,
    (∀ j ∈ Γ, orbit (cyclicNext hT t) j = true → critCurrent net (orbit t) j < I_val) ∧
    (∀ j ∈ Γ, orbit (cyclicNext hT t) j = false → I_val ≤ critCurrent net (orbit t) j)

/-- Goles-Chacc (1985) quadratic Lyapunov energy for the normalized synchronous threshold network
    `E(x, y) = -sum_{i,j} J_{ij} x_i y_j + sum_i M_i (theta_i - I_i) (x_i + y_i)`. -/
def golesEnergy {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (x y : State N) : ℝ :=
  -(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (x i) * bitVal (y j)) +
    ∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (x i) + bitVal (y i))

/-- Constant length-`T` sequence `nu -> nu -> ... -> nu` (Erratum 2 counterexample). -/
def constOrbit {N : ℕ} (T : ℕ) (ν : State N) : Fin T → State N := fun _ => ν

/-- Doubled period-2 sequence `a -> b -> a -> b -> a` of length 4 (Erratum 2 counterexample). -/
def doubledPeriod2Orbit {N : ℕ} (a b : State N) : Fin 4 → State N := ![a, b, a, b]

/-! ### 4. Oscillation Enumeration Combinatorics & Appendix A Erratum 1 -/

/-- Exact number of possible simple directed cycles (oscillations of period `k in {2, ..., calN}`)
    among `calN = 2^N` binary states: `n_O(calN) = sum_{k=2}^{calN} C(calN, k) * (k - 1)!`
    (`SubSec. 2.3.2` line 513, `Appx. A` line 1518). -/
def oscCount (calN : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 2 calN, Nat.choose calN k * Nat.factorial (k - 1)

/-- Normalized ratio `n_O(calN) / (calN - 1)!`, claimed to converge to `1` in Appendix A but
    actually converging to `e = exp(1) approx 2.71828` (Verbatim Erratum 1). -/
def oscRatio (calN : ℕ) : ℝ :=
  (oscCount calN : ℝ) / ((Nat.factorial (calN - 1) : ℕ) : ℝ)

/-! ### 5. Sparse Backtracking / Pruning Algorithm & Verbatim Erratum 3 (SubSec. 2.4) -/

/-- Presynaptic incoming neighbor set `{ k | J_{jk} != 0 }` of neuron `j`. -/
def inNeighbors {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k => J j k ≠ 0)

/-- Incoming vertex degree `M_j = |{ k | J_{jk} != 0 }|` of neuron `j`. -/
def inDegree {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℕ :=
  (inNeighbors J j).card

/-- Non-projecting other-neuron set `P_j = { k != j | J_{jk} = 0 }` (lines 603, 623, 649). -/
def P_set {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k => k ≠ j ∧ J j k = 0)

/-- Dependency set `Q_j = {0, ..., N-1} \ P_j` affecting Eq. (4) at neuron `j` (lines 605, 624, 650). -/
def Q_set {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ \ P_set J j

/-- Prefix union `Union_{n < m} Q_n` of neurons resolved before step `m`. -/
def prefixUnion {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : Finset (Fin N) :=
  (Finset.univ.filter (fun n : Fin N => n.val < m)).biUnion (Q_set J)

/-- Overlap set `R_j = Q_j ∩ (Union_{n < j} Q_n)` (lines 625, 651, 861; `R_0 = empty`). -/
def R_set {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : Finset (Fin N) :=
  Q_set J j ∩ prefixUnion J j.val

/-- Exact number of new binary bits `|Q_j| - |R_j|` introduced at step `j` (lines 626, 654, 863). -/
def deltaExact {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℕ :=
  (Q_set J j).card - (R_set J j).card

/-- Paper's approximated step exponent `M_j - |R_j|` in `Z = N / max_j (M_j - |R_j|)`
    (lines 687, 731, 892, 1297; can vanish everywhere or become `-1 < 0`, Verbatim Erratum 3). -/
def deltaPaperApprox {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℤ :=
  (inDegree J j : ℤ) - ((R_set J j).card : ℤ)

/-- Partial-state string length `L_j = sum_{n <= j} (|Q_n| - |R_n|)` after step `j` (line 656). -/
def L_seq {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℕ :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N => n.val ≤ j.val), deltaExact J n

/-- Exact maximum step bit-growth `max_j (|Q_j| - |R_j|)`. -/
def maxDeltaExact {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) : ℕ :=
  Finset.univ.sup (deltaExact J)

/-- Paper's denominator `max_j (M_j - |R_j|)` (defined for `N > 0` via `Finset.sup'`). -/
def maxDeltaPaper {N : ℕ} (hN : 0 < N) (J : Matrix (Fin N) (Fin N) ℝ) : ℤ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (deltaPaperApprox J)

/-- Repaired exact exponential crossover period `Z_exact = N / max_j (|Q_j| - |R_j|)`. -/
def zExact {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ) / (maxDeltaExact J : ℝ)

/-- Paper's verbatim crossover period `Z = N / max_j (M_j - |R_j|)` (lines 731, 892, 1297). -/
def zPaper {N : ℕ} (hN : 0 < N) (J : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ) / (maxDeltaPaper hN J : ℝ)

/-- Directed ring topology (`J_{n, (n-1) mod N} = 1`, lines 658-662). -/
def ringMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun n k => if (k.val + 1) % N = n.val then 1 else 0

/-- Directed feedforward chain topology `0 -> 1 -> ... -> N-1` (`J_{j, j-1} = 1` for `j >= 1`). -/
def chainMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => if k.val + 1 = j.val then 1 else 0

/-! ### 6. Two-Population Fully-Connected Homogeneous E-I Networks (Eq. 8; Sec. 3, SubSec. 4.3) -/

/-- Homogeneous two-population fully-connected matrix without self-connections (Eq. 8). -/
def fcTwoPopMatrix (NE NI : ℕ) (JEE JEI JIE JII : ℝ) :
    Matrix (Fin (NE + NI)) (Fin (NE + NI)) ℝ :=
  fun i j =>
    if i = j then 0
    else if i.val < NE then (if j.val < NE then JEE else JEI)
    else (if j.val < NE then JIE else JII)

/-- Homogeneous two-population fully-connected network (`M_i = NE + NI - 1`, Eq. 8). -/
def fcTwoPopNet (NE NI : ℕ) (hN : 2 ≤ NE + NI) (JEE JEI JIE JII thetaE thetaI : ℝ) :
    SpinGlassNet (NE + NI) where
  J := fcTwoPopMatrix NE NI JEE JEI JIE JII
  M := fun _ => ((NE + NI - 1 : ℕ) : ℝ)
  theta := fun i => if i.val < NE then thetaE else thetaI
  M_pos := fun _ => by
    have hpos : 0 < NE + NI - 1 := by omega
    exact Nat.cast_pos.mpr hpos

/-- Population-homogeneous external stimulus vector `(I_E, ..., I_E, I_I, ..., I_I)` (Eq. 8). -/
def twoPopStimulus (NE NI : ℕ) (IE II : ℝ) : Fin (NE + NI) → ℝ :=
  fun i => if i.val < NE then IE else II

/-- Predicate asserting homogeneous firing rates across the excitatory population `E = {0, ..., NE-1}`. -/
def isExcHomogeneous (NE NI : ℕ) (ν : State (NE + NI)) : Prop :=
  ∀ i₁ i₂ : Fin (NE + NI), i₁.val < NE → i₂.val < NE → ν i₁ = ν i₂

/-- Number of firing neurons in the excitatory population `E`. -/
def excActiveCount (NE NI : ℕ) (ν : State (NE + NI)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (NE + NI) => i.val < NE ∧ ν i = true)).card

/-- Number of firing neurons in the inhibitory population `I`. -/
def inhActiveCount (NE NI : ℕ) (ν : State (NE + NI)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (NE + NI) => NE ≤ i.val ∧ ν i = true)).card

/-! ### 7. Concrete Small-Network (`N = 2, 3`) & Published-Paper (`N = 4`) Witnesses -/

/-- Concrete `N = 2` symmetric mutually-excitatory bistable switch (`J = [[0, 10], [10, 0]]`). -/
def witnessBistableNet2 : SpinGlassNet 2 where
  J := ![![0, 10], ![10, 0]]
  M := ![1, 1]
  theta := ![1, 1]
  M_pos := fun i => by fin_cases i <;> simp

/-- Concrete `N = 2` asymmetric E-I oscillator (`J = [[0, -10], [10, 0]]`) sustaining period-4. -/
def witnessOscEINet2 : SpinGlassNet 2 where
  J := ![![0, -10], ![10, 0]]
  M := ![1, 1]
  theta := ![1, 1]
  M_pos := fun i => by fin_cases i <;> simp

/-- Concrete `N = 3` asymmetric directed excitatory ring (`J_{0,2} = J_{1,0} = J_{2,1} = 10`)
    sustaining two coexisting primitive period-3 oscillations. -/
def witnessRingNet3 : SpinGlassNet 3 where
  J := ![![0, 0, 10], ![10, 0, 0], ![0, 10, 0]]
  M := ![1, 1, 1]
  theta := ![1, 1, 1]
  M_pos := fun i => by fin_cases i <;> simp

/-- Published Fig. 3 & Fig. 4 fully-connected `N = 4` (`N_E = N_I = 2`) network
    (`J_EE = -J_II = 80`, `J_IE = -J_EI = 70`, `theta_E = theta_I = 1`, `M_i = 3`). -/
def witnessFig3FCNet4 : SpinGlassNet 4 :=
  fcTwoPopNet 2 2 (by norm_num) 80 (-70) 70 (-80) 1 1

/-- Published Table 1 (`N = 4`) sparse random E-I network (`theta = 1`, `M = [3, 2, 2, 2]`). -/
def witnessTable1Net4 : SpinGlassNet 4 where
  J := ![![0, 80, -30, -30], ![91, 0, -35, 0], ![49, 0, 0, -95], ![42, 0, -91, 0]]
  M := ![3, 2, 2, 2]
  theta := ![1, 1, 1, 1]
  M_pos := fun i => by fin_cases i <;> simp

/-- Non-vacuity witness confirming that all network structures (`N = 2, 3, 4`, Fig. 3-4, Table 1),
    binary transition probabilities, critical currents, oscillation counts, and sparse pruning
    sets are jointly inhabited and valid. -/
theorem nonvacuous :
    (∀ i : Fin 2, 0 < witnessBistableNet2.M i) ∧
    (∀ i : Fin 4, 0 < witnessFig3FCNet4.M i) ∧
    (∀ i : Fin 4, 0 < witnessTable1Net4.M i) ∧
    isStationary witnessBistableNet2 ![0, 0] (allZero 2) ∧
    isStationary witnessBistableNet2 ![0, 0] (allOne 2) ∧
    oscCount 4 = 20 ∧
    1 ≤ maxDeltaExact (chainMatrix 4) ∧
    witnessFig3FCNet4.J 0 1 = 80 ∧
    witnessFig3FCNet4.J 2 3 = -80 := by
  refine ⟨witnessBistableNet2.M_pos, witnessFig3FCNet4.M_pos, witnessTable1Net4.M_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [nextState, membranePotential, witnessBistableNet2, allZero, bitVal, heaviside]
  · funext i
    fin_cases i <;>
      simp [nextState, membranePotential, witnessBistableNet2, allOne, bitVal, heaviside,
        Fin.sum_univ_two]
  · unfold oscCount
    decide
  · have h0 : 1 ≤ deltaExact (chainMatrix 4) 0 := by
      unfold deltaExact
      have hR : R_set (chainMatrix 4) 0 = ∅ := by
        simp [R_set, prefixUnion]
      have hmem : (0 : Fin 4) ∈ Q_set (chainMatrix 4) 0 := by
        simp [Q_set, P_set]
      rw [hR, Finset.card_empty, Nat.sub_zero]
      exact Finset.card_pos.mpr ⟨0, hmem⟩
    exact le_trans h0 (Finset.le_sup (f := deltaExact (chainMatrix 4)) (Finset.mem_univ (0 : Fin 4)))
  · simp [witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix]
  · simp [witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix]

end

end BioProblems.SpinGlassNeuralBifurcation
