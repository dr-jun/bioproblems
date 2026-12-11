import Mathlib

/-!
# Brain State Hidden Markov Model (HMM) Dynamics During Rest vs. Movie Viewing

Source: van der Meer JN, Breakspear M, Chang LJ, Sonkusare S, Cocchi L (2020),
*Movie viewing elicits rich and reliable brain state dynamics*,
Nature Communications 11:5004 (`PMC7536385`, DOI `10.1038/s41467-020-18717-w`).

We formalize the core mathematical structure of the 14-canonical-network, 10-state discrete-time
Hidden Markov Model (HMM) of whole-brain fMRI dynamics from Methods ("Hidden Markov Model (HMM)",
"Spatial definition of the 14 canonical BNs", "Comparison of state dynamics between rest and movie
viewing", and Figs. 1, 4, 5):

1. **Row-Stochastic Transition Matrix Invariance & `L¹` Contraction** (`TargetSimplexInvariance`):
   Discrete brain-state transitions are governed by a (generally asymmetric) row-stochastic matrix
   `P ∈ ℝ^{n×n}` acting on state probability vectors `p` via `(p P)_j = ∑_i p_i P_{ij}`.
   We prove entrywise bounds `0 ≤ P_{ij} ≤ 1`, one-step invariance of the probability simplex,
   closure under matrix multiplication and multi-step powers `P^k`, associativity of iterated
   state-distribution propagation, and `L¹` (total-variation) non-expansiveness.
2. **Exact Geometric Dwell-Time Distribution, Mean & Variance** (`TargetGeometricDwellTimeMoments`):
   Under a time-invariant Markov chain with self-transition probability `r = P_{ii} ∈ [0, 1)`,
   consecutive TR dwell time `D_i ∈ {1, 2, ...}` follows the geometric law
   `P(D_i = m + 1) = (1 - r) r^m`. We prove exact infinite-series (`HasSum`) normalization,
   exact mean `E[D_i] = 1 / (1 - r)`, second moment `E[D_i^2] = (1 + r) / (1 - r)^2`,
   variance `Var(D_i) = r / (1 - r)^2`, exact derivatives, strict monotonicity in `P_{ii}`,
   and physical TR duration scaling (`TR = 2.2 s`).
3. **Fractional Occupancy & Switching-Rate Conservation**
   (`TargetFractionalOccupancySwitchingConservation`):
   We prove exact switching-rate conservation `SR(P, π) = ∑_i ∑_{j ≠ i} π_i P_{ij} = 1 - ∑_i π_i P_{ii}`,
   exact dwell-time flux identity `SR(P, π) = ∑_i π_i / E[D_i]`, the Cauchy–Schwarz turnaround
   bound `1 ≤ (∑_i π_i E[D_i]) · SR(P, π)`, dwell-time envelope bounds, per-state stationary
   in-flux/out-flux balance, and the exact 2-state asymmetric bistable equilibrium modelling
   resting-state dominance of brain states 5 and 9.
-/

namespace BioProblems.Statements.BrainStateHMMDynamics

/-- Number of canonical brain networks (Shirer et al. 2012) modelled in the HMM:
dDMN, vDMN, Precuneus, ASN, PSN, lECN, rECN, BGN, AUD, pVIS, hVIS, SMN, VSN, and LAN
(van der Meer et al. 2020, Results & Methods "Spatial definition of the 14 canonical BNs"). -/
def numCanonicalNetworks : ℕ := 14

/-- Number of discrete HMM brain states selected via the Akaike Information Criterion (AIC)
(van der Meer et al. 2020, Results & Methods "Hidden Markov Model (HMM)"). -/
def numHMMStates : ℕ := 10

/-- Number of participants completing both baseline and 3-month follow-up sessions
(Methods "Hidden Markov Model (HMM)"). -/
def numDualSessionParticipants : ℕ := 14

/-- Retained EPI volumes per 8-min resting-state scan after discarding the first 5 volumes
(`220 - 5 = 215`, Methods). -/
def restVolumesPerSession : ℕ := 215

/-- Retained EPI volumes per 20-min movie-viewing scan after discarding the first 5 volumes
(`535 - 5 = 530`, Methods). -/
def movieVolumesPerSession : ℕ := 530

/-- Total rows in the temporally concatenated HMM input matrix:
`14 × (215 + 530 + 215 + 530) = 20,860` timepoints across 14 canonical networks (Methods). -/
def totalConcatenatedTimepoints : ℕ :=
  numDualSessionParticipants *
    (restVolumesPerSession + movieVolumesPerSession + restVolumesPerSession + movieVolumesPerSession)

/-- Number of off-diagonal state transition probabilities (`10 × 9 = 90`) used in IS-RSA
(Methods "Association between movie ratings and brain state dynamics"). -/
def numOffDiagTransitions : ℕ := numHMMStates * (numHMMStates - 1)

/-- fMRI EPI repetition time `TR = 2200 ms = 2.2 s`
(Methods "Image and electrophysiological acquisition"). -/
noncomputable def trSeconds : ℝ := 22 / 10

/-- State probability simplex predicate: non-negative occupancies summing to `1`. -/
def IsProbDist {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1)

/-- Row-stochastic Markov transition matrix `P` for discrete HMM brain-state transitions
(`P_{ij} ≥ 0` and `∑_j P_{ij} = 1`; asymmetric in general, Methods & Fig. 5). -/
def IsRowStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, 0 ≤ P i j) ∧ (∀ i : Fin n, ∑ j : Fin n, P i j = 1)

/-- One-step discrete-time HMM state probability update `(p P)_j = ∑_i p_i P_{ij}`. -/
def hmmStep {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, p i * P i j

/-- Stationary fractional occupancy distribution `π` satisfying `π ∈ Δ^{n-1}` and `π P = π`. -/
def IsStationary {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ) : Prop :=
  IsProbDist pi ∧ hmmStep P pi = pi

/-- Geometric dwell-time probability mass function `P(D_i = m + 1) = (1 - r) * r^m` for
consecutive TR volumes spent in brain state `i` with self-transition probability `r = P_{ii}`. -/
def dwellPMF (r : ℝ) (m : ℕ) : ℝ :=
  (1 - r) * r ^ m

/-- Exact geometric mean dwell time (in TR volumes) before switching out of state `i`:
`E[D_i] = 1 / (1 - P_{ii})`. -/
noncomputable def dwellMean (r : ℝ) : ℝ :=
  1 / (1 - r)

/-- Exact geometric dwell-time variance (in TR² units): `Var(D_i) = P_{ii} / (1 - P_{ii})^2`. -/
noncomputable def dwellVar (r : ℝ) : ℝ :=
  r / (1 - r) ^ 2

/-- Physical mean dwell time in seconds: `TR * E[D_i] = TR / (1 - P_{ii})`. -/
noncomputable def dwellMeanSeconds (tr r : ℝ) : ℝ :=
  tr * dwellMean r

/-- Overall state switching rate between consecutive TR volumes under occupancy `pi` and
transition matrix `P`: `SR(P, pi) = ∑_i ∑_{j ≠ i} pi_i P_{ij}`. -/
def switchingRate {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pi i * P i j

/-- Asymmetric 2-state Markov transition matrix capturing resting-state bistability between
dominant brain states 5 and 9 (Results & Fig. 5e), with exit probabilities `p = P_{5→9}`
and `q = P_{9→5}`. -/
def bistableMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - p, p; q, 1 - q]

/-- Exact stationary fractional occupancy `(q / (p + q), p / (p + q))` of the 2-state
bistable resting-state sub-chain. -/
noncomputable def bistableStationary (p q : ℝ) : Fin 2 → ℝ :=
  ![q / (p + q), p / (p + q)]

/-- `K`-state HMM transition matrix with self-transition probability `r` and uniform off-diagonal
switching `(1 - r) / (K - 1)` (10-state movie-viewing comparison benchmark). -/
noncomputable def uniformSwitchMatrix (K : ℕ) (r : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j => if i = j then r else (1 - r) / ((K - 1 : ℕ) : ℝ)

/-- Uniform fractional occupancy `1 / K` across `K` brain states. -/
noncomputable def uniformDist (K : ℕ) : Fin K → ℝ :=
  fun _ => 1 / (K : ℝ)

/-- Target 1: Row-stochastic transition matrix invariance of the brain-state probability simplex,
entrywise probability bounds, closure under matrix multiplication and multi-step powers `P^k`,
associativity of multi-step propagation, and `L¹` (total-variation) non-expansiveness. -/
def TargetSimplexInvariance : Prop :=
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ),
    IsRowStochastic P → ∀ i j : Fin n, P i j ≤ 1) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ),
    IsRowStochastic P → IsProbDist p → IsProbDist (hmmStep P p)) ∧
  (∀ {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ),
    IsRowStochastic P → IsRowStochastic Q → IsRowStochastic (P * Q)) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
    IsRowStochastic P → IsRowStochastic (P ^ k)) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (k : ℕ),
    IsRowStochastic P → IsProbDist p →
    IsProbDist (hmmStep (P ^ k) p) ∧ hmmStep P (hmmStep (P ^ k) p) = hmmStep (P ^ (k + 1)) p) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ),
    IsRowStochastic P →
    ∑ j : Fin n, |hmmStep P p j - hmmStep P q j| ≤ ∑ i : Fin n, |p i - q i|)

/-- Target 2: Exact geometric dwell-time PMF normalization, infinite-series mean
`E[D_i] = 1 / (1 - r)`, second moment `E[D_i^2] = (1 + r) / (1 - r)^2`, and variance
`Var(D_i) = r / (1 - r)^2` for `r = P_{ii} ∈ [0, 1)`, together with lower bounds, zero-variance
characterization, exact derivatives, strict monotonicity in `r`, and physical TR scaling. -/
def TargetGeometricDwellTimeMoments : Prop :=
  (∀ r : ℝ, 0 ≤ r → r < 1 →
    HasSum (fun m : ℕ => dwellPMF r m) 1 ∧
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * dwellPMF r m) (dwellMean r) ∧
    HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * dwellPMF r m) ((1 + r) / (1 - r) ^ 2) ∧
    HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - dwellMean r) ^ 2 * dwellPMF r m) (dwellVar r)) ∧
  (∀ r : ℝ, 0 ≤ r → r < 1 →
    1 ≤ dwellMean r ∧ 0 ≤ dwellVar r ∧
    (dwellMean r = 1 ↔ r = 0) ∧ (dwellVar r = 0 ↔ r = 0)) ∧
  (∀ r : ℝ, r < 1 →
    HasDerivAt dwellMean (1 / (1 - r) ^ 2) r ∧
    HasDerivAt dwellVar ((1 + r) / (1 - r) ^ 3) r) ∧
  (∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 → r2 < 1 →
    dwellMean r1 < dwellMean r2 ∧ dwellVar r1 < dwellVar r2) ∧
  (∀ tr r : ℝ, 0 < tr → 0 ≤ r → r < 1 →
    tr ≤ dwellMeanSeconds tr r ∧
    (∀ r2 : ℝ, r < r2 → r2 < 1 → dwellMeanSeconds tr r < dwellMeanSeconds tr r2))

/-- Target 3: Fractional occupancy & switching-rate conservation `SR(P, π) = 1 - ∑_i π_i P_{ii}`,
exact dwell-time flux identity `SR(P, π) = ∑_i π_i / E[D_i]`, Cauchy–Schwarz turnaround bound
`1 ≤ (∑_i π_i E[D_i]) · SR(P, π)`, dwell-time envelope bounds, per-state stationary flow balance,
and exact 2-state bistable resting-state equilibrium (states 5 & 9). -/
def TargetFractionalOccupancySwitchingConservation : Prop :=
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ),
    IsRowStochastic P → IsProbDist pi →
    switchingRate P pi = 1 - ∑ i : Fin n, pi i * P i i ∧
    0 ≤ switchingRate P pi ∧ switchingRate P pi ≤ 1) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ),
    IsRowStochastic P → IsProbDist pi → (∀ i : Fin n, P i i < 1) →
    switchingRate P pi = ∑ i : Fin n, pi i / dwellMean (P i i) ∧
    1 ≤ (∑ i : Fin n, pi i * dwellMean (P i i)) * switchingRate P pi ∧
    (∀ dMin : ℝ, 0 < dMin → (∀ i : Fin n, dMin ≤ dwellMean (P i i)) →
      switchingRate P pi ≤ 1 / dMin) ∧
    (∀ dMax : ℝ, 0 < dMax → (∀ i : Fin n, dwellMean (P i i) ≤ dMax) →
      1 / dMax ≤ switchingRate P pi)) ∧
  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ),
    IsRowStochastic P → IsStationary P pi →
    ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, pi i * P i j =
      ∑ j ∈ Finset.univ.erase i, pi j * P j i) ∧
  (∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 →
    IsRowStochastic (bistableMatrix p q) ∧
    IsStationary (bistableMatrix p q) (bistableStationary p q) ∧
    switchingRate (bistableMatrix p q) (bistableStationary p q) = 2 * p * q / (p + q) ∧
    switchingRate (bistableMatrix p q) (bistableStationary p q) =
      2 / (dwellMean (1 - p) + dwellMean (1 - q)))

/-- Non-vacuity witness using the exact experimental parameters of van der Meer et al. (2020)
(`14` networks, `10` HMM states, `20,860` concatenated timepoints, `TR = 2.2 s`, `19.8 s`
9-volume sliding window, `90` off-diagonal transitions) together with concrete asymmetric
resting-state bistable (states 5 & 9) vs. 10-state movie-viewing transition witnesses. -/
theorem nonvacuous :
    totalConcatenatedTimepoints = 20860 ∧
    numOffDiagTransitions = 90 ∧
    (9 : ℝ) * trSeconds = 198 / 10 ∧
    IsRowStochastic (bistableMatrix (1 / 10) (1 / 5)) ∧
    IsStationary (bistableMatrix (1 / 10) (1 / 5)) (bistableStationary (1 / 10) (1 / 5)) ∧
    dwellMean (9 / 10) = 10 ∧
    dwellVar (9 / 10) = 90 ∧
    dwellMeanSeconds trSeconds (9 / 10) = 22 ∧
    switchingRate (bistableMatrix (1 / 10) (1 / 5)) (bistableStationary (1 / 10) (1 / 5)) = 2 / 15 ∧
    IsRowStochastic (uniformSwitchMatrix numHMMStates (7 / 10)) ∧
    IsStationary (uniformSwitchMatrix numHMMStates (7 / 10)) (uniformDist numHMMStates) ∧
    dwellMeanSeconds trSeconds (7 / 10) = 22 / 3 ∧
    switchingRate (uniformSwitchMatrix numHMMStates (7 / 10)) (uniformDist numHMMStates) = 3 / 10 ∧
    switchingRate (bistableMatrix (1 / 10) (1 / 5)) (bistableStationary (1 / 10) (1 / 5)) <
      switchingRate (uniformSwitchMatrix numHMMStates (7 / 10)) (uniformDist numHMMStates) := by
  have hSRRest :
      switchingRate (bistableMatrix (1 / 10) (1 / 5)) (bistableStationary (1 / 10) (1 / 5)) =
        2 / 15 := by
    unfold switchingRate bistableMatrix bistableStationary
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hSRMovie :
      switchingRate (uniformSwitchMatrix numHMMStates (7 / 10)) (uniformDist numHMMStates) =
        3 / 10 := by
    change switchingRate (uniformSwitchMatrix 10 (7 / 10)) (uniformDist 10) = 3 / 10
    unfold switchingRate uniformSwitchMatrix uniformDist
    have hinner : ∀ i : Fin 10,
        ∑ j ∈ Finset.univ.erase i,
          (1 / ((10 : ℕ) : ℝ)) *
            (if i = j then (7 / 10 : ℝ) else (1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) =
          3 / 100 := by
      intro i
      have hcongr :
          ∑ j ∈ Finset.univ.erase i,
            (1 / ((10 : ℕ) : ℝ)) *
              (if i = j then (7 / 10 : ℝ) else (1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) =
          ∑ _j ∈ Finset.univ.erase i,
            (1 / ((10 : ℕ) : ℝ)) * ((1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hSRRest, ?_, ?_, ?_, hSRMovie, ?_⟩
  · unfold trSeconds; norm_num
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [bistableMatrix] <;> norm_num
    · intro i
      fin_cases i <;> simp [bistableMatrix, Fin.sum_univ_two]
  · constructor
    · constructor
      · intro i
        fin_cases i <;> simp [bistableStationary] <;> norm_num
      · simp [bistableStationary, Fin.sum_univ_two]; norm_num
    · funext j
      fin_cases j <;> simp [hmmStep, bistableMatrix, bistableStationary, Fin.sum_univ_two] <;>
        norm_num
  · unfold dwellMean; norm_num
  · unfold dwellVar; norm_num
  · unfold dwellMeanSeconds trSeconds dwellMean; norm_num
  · change IsRowStochastic (uniformSwitchMatrix 10 (7 / 10))
    constructor
    · intro i j
      unfold uniformSwitchMatrix
      split_ifs <;> norm_num
    · intro i
      unfold uniformSwitchMatrix
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hcongr :
          ∑ j ∈ Finset.univ.erase i,
            (if i = j then (7 / 10 : ℝ) else (1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) =
          ∑ _j ∈ Finset.univ.erase i, ((1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [if_pos rfl, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      norm_num
  · change IsStationary (uniformSwitchMatrix 10 (7 / 10)) (uniformDist 10)
    constructor
    · constructor
      · intro _
        unfold uniformDist; norm_num
      · unfold uniformDist
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    · funext j
      unfold hmmStep uniformSwitchMatrix uniformDist
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hcongr :
          ∑ i ∈ Finset.univ.erase j,
            (1 / ((10 : ℕ) : ℝ)) *
              (if i = j then (7 / 10 : ℝ) else (1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) =
          ∑ _i ∈ Finset.univ.erase j,
            (1 / ((10 : ℕ) : ℝ)) * ((1 - 7 / 10) / ((10 - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [if_pos rfl, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      norm_num
  · unfold dwellMeanSeconds trSeconds dwellMean; norm_num
  · linarith

end BioProblems.Statements.BrainStateHMMDynamics
