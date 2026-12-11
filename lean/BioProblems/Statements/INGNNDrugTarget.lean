import Mathlib

/-!
# iNGNN-DTI: Affinity Transform, Laplace-Smoothed PPM (with Alphabet Erratum), Nested GNN Pooling & Cross-AFT

Source: Sun Y, Li YY, Leung CK, Hu P (2024),
*iNGNN-DTI: prediction of drug-target interaction with interpretable nested graph neural network
and pretrained molecule models*,
Bioinformatics 40(3):btae135 (`PMC10957515`, DOI `10.1093/bioinformatics/btae135`).

We formalize the core mathematical architecture from Materials and Methods (Sections 2.1-2.3, 3.3,
Eqs. (1)-(15), Tables 1-3):
1. **Davis Binding Affinity Log-Transform** (Section 2.1, Eq. (1)):
   `pKd Kd = -log10(Kd / 10^9)` for equilibrium dissociation constant `Kd > 0` (in nM), with
   binary binding threshold `pKd ≥ 7`. We formalize the closed form `9 - log10(Kd)`, strict
   anti-monotonicity, decade-shift and general multiplicative scaling laws, exact threshold
   equivalence `7 ≤ pKd Kd ↔ Kd ≤ 100` (nM), exact exponential inverse, and exact smooth negative
   derivative `-1 / (Kd * log 10)`.
2. **Laplace-Smoothed Position Probability Matrix (PPM) & Alphabet-Size Erratum**
   (Section 2.2.2, Eq. (2), Table 3):
   The paper prints `M_{r,k} = (F_{r,k} + p/4) / (N + p)` for a protein residue frequency matrix
   `F ∈ N^{R × K}` with `R = 21` residue channels (Table 3: 20 amino acids + unknown).
   - At `R = 4` (DNA nucleotide alphabet), `ppmPrinted` satisfies exact simplex normalization
     `∑_r M_{r,k} = 1` and strict positivity `0 < M_{r,k} < 1`.
   - **Erratum**: For general alphabet size `R` with `p > 0` and `∑_r F_r = N ≥ 0`, the printed
     formula has exact column sum `1 + (R - 4) * p / (4 * (N + p))`, so it normalizes to `1`
     if and only if `R = 4`. For iNGNN-DTI's `R = 21` protein PPM (`N = 100, p = 4`), the column
     sum equals `121 / 104 ≠ 1`.
   - **Corrected formula**: `ppmCorrected R F_{r,k} p N = (F_{r,k} + p / R) / (N + p)` restores
     exact simplex normalization `∑_r M^{corr}_{r,k} = 1`, strict positivity, `< 1` containment
     for `R ≥ 2`, and the exact empirical-uniform convex shrinkage identity for all `R ≥ 1`
     (including `R = 21` proteins and recovering Eq. (2) at `R = 4`).
3. **Nested GNN k-Subgraph Pooling, Virtual Node & Cross-AFT Interaction Module**
   (Section 2.3.1 Eqs. (3)-(6), Section 2.3.2 Eqs. (7)-(10), Section 3.3 Eqs. (14)-(15)):
   - Local subgraph permutation invariance, graph-isomorphism equivariance of the base GCN layer
     (Eq. (3)), k-hop subgraph pooling (Eq. (4)), and composed NGNN extractor, plus exact
     permutation invariance of global graph readout and virtual-node updates (Eqs. (5)-(6)).
   - Explicit Lipschitz stability bounds for base GCN message passing, composed k-subgraph NGNN
     pooling (`|S(u)| * Δ * Lσ * ‖W‖ * ε`), and virtual-node updates.
   - Cross-AFT implicit attention decomposition (Eqs. (9), (14)-(15)): strict positivity of weights,
     exact weight sum `∑_j a_j = σ_q(q) ∈ (0, 1)`, exact inner-product identity `Y = ∑_j a_j * v_j`,
     key/bias shift invariance, protein-residue permutation invariance, and amplitude contraction
     `|Y| ≤ σ_q(q) * M`.
   (Note also a minor indexing slip in printed Eq. (15), which prints `n = 1,...,N_prot` and
   `K_prot^{n,i}` instead of drug query index `n = 1,...,N_drug` and residue index
   `m = 1,...,N_prot` with `K_prot^{m,i} + w_{n,m}` matching Eq. (9).)
-/

namespace BioProblems.Statements.INGNNDrugTarget

/-- Binding affinity log-transform `pK_d = -log₁₀(K_d / 10^9)` for equilibrium dissociation
constant `K_d` in nanomolar units (Sun et al. 2024, Section 2.1, Eq. (1)). -/
noncomputable def pKd (Kd : ℝ) : ℝ :=
  -Real.logb 10 (Kd / (10 : ℝ) ^ (9 : ℕ))

/-- Paper-printed Position Probability Matrix (PPM) entry from Sun et al. (2024), Section 2.2.2,
Eq. (2): `M_{r,k} = (F_{r,k} + p / 4) / (N + p)`. The denominator `4` inside `p / 4` comes from
the 4-letter DNA alphabet and fails simplex normalization for `R ≠ 4` (e.g., `R = 21` in Table 3)
whenever `p > 0`. -/
noncomputable def ppmPrinted (F_rk p N : ℝ) : ℝ :=
  (F_rk + p / 4) / (N + p)

/-- Corrected general-alphabet Laplace-smoothed PPM entry for an alphabet of `R` residue types:
`M^{corr}_{r,k} = (F_{r,k} + p / R) / (N + p)`. Restores exact simplex normalization for `R = 21`
protein residues (Table 3) and recovers printed Eq. (2) when `R = 4`. -/
noncomputable def ppmCorrected (R : ℕ) (F_rk p N : ℝ) : ℝ :=
  (F_rk + p / (R : ℝ)) / (N + p)

/-- Base GCN message-passing layer (Sun et al. 2024, Section 2.3.1, Eq. (3)):
`h_u^{(l+1)} = σ (∑_{j ∈ N(u)} W h_j^{(l)})`. -/
noncomputable def gcnLayer {n d : ℕ}
    (nbr : Fin n → Finset (Fin n))
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n) : EuclideanSpace ℝ (Fin d) :=
  σ (∑ j ∈ nbr u, W (h j))

/-- Nested GNN `k`-hop subgraph pooling layer (Sun et al. 2024, Section 2.3.1, Eq. (4)):
`h_u^{pool} = ∑_{v ∈ S(u)} h_v`. -/
noncomputable def subgraphPool {n d : ℕ}
    (sub : Fin n → Finset (Fin n))
    (h : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ v ∈ sub u, h v

/-- Composed Nested GNN `k`-subgraph extractor combining Eqs. (3)-(4). -/
noncomputable def ngnnExtractor {n d : ℕ}
    (nbr sub : Fin n → Finset (Fin n))
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n) : EuclideanSpace ℝ (Fin d) :=
  subgraphPool sub (gcnLayer nbr W σ h) u

/-- Virtual node representation update (Sun et al. 2024, Section 2.3.1, Eq. (5)):
`v^{(l)} = σ (W₀ v^{(l-1)} + ∑_{i ∈ V} W₁ h_i^{(l)})`. -/
noncomputable def virtualNodeUpdate {n d : ℕ}
    (W0 W1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vPrev : EuclideanSpace ℝ (Fin d))
    (h : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ (W0 vPrev + ∑ i : Fin n, W1 (h i))

/-- Virtual node broadcast update (Sun et al. 2024, Section 2.3.1, Eq. (6)):
`h_u^{(l+1)} + v^{(l)}`. -/
noncomputable def virtualNodeBroadcast {n d : ℕ}
    (h : Fin n → EuclideanSpace ℝ (Fin d))
    (vNode : EuclideanSpace ℝ (Fin d)) (u : Fin n) : EuclideanSpace ℝ (Fin d) :=
  h u + vNode

/-- Sigmoid gate `σ_q(x) = (1 + exp(-x))⁻¹` in Cross-AFT (Section 2.3.2 Eqs. (7), (9)). -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Cross-AFT implicit attention weight on target node `j` for a fixed drug node `n` and feature
dimension `i` (Section 2.3.2 Eq. (9) & Section 3.3 Eqs. (14)-(15)):
`a_j = σ_q(q) * exp(k_j + w_j) / ∑_{j'} exp(k_{j'} + w_{j'})`. -/
noncomputable def crossAftWeight {m : ℕ} (q : ℝ) (k w : Fin m → ℝ) (j : Fin m) : ℝ :=
  sigmoid q * Real.exp (k j + w j) / ∑ j' : Fin m, Real.exp (k j' + w j')

/-- Cross-AFT drug-branch output coordinate `Y_{drug}^{n,i}` before residual addition (Eq. (9)). -/
noncomputable def crossAftOutput {m : ℕ} (q : ℝ) (k w v : Fin m → ℝ) : ℝ :=
  sigmoid q * ((∑ j : Fin m, Real.exp (k j + w j) * v j) / ∑ j : Fin m, Real.exp (k j + w j))

/-- Target 1: Davis affinity transform `pK_d = -log₁₀(K_d / 10^9)` (Section 2.1, Eq. (1)):
closed form `9 - log₁₀(K_d)`, strict anti-monotonicity, decade-shift and general multiplicative
scaling laws, exact Davis binding threshold `pK_d ≥ 7 ↔ K_d ≤ 100` (nM), exact exponential
inverse, and smooth negative derivative `-1 / (K_d * log 10)`. -/
def TargetAffinityTransform : Prop :=
  (∀ (Kd : ℝ), 0 < Kd → pKd Kd = 9 - Real.logb 10 Kd) ∧
  (∀ (K1 K2 : ℝ), 0 < K1 → K1 < K2 → pKd K2 < pKd K1) ∧
  (∀ (Kd : ℝ), 0 < Kd → pKd (10 * Kd) = pKd Kd - 1) ∧
  (∀ (Kd : ℝ) (m : ℤ), 0 < Kd → pKd ((10 : ℝ) ^ m * Kd) = pKd Kd - (m : ℝ)) ∧
  (∀ (Kd c : ℝ), 0 < Kd → 0 < c → pKd (c * Kd) = pKd Kd - Real.logb 10 c) ∧
  (∀ (Kd : ℝ), 0 < Kd → (7 ≤ pKd Kd ↔ Kd ≤ 100)) ∧
  (∀ (Kd : ℝ), 0 < Kd → (10 : ℝ) ^ (9 - pKd Kd) = Kd) ∧
  (∀ (y : ℝ), pKd ((10 : ℝ) ^ (9 - y)) = y) ∧
  (∀ (Kd : ℝ), 0 < Kd → HasDerivAt pKd (-(1 / (Kd * Real.log 10))) Kd)

/-- Target 2: Laplace-smoothed PPM (Section 2.2.2, Eq. (2) & Table 3) exact simplex normalization,
strict positivity, erratum characterization (`∑ M_{r,k}^{printed} = 1 ↔ R = 4`), explicit `R = 21`
protein counterexample (`121 / 104 ≠ 1`), and corrected general-`R` formula `(F_{r,k} + p/R)/(N+p)`
with exact simplex normalization, strict positivity, and empirical-uniform convex shrinkage. -/
def TargetLaplacePPMNormalizationAndErratum : Prop :=
  (∀ (F : Fin 4 → ℝ) (p N : ℝ),
    0 < p → 0 ≤ N → (∀ r, 0 ≤ F r) → (∑ r : Fin 4, F r = N) →
    (∑ r : Fin 4, ppmPrinted (F r) p N = 1) ∧
    (∀ r : Fin 4, 0 < ppmPrinted (F r) p N ∧ ppmPrinted (F r) p N < 1)) ∧
  (∀ (R : ℕ) (F : Fin R → ℝ) (p N : ℝ),
    0 < p → 0 ≤ N → (∑ r : Fin R, F r = N) →
    (∑ r : Fin R, ppmPrinted (F r) p N = 1 + ((R : ℝ) - 4) * p / (4 * (N + p))) ∧
    ((∑ r : Fin R, ppmPrinted (F r) p N = 1) ↔ R = 4)) ∧
  (∃ (F : Fin 21 → ℝ),
    (∀ r, 0 ≤ F r) ∧ (∑ r : Fin 21, F r = 100) ∧
    (∑ r : Fin 21, ppmPrinted (F r) 4 100 = 121 / 104) ∧
    (∑ r : Fin 21, ppmPrinted (F r) 4 100 ≠ 1)) ∧
  (∀ (R : ℕ) (F : Fin R → ℝ) (p N : ℝ),
    1 ≤ R → 0 < p → 0 ≤ N → (∀ r, 0 ≤ F r) → (∑ r : Fin R, F r = N) →
    (∑ r : Fin R, ppmCorrected R (F r) p N = 1) ∧
    (∀ r : Fin R, 0 < ppmCorrected R (F r) p N ∧ ppmCorrected R (F r) p N ≤ 1) ∧
    (2 ≤ R → ∀ r : Fin R, ppmCorrected R (F r) p N < 1) ∧
    (0 < N → ∀ r : Fin R,
      ppmCorrected R (F r) p N = (N / (N + p)) * (F r / N) + (p / (N + p)) * (1 / (R : ℝ)))) ∧
  (∀ (f p N : ℝ), ppmCorrected 4 f p N = ppmPrinted f p N)

/-- Target 3: Nested GNN `k`-subgraph pooling permutation invariance & graph-isomorphism
equivariance (Eqs. (3)-(6)), explicit Lipschitz message-passing stability bounds, and Cross-AFT
implicit attention decomposition, exact sigmoid weight sum, invariances, and contraction
(Eqs. (9), (14)-(15)). -/
def TargetNGNNPoolingLipschitzAndCrossAFT : Prop :=
  (∀ (n d : ℕ) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n))
     (h : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ v, π v ∈ S ↔ v ∈ S) →
    ∑ v ∈ S, h (π v) = ∑ v ∈ S, h v) ∧
  (∀ (n d : ℕ) (nbr nbr' sub sub' : Fin n → Finset (Fin n)) (π : Equiv.Perm (Fin n))
     (W W0 W1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
     (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
     (vPrev : EuclideanSpace ℝ (Fin d))
     (h : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ u, nbr' (π u) = (nbr u).map π.toEmbedding) →
    (∀ u, sub' (π u) = (sub u).map π.toEmbedding) →
    let h' := fun v => h (π.symm v)
    (∀ u, ngnnExtractor nbr' sub' W σ h' (π u) = ngnnExtractor nbr sub W σ h u) ∧
    (∑ u : Fin n, ngnnExtractor nbr' sub' W σ h' u = ∑ u : Fin n, ngnnExtractor nbr sub W σ h u) ∧
    (virtualNodeUpdate W0 W1 σ vPrev h' = virtualNodeUpdate W0 W1 σ vPrev h) ∧
    (∀ u, virtualNodeBroadcast (ngnnExtractor nbr' sub' W σ h')
            (virtualNodeUpdate W0 W1 σ vPrev h') (π u) =
          virtualNodeBroadcast (ngnnExtractor nbr sub W σ h)
            (virtualNodeUpdate W0 W1 σ vPrev h) u)) ∧
  (∀ (n d : ℕ) (nbr sub : Fin n → Finset (Fin n))
     (W W0 W1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
     (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
     (Lσ ε : ℝ) (Δ : ℕ)
     (v1 v2 : EuclideanSpace ℝ (Fin d))
     (h1 h2 : Fin n → EuclideanSpace ℝ (Fin d)),
    0 ≤ Lσ → 0 ≤ ε →
    (∀ x y, ‖σ x - σ y‖ ≤ Lσ * ‖x - y‖) →
    (∀ v, ‖h1 v - h2 v‖ ≤ ε) →
    (∀ v, (nbr v).card ≤ Δ) →
    (∀ u, ‖gcnLayer nbr W σ h1 u - gcnLayer nbr W σ h2 u‖ ≤
      Lσ * ‖W‖ * ∑ j ∈ nbr u, ‖h1 j - h2 j‖) ∧
    (∀ u, ‖ngnnExtractor nbr sub W σ h1 u - ngnnExtractor nbr sub W σ h2 u‖ ≤
      ((sub u).card : ℝ) * (Δ : ℝ) * Lσ * ‖W‖ * ε) ∧
    (‖virtualNodeUpdate W0 W1 σ v1 h1 - virtualNodeUpdate W0 W1 σ v2 h2‖ ≤
      Lσ * (‖W0‖ * ‖v1 - v2‖ + ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖))) ∧
  (∀ (m : ℕ) (q c M : ℝ) (k w v : Fin m → ℝ) (π : Equiv.Perm (Fin m)),
    1 ≤ m → 0 ≤ M → (∀ j, |v j| ≤ M) →
    0 < sigmoid q ∧ sigmoid q < 1 ∧
    (∀ j, 0 < crossAftWeight q k w j) ∧
    (∑ j : Fin m, crossAftWeight q k w j = sigmoid q) ∧
    (crossAftOutput q k w v = ∑ j : Fin m, crossAftWeight q k w j * v j) ∧
    (crossAftOutput q (fun j => k j + c) w v = crossAftOutput q k w v) ∧
    (crossAftOutput q (fun j => k (π j)) (fun j => w (π j)) (fun j => v (π j)) =
      crossAftOutput q k w v) ∧
    |crossAftOutput q k w v| ≤ sigmoid q * M)

/-- Non-vacuity witness using iNGNN-DTI's published parameters:
Davis binding cutoff `K_d = 100 nM ↔ pK_d = 7` (Eq. (1)), Table 3 `R = 21` protein PPM erratum
vs corrected normalization at `N = 100, p = 4` (Eq. (2)), Cross-AFT output at `q = 0` (Eq. (9)),
and exact Table 1-3 counts (`68 × 442 = 30,056` Davis pairs, `78D` drug atom features, `54D`
protein residue features). -/
theorem nonvacuous :
    pKd 100 = 7 ∧
    pKd 10000 = 5 ∧
    (∑ r : Fin 21, ppmPrinted (if r = 0 then (100 : ℝ) else 0) 4 100 = 121 / 104) ∧
    (∑ r : Fin 21, ppmCorrected 21 (if r = 0 then (100 : ℝ) else 0) 4 100 = 1) ∧
    crossAftOutput (m := 4) 0 (fun _ => 0) (fun _ => 0) (fun _ => 2) = 1 ∧
    (44 + 11 + 11 + 11 + 1 : ℕ) = 78 ∧
    (21 + 21 + 12 : ℕ) = 54 ∧
    (68 * 442 : ℕ) = 1506 + 28550 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · unfold pKd
    have h10 : (100 : ℝ) / (10 : ℝ) ^ (9 : ℕ) = ((10 : ℝ) ^ (7 : ℕ))⁻¹ := by norm_num
    rw [h10, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · unfold pKd
    have h10 : (10000 : ℝ) / (10 : ℝ) ^ (9 : ℕ) = ((10 : ℝ) ^ (5 : ℕ))⁻¹ := by norm_num
    rw [h10, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · unfold ppmPrinted
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin 21)]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
               nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  · unfold ppmCorrected
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin 21)]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
               nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  · unfold crossAftOutput sigmoid
    norm_num

end BioProblems.Statements.INGNNDrugTarget
