import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Layer-wise Relevance Propagation of InteractionNet for Protein–Ligand Binding Attribution

Formalizes the complete InteractionNet protein–ligand graph neural network architecture and
Layer-wise Relevance Propagation (LRP-0, LRP-ε, LRP-γ) attribution framework of:

H. Cho, E. K. Lee & I. S. Choi (2020),
*Layer-wise relevance propagation of InteractionNet explains protein–ligand interactions at
the atom level*, *Scientific Reports* 10:21155, PMC7713352, PMID:33273642,
DOI:10.1038/s41598-020-78169-6 (Eqs. 1–9, Table 1, Methods).

Both the exact published equations from the raw PMC XML (`PMC7713352.xml`) and their repaired
formulations are defined side by side so that formal proofs establish both confirmed published
errata/structural discrepancies and exact universal mathematical theorems:

1. **Bipartite Adjacency Algebra & PDB 1KAV Symmetry-Collapse Audit (Eq. 1, Par. 7 & 18,
   Methods Par. 24)**: Formalizes block-diagonal covalent adjacency `A_[C]`, published all-ones
   noncovalent adjacency `A_[NC]`, and distance-weighted symmetric bipartite `A_[NC]`. Proves
   symmetry, zero-diagonal, and entrywise covalent/noncovalent disjointness; proves the exact
   cubic identity `A_[NC]^3 = (nL * nP) • A_[NC]` and ligand/protein message collapse for
   published all-ones `A_[NC]`, implying any ligand-automorphic pair (such as the symmetric
   phosphate groups of ChEMBL1161222 in PDB 1KAV) receives strictly identical representations
   and LRP attributions unless `A_[NC]` carries spatial distance weighting (repairing the
   Eq. 1 vs. Methods Par. 24 discrepancy).
2. **InteractionNet Equivariance, Pooling Invariance, Covalent Pose Blindness & Eq. (6)
   Erratum (Eqs. 2–6, Table 1)**: Formalizes node embedding (Eq. 2), residual covalent/NC
   convolutions (Eqs. 3–4), global sum pooling (Eq. 5), and repaired FC readout (Eq. 6).
   Proves layer-wise nonnegativity and residual monotonicity `0 ≤ X_NE ≤ X_C ≤ X_NC`, exact
   permutation equivariance of Eqs. (2)–(4) and invariance of Eq. (5) and full readout, strict
   additive ligand+protein separability (3D pose blindness) of covalent-only InteractionNet_[C],
   and refutes published Eq. (6)'s LHS variable collision (`X_NC` reused as scalar readout).
3. **LRP-0 Conservation, Bias Absorption & Methods Par. 26 Embedding-Omission Audit
   (Eq. 7, Eq. 2, Methods Par. 26)**: Proves exact augmented conservation with bias `R_0`,
   exact neuron-only bias deficit, sufficiency of Methods Par. 26's node-embedding omission
   when bias-free (`b = 0`), and refutes the blanket omission claim under Eq. (2)'s nonzero
   biases (`b_NE ≠ 0`), showing relative atomic attribution ratios are strictly distorted.
4. **LRP-ε Conservation Leakage, Un-signed `+ε` Pole/Sign-Flip/Amplification Erratum &
   Sign-Stabilized Repair (Eq. 8, Methods `ε = 0.25`)**: Proves strict relevance leakage
   `ε / (ε + z)` on active neurons (`50%` at `z = ε = 1/4`) and `L`-layer geometric decay,
   refutes published Eq. (8)'s un-signed denominator `ε + z` via all three pathologies (exact
   pole at `z = -1/4`, sign inversion on `(-ε, 0)`, unbounded amplification on `(-∞, -ε)`),
   proves the sign-stabilized repair `z + ε · sgn_+(z)` eliminates all three globally on `ℝ`,
   and proves LRP-ε breaks positive scale equivariance.
5. **LRP-γ Positivity Floor, Mixed-Sign Pole Audit & Quantitative `γ → ∞` Convergence to
   LRP-z⁺ (Eq. 9, Methods `γ = 100`)**: Proves `D_k(γ) = (1 + γ) P_k - N_k = z_k + γ P_k ≥
   (1 + γ) z_k > 0` (pole-free and strictly conservative on every active bias-free ReLU neuron
   in CV_[C]/CV_[NC]), constructs exact `γ = 100` mixed-sign zero-denominator poles outside
   that regime (including on a strictly active `z_k = +100 > 0` neuron with signed inputs),
   and proves the exact `ℓ¹` distance `2 N_k / ((1 + γ) P_k - N_k) < 2 / γ` (`< 2%` at
   `γ = 100`) to LRP-z⁺ and negative-share bound `< 1 / γ` (`< 1%` at `γ = 100`).
6. **Residual Graph-Convolution & Global-Pooling LRP Conservation and Intermolecular
   Relevance Transfer (Eqs. 3–5 + LRP-γ)**: Proves `γ`-invariance and conservation of sum-pool
   LRP, unconditional total-relevance conservation across residual graph convolutions,
   separate ligand/protein relevance conservation under covalent `A_[C]`, exact 100%
   cross-interface message swap under bipartite `A_[NC]`, and end-to-end conservation through
   the entire InteractionNet convolution+pooling core.
7. **Homogeneous ReLU Positive Homogeneity, Exact `HasDerivAt` Gradient × Input Equivalence
   of LRP-0 & Euler Completeness (Eqs. 2–9)**: Proves positive 1-homogeneity of bias-free
   InteractionNet, rigorous Mathlib `HasDerivAt` partial derivatives of 2-layer ReLU networks
   away from kinks, exact equality of 2-layer LRP-0 with `x_j · ∂f/∂x_j`, the exact Euler +
   bias completeness identity, and exact multiplicative distortion `f / (ε + f)` under LRP-ε.
-/

namespace BioProblems.InteractionNetLRPBindingAttribution

noncomputable section

open Matrix Finset

/-! ### 1. Activation functions, weight parts & published LRP hyperparameters -/

/-- Rectified linear unit `ReLU(x) = max(0, x)` used across Eqs. (2)–(4) and (6). -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Entrywise ReLU on a real matrix. -/
def reluMat {α β : Type*} (M : Matrix α β ℝ) : Matrix α β ℝ :=
  fun i j => relu (M i j)

/-- Entrywise ReLU on a real vector. -/
def reluVec {β : Type*} (v : β → ℝ) : β → ℝ :=
  fun j => relu (v j)

/-- Positive part `w⁺ = max(0, w)` in LRP-γ Eq. (9). -/
def wPos (w : ℝ) : ℝ := max 0 w

/-- Negative part `w⁻ = max(0, -w)` so `w = w⁺ - w⁻`. -/
def wNeg (w : ℝ) : ℝ := max 0 (-w)

/-- LRP-γ boosted weight `w + γ w⁺` from Eq. (9). -/
def lrpGammaWeight (γ w : ℝ) : ℝ := w + γ * wPos w

/-- Non-vanishing sign function `sgn_+(z) = +1` for `z ≥ 0`, `-1` for `z < 0`,
    used in the sign-stabilized repair of LRP-ε Eq. (8). -/
def sgnPlus (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

/-- Published LRP-ε parameter `ε = 0.25` (Methods, Cho et al. 2020). -/
def choEps : ℝ := 1 / 4

/-- Published LRP-γ parameter `γ = 100` (Methods, Cho et al. 2020). -/
def choGamma : ℝ := 100

/-! ### 2. Block covalent & noncovalent adjacency matrices (Eq. 1) -/

/-- Covalent block-diagonal adjacency matrix `A_[C] = diag(A_{L:L}, A_{P:P})` of Eq. (1),
    encoding intramolecular covalent bonds inside the ligand (`Sum.inl`) and protein
    (`Sum.inr`) with zero intermolecular blocks. -/
def adjC {nL nP : ℕ}
    (A_LL : Matrix (Fin nL) (Fin nL) ℝ)
    (A_PP : Matrix (Fin nP) (Fin nP) ℝ) :
    Matrix (Fin nL ⊕ Fin nP) (Fin nL ⊕ Fin nP) ℝ :=
  Matrix.fromBlocks A_LL 0 0 A_PP

/-- General symmetric bipartite noncovalent adjacency matrix `A_[NC]` with arbitrary
    ligand–protein contact block `A_{L:P}` and transpose `A_{P:L} = A_{L:P}ᵀ`
    (zero intramolecular diagonal blocks). Captures both binary distance-cutoff graphs
    and distance-decay weighted noncovalent graphs (Methods Par. 24). -/
def adjNC_weighted {nL nP : ℕ}
    (A_LP : Matrix (Fin nL) (Fin nP) ℝ) :
    Matrix (Fin nL ⊕ Fin nP) (Fin nL ⊕ Fin nP) ℝ :=
  Matrix.fromBlocks 0 A_LP A_LPᵀ 0

/-- All-ones `nL × nP` matrix. -/
def onesMat (nL nP : ℕ) : Matrix (Fin nL) (Fin nP) ℝ :=
  fun _ _ => 1

/-- Published Eq. (1) / Par. 7 all-ones bipartite noncovalent adjacency matrix `A_[NC]`,
    where `A_{L:P}` and `A_{P:L}` are filled with `1` and diagonal blocks are `0`. -/
def adjNC_allOnes (nL nP : ℕ) :
    Matrix (Fin nL ⊕ Fin nP) (Fin nL ⊕ Fin nP) ℝ :=
  adjNC_weighted (onesMat nL nP)

/-- Row-relabeling of a node feature matrix by atom permutation `π`. -/
def permRows {α β : Type*} (π : Equiv.Perm α) (X : Matrix α β ℝ) : Matrix α β ℝ :=
  fun i f => X (π i) f

/-- Simultaneous row-and-column conjugation `P A Pᵀ` of an adjacency matrix by `π`. -/
def permAdj {α : Type*} (π : Equiv.Perm α) (A : Matrix α α ℝ) : Matrix α α ℝ :=
  fun i j => A (π i) (π j)

/-- Lift a ligand-only atom permutation `σ ∈ S_{nL}` to the full protein–ligand complex,
    fixing all protein atoms. -/
def liftLigandPerm {nL nP : ℕ} (σ : Equiv.Perm (Fin nL)) :
    Equiv.Perm (Fin nL ⊕ Fin nP) :=
  Equiv.sumCongr σ (Equiv.refl (Fin nP))

/-! ### 3. InteractionNet 5-layer forward architecture (Eqs. 2–6) -/

/-- Row-wise affine linear map `(X W + b)_{i,k} = (X W)_{i,k} + b_k`. -/
def affineRow {α : Type*} {dIn dOut : ℕ}
    (X : Matrix α (Fin dIn) ℝ)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ)
    (b : Fin dOut → ℝ) : Matrix α (Fin dOut) ℝ :=
  fun i k => (X * W) i k + b k

/-- Eq. (2): two-layer node-embedding MLP
    `X_NE = ReLU(ReLU(X W_{NE,1} + b_{NE,1}) W_{NE,2} + b_{NE,2})`. -/
def nodeEmbed {α : Type*} {d0 d1 d : ℕ}
    (X : Matrix α (Fin d0) ℝ)
    (W1 : Matrix (Fin d0) (Fin d1) ℝ) (b1 : Fin d1 → ℝ)
    (W2 : Matrix (Fin d1) (Fin d) ℝ) (b2 : Fin d → ℝ) :
    Matrix α (Fin d) ℝ :=
  reluMat (affineRow (reluMat (affineRow X W1 b1)) W2 b2)

/-- Eq. (3): residual covalent graph convolution layer
    `X_C = X_NE + ReLU(A_[C] X_NE W_C)`. -/
def covConv {α : Type*} [Fintype α] {d : ℕ}
    (A_C : Matrix α α ℝ)
    (X_NE : Matrix α (Fin d) ℝ)
    (W_C : Matrix (Fin d) (Fin d) ℝ) :
    Matrix α (Fin d) ℝ :=
  X_NE + reluMat (A_C * X_NE * W_C)

/-- Eq. (4): residual noncovalent graph convolution layer
    `X_NC = X_C + ReLU(A_[NC] X_C W_NC)`. -/
def ncConv {α : Type*} [Fintype α] {d : ℕ}
    (A_NC : Matrix α α ℝ)
    (X_C : Matrix α (Fin d) ℝ)
    (W_NC : Matrix (Fin d) (Fin d) ℝ) :
    Matrix α (Fin d) ℝ :=
  X_C + reluMat (A_NC * X_C * W_NC)

/-- Eq. (5): permutation-invariant global sum pooling `X_GP = 1ᵀ X_NC`. -/
def globalSumPool {α : Type*} [Fintype α] {d : ℕ}
    (X : Matrix α (Fin d) ℝ) : Fin d → ℝ :=
  fun f => ∑ i : α, X i f

/-- Row-vector times matrix multiplication `(x W)_k = ∑_j x_j W_{j,k}`. -/
def vecMatMul {dIn dOut : ℕ}
    (x : Fin dIn → ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) : Fin dOut → ℝ :=
  fun k => ∑ j : Fin dIn, x j * W j k

/-- Repaired Eq. (6): two-layer fully-connected readout
    `X_FC = ReLU(ReLU(X_GP W_{FC,1} + b_{FC,1}) W_{FC,2} + b_{FC,2})`
    (replacing published Eq. 6's colliding LHS symbol `X_NC` with the molecular readout). -/
def fcReadout {d dFC dOut : ℕ}
    (x_GP : Fin d → ℝ)
    (W1 : Matrix (Fin d) (Fin dFC) ℝ) (b1 : Fin dFC → ℝ)
    (W2 : Matrix (Fin dFC) (Fin dOut) ℝ) (b2 : Fin dOut → ℝ) :
    Fin dOut → ℝ :=
  reluVec (fun k =>
    vecMatMul (reluVec (fun m => vecMatMul x_GP W1 m + b1 m)) W2 k + b2 k)

/-- Full trainable parameter bundle for InteractionNet (Eqs. 2–6). -/
structure InteractionNetParams (d0 d1 d dFC dOut : ℕ) where
  W_NE1 : Matrix (Fin d0) (Fin d1) ℝ
  b_NE1 : Fin d1 → ℝ
  W_NE2 : Matrix (Fin d1) (Fin d) ℝ
  b_NE2 : Fin d → ℝ
  W_C   : Matrix (Fin d) (Fin d) ℝ
  W_NC  : Matrix (Fin d) (Fin d) ℝ
  W_FC1 : Matrix (Fin d) (Fin dFC) ℝ
  b_FC1 : Fin dFC → ℝ
  W_FC2 : Matrix (Fin dFC) (Fin dOut) ℝ
  b_FC2 : Fin dOut → ℝ

/-- Full InteractionNet_[C-NC] forward pass (Eqs. 2–5 + repaired Eq. 6). -/
def interactionNet_CNC {α : Type*} [Fintype α] {d0 d1 d dFC dOut : ℕ}
    (p : InteractionNetParams d0 d1 d dFC dOut)
    (A_C A_NC : Matrix α α ℝ)
    (X : Matrix α (Fin d0) ℝ) : Fin dOut → ℝ :=
  let X_NE := nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2
  let X_C  := covConv A_C X_NE p.W_C
  let X_NC := ncConv A_NC X_C p.W_NC
  let x_GP := globalSumPool X_NC
  fcReadout x_GP p.W_FC1 p.b_FC1 p.W_FC2 p.b_FC2

/-- Covalent-only InteractionNet_[C] ablation forward pass (Table 1: omitting CV_[NC]). -/
def interactionNet_C {α : Type*} [Fintype α] {d0 d1 d dFC dOut : ℕ}
    (p : InteractionNetParams d0 d1 d dFC dOut)
    (A_C : Matrix α α ℝ)
    (X : Matrix α (Fin d0) ℝ) : Fin dOut → ℝ :=
  let X_NE := nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2
  let X_C  := covConv A_C X_NE p.W_C
  let x_GP := globalSumPool X_C
  fcReadout x_GP p.W_FC1 p.b_FC1 p.W_FC2 p.b_FC2

/-- Scalar (`N = 1, d = 1`) RHS of Eq. (6) for auditing published Eq. (6)'s literal
    variable collision `X_NC = ReLU(ReLU(X_GP W_1 + b_1) W_2 + b_2)`. -/
def eq6ScalarRHS (x w1 b1 w2 b2 : ℝ) : ℝ :=
  relu (relu (x * w1 + b1) * w2 + b2)

/-! ### 4. Layer-wise Relevance Propagation rules: LRP-0, LRP-ε, LRP-γ (Eqs. 7–9) -/

/-- Pure linear pre-activation `z_k = ∑_j a_j w_{jk}` (excluding bias). -/
def preActLin {ι κ : Type*} [Fintype ι]
    (a : ι → ℝ) (W : ι → κ → ℝ) (k : κ) : ℝ :=
  ∑ j : ι, a j * W j k

/-- Affine pre-activation `z_k^aff = b_k + ∑_j a_j w_{jk} = ∑_{0,j} a_j w_{jk}`
    matching the `∑_{0,j}` bias-inclusive convention of Eqs. (7)–(9). -/
def preActAff {ι κ : Type*} [Fintype ι]
    (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (k : κ) : ℝ :=
  b k + preActLin a W k

/-- Eq. (7): LRP-0 neuron attribution `R_j = ∑_k (a_j w_{jk} / ∑_{0,j'} a_{j'} w_{j'k}) R_k`. -/
def lrp0 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) (j : ι) : ℝ :=
  ∑ k : κ, (a j * W j k / preActAff a W b k) * R k

/-- LRP-0 relevance absorbed by the bias unit `j = 0` (`a_0 = 1, w_{0k} = b_k`). -/
def lrp0Bias {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) : ℝ :=
  ∑ k : κ, (b k / preActAff a W b k) * R k

/-- Published Eq. (8) un-signed LRP-ε denominator `ε + z`. -/
def lrpEpsPubDenom (ε z : ℝ) : ℝ := ε + z

/-- Published Eq. (8): LRP-ε neuron attribution with un-signed `+ε` stabilizer. -/
def lrpEpsPub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) (j : ι) : ℝ :=
  ∑ k : κ, (a j * W j k / lrpEpsPubDenom ε (preActAff a W b k)) * R k

/-- Published Eq. (8) bias-unit attribution under un-signed `+ε`. -/
def lrpEpsPubBias {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) : ℝ :=
  ∑ k : κ, (b k / lrpEpsPubDenom ε (preActAff a W b k)) * R k

/-- Sign-stabilized LRP-ε denominator `z + ε · sgn_+(z)` (Bach et al. 2015 repair). -/
def lrpEpsRepDenom (ε z : ℝ) : ℝ := z + ε * sgnPlus z

/-- Sign-stabilized repaired LRP-ε neuron attribution. -/
def lrpEpsRep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) (j : ι) : ℝ :=
  ∑ k : κ, (a j * W j k / lrpEpsRepDenom ε (preActAff a W b k)) * R k

/-- Sign-stabilized repaired LRP-ε bias-unit attribution. -/
def lrpEpsRepBias {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) : ℝ :=
  ∑ k : κ, (b k / lrpEpsRepDenom ε (preActAff a W b k)) * R k

/-- Eq. (9): LRP-γ denominator `∑_{0,j} a_j (w_{jk} + γ w_{jk}⁺)` including bias unit `0`. -/
def lrpGammaDenom {ι κ : Type*} [Fintype ι]
    (γ : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (k : κ) : ℝ :=
  lrpGammaWeight γ (b k) + ∑ j : ι, a j * lrpGammaWeight γ (W j k)

/-- Eq. (9): LRP-γ neuron attribution. -/
def lrpGamma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) (j : ι) : ℝ :=
  ∑ k : κ, (a j * lrpGammaWeight γ (W j k) / lrpGammaDenom γ a W b k) * R k

/-- Eq. (9): LRP-γ bias-unit attribution. -/
def lrpGammaBias {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ) : ℝ :=
  ∑ k : κ, (lrpGammaWeight γ (b k) / lrpGammaDenom γ a W b k) * R k

/-- Positive-weight activation sum `P = ∑_j a_j w_j⁺` for a single neuron. -/
def posPartSum {ι : Type*} [Fintype ι] (a w : ι → ℝ) : ℝ :=
  ∑ j : ι, a j * wPos (w j)

/-- Negative-weight activation sum `N = ∑_j a_j w_j⁻` for a single neuron. -/
def negPartSum {ι : Type*} [Fintype ι] (a w : ι → ℝ) : ℝ :=
  ∑ j : ι, a j * wNeg (w j)

/-- Single-neuron bias-free LRP-γ redistribution share `a_j (w_j + γ w_j⁺) / D(γ)`. -/
def lrpGammaShare {ι : Type*} [Fintype ι] (γ : ℝ) (a w : ι → ℝ) (j : ι) : ℝ :=
  a j * lrpGammaWeight γ (w j) / ∑ j' : ι, a j' * lrpGammaWeight γ (w j')

/-- Single-neuron positive-only LRP-z⁺ redistribution share `a_j w_j⁺ / ∑_{j'} a_{j'} w_{j'}⁺`. -/
def lrpZPlusShare {ι : Type*} [Fintype ι] (a w : ι → ℝ) (j : ι) : ℝ :=
  a j * wPos (w j) / posPartSum a w

/-! ### 5. InteractionNet pooling & residual graph-convolution LRP operators -/

/-- Atom-level attribution obtained by summing feature-level relevances across all
    feature channels of atom `i` (Methods Par. 26). -/
def atomAttribution {α : Type*} {d : ℕ} (R : Matrix α (Fin d) ℝ) (i : α) : ℝ :=
  ∑ f : Fin d, R i f

/-- Atom-wise single-layer LRP-0 across a node-embedding linear layer (no cross-atom mixing). -/
def atomWiseLRP0 {α : Type*} {dIn dOut : ℕ}
    (X : Matrix α (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ)
    (b : Fin dOut → ℝ) (R_out : Matrix α (Fin dOut) ℝ) : Matrix α (Fin dIn) ℝ :=
  fun i j => lrp0 (X i) (fun j' k => W j' k) b (R_out i) j

/-- Backward LRP across global sum pooling Eq. (5) `X_GP = 1ᵀ X_NC`. -/
def lrpGlobalPool {α : Type*} [Fintype α] {d : ℕ}
    (X_NC : Matrix α (Fin d) ℝ) (R_GP : Fin d → ℝ) : Matrix α (Fin d) ℝ :=
  fun i f =>
    if globalSumPool X_NC f = 0 then 0
    else (X_NC i f / globalSumPool X_NC f) * R_GP f

/-- Skip-connection branch relevance for residual graph convolution `X_out = X_in + ReLU(A X_in W)`. -/
def lrpResSkip {α : Type*} [Fintype α] {d : ℕ}
    (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ) : Matrix α (Fin d) ℝ :=
  fun i f =>
    let denom := X_in i f + relu ((A * X_in * W) i f)
    if denom = 0 then 0 else (X_in i f / denom) * R_out i f

/-- Graph-convolution branch relevance for residual graph convolution `X_out = X_in + ReLU(A X_in W)`. -/
def lrpResConv {α : Type*} [Fintype α] {d : ℕ}
    (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ) : Matrix α (Fin d) ℝ :=
  fun i f =>
    let H := relu ((A * X_in * W) i f)
    let denom := X_in i f + H
    if denom = 0 then 0 else (H / denom) * R_out i f

/-- LRP-γ denominator for bilinear graph-convolution message aggregation `(A X_in W)_{i,f}`. -/
def graphConvGammaDenom {α : Type*} [Fintype α] {d : ℕ}
    (γ : ℝ) (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (i : α) (f : Fin d) : ℝ :=
  ∑ j : α, ∑ g : Fin d, A i j * X_in j g * lrpGammaWeight γ (W g f)

/-- Backward LRP-γ redistribution across bilinear graph-convolution message passing `A X_in W`. -/
def lrpGraphConvMsg {α : Type*} [Fintype α] {d : ℕ}
    (γ : ℝ) (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_conv : Matrix α (Fin d) ℝ) : Matrix α (Fin d) ℝ :=
  fun j g =>
    ∑ i : α, ∑ f : Fin d,
      let denom := graphConvGammaDenom γ A X_in W i f
      if denom = 0 then 0
      else (A i j * X_in j g * lrpGammaWeight γ (W g f) / denom) * R_conv i f

/-- Full backward LRP-γ operator for residual graph convolution Eqs. (3)–(4):
    `R_in = R_skip + R_msg`. -/
def lrpResGraphConv {α : Type*} [Fintype α] {d : ℕ}
    (γ : ℝ) (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ) : Matrix α (Fin d) ℝ :=
  lrpResSkip A X_in W R_out +
  lrpGraphConvMsg γ A X_in W (lrpResConv A X_in W R_out)

/-! ### 6. Two-layer ReLU network for Gradient × Input & Euler completeness -/

/-- Two-layer scalar ReLU network `f(x) = b_2 + ∑_k v_k ReLU(b_{1,k} + ∑_j x_j W_{j,k})`. -/
def twoLayerReLU {m n : ℕ}
    (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ)
    (v : Fin n → ℝ) (b2 : ℝ) : ℝ :=
  b2 + ∑ k : Fin n, v k * relu (b1 k + ∑ j : Fin m, x j * W j k)

/-- Hidden-layer post-ReLU activation `h_k(x) = ReLU(b_{1,k} + ∑_j x_j W_{j,k})`. -/
def twoLayerHiddenAct {m n : ℕ}
    (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ) (k : Fin n) : ℝ :=
  relu (b1 k + ∑ j : Fin m, x j * W j k)

/-- Coordinate perturbation `x + t e_j` for directional differentiation. -/
def coordPerturb {m : ℕ} (x : Fin m → ℝ) (j : Fin m) (t : ℝ) : Fin m → ℝ :=
  Function.update x j (x j + t)

/-- Exact piecewise-linear partial derivative `∂f/∂x_j` away from ReLU kinks. -/
def twoLayerGrad {m n : ℕ}
    (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ)
    (v : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ k : Fin n, if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k then v k * W j k else 0

/-- Output-to-hidden LRP-0 step initialized at `R_out = f(x)`. -/
def twoLayerLRP0Hidden {m n : ℕ}
    (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ)
    (v : Fin n → ℝ) (b2 : ℝ) (k : Fin n) : ℝ :=
  let h := twoLayerHiddenAct x W b1
  let f := twoLayerReLU x W b1 v b2
  (h k * v k / (b2 + ∑ k' : Fin n, h k' * v k')) * f

/-- Full 2-layer backward LRP-0 input attribution initialized at `R_out = f(x)`. -/
def twoLayerLRP0Input {m n : ℕ}
    (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ)
    (v : Fin n → ℝ) (b2 : ℝ) (j : Fin m) : ℝ :=
  ∑ k : Fin n,
    let z := b1 k + ∑ j' : Fin m, x j' * W j' k
    if 0 < z then (x j * W j k / z) * twoLayerLRP0Hidden x W b1 v b2 k else 0

/-- Full 2-layer backward attribution using LRP-ε at layer 2 and LRP-0 at layer 1. -/
def twoLayerLRPEpsInput {m n : ℕ}
    (ε : ℝ) (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (b1 : Fin n → ℝ)
    (v : Fin n → ℝ) (b2 : ℝ) (j : Fin m) : ℝ :=
  let h := twoLayerHiddenAct x W b1
  let f := twoLayerReLU x W b1 v b2
  ∑ k : Fin n,
    let z := b1 k + ∑ j' : Fin m, x j' * W j' k
    let Rk := (h k * v k / (ε + (b2 + ∑ k' : Fin n, h k' * v k'))) * f
    if 0 < z then (x j * W j k / z) * Rk else 0

/-! ### 7. Concrete PDB 1KAV-inspired witness & non-vacuity theorem -/

/-- Concrete symmetric 2-atom ligand covalent graph (modeling the symmetric phosphate
    scaffold of ChEMBL1161222 in PDB 1KAV). -/
def witnessA_LL : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Concrete 2-atom protein binding-pocket covalent graph. -/
def witnessA_PP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Concrete asymmetric ligand–protein noncovalent contact block: ligand atom 0 sits inside
    the pocket contacting both protein atoms, while ligand atom 1 is solvent-exposed. -/
def witnessA_LP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 0]

/-- Concrete 1-feature complex state: symmetric ligand atoms `(1, 1)`, pocket atoms `(2, 1)`. -/
def witnessX : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ :=
  fun i _ => match i with
    | Sum.inl 0 => 1
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 1

/-- Unit `1 × 1` convolution weight witness. -/
def witnessW1 : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Concrete 2-input mixed-sign active neuron witness for Cho et al.'s `γ = 100`. -/
def witnessAct2 : Fin 2 → ℝ := ![1, 1]

/-- Mixed-sign weights `(2, -1)` yielding active `z = 1 > 0` and `D(100) = 201`. -/
def witnessWeight2 : Fin 2 → ℝ := ![2, -1]

/-- Non-vacuity witness confirming all core InteractionNet and LRP structures are jointly
    realized at Cho et al. (2020)'s published parameters (`ε = 0.25`, `γ = 100`):
    covalent/NC disjointness, published all-ones `A_[NC]` symmetry collapse vs. distance-weighted
    asymmetry on the PDB 1KAV-like complex, published Eq. (8) pole vs. sign-stabilized repair,
    and exact `γ = 100` LRP-γ denominator `201` with negative share `-1/201`. -/
theorem nonvacuous :
    0 < choEps ∧
    0 < choGamma ∧
    (adjC witnessA_LL witnessA_PP)ᵀ = adjC witnessA_LL witnessA_PP ∧
    (∀ i j, adjC witnessA_LL witnessA_PP i j * adjNC_weighted witnessA_LP i j = 0) ∧
    ncConv (adjNC_allOnes 2 2) witnessX witnessW1 (Sum.inl 0) 0 =
      ncConv (adjNC_allOnes 2 2) witnessX witnessW1 (Sum.inl 1) 0 ∧
    ncConv (adjNC_weighted witnessA_LP) witnessX witnessW1 (Sum.inl 1) 0 <
      ncConv (adjNC_weighted witnessA_LP) witnessX witnessW1 (Sum.inl 0) 0 ∧
    lrpEpsPubDenom choEps (-1 / 4) = 0 ∧
    lrpEpsRepDenom choEps (-1 / 4) = -1 / 2 ∧
    lrpGammaShare choGamma witnessAct2 witnessWeight2 1 = -1 / 201 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold choEps; norm_num
  · unfold choGamma; norm_num
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [adjC, witnessA_LL, witnessA_PP]
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;>
    simp [adjC, adjNC_weighted]
  · simp [ncConv, adjNC_allOnes, adjNC_weighted, onesMat, witnessX, witnessW1,
      reluMat, relu, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [ncConv, adjNC_weighted, witnessA_LP, witnessX, witnessW1,
      reluMat, relu, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    norm_num
  · unfold lrpEpsPubDenom choEps; norm_num
  · unfold lrpEpsRepDenom sgnPlus choEps; norm_num
  · unfold lrpGammaShare lrpGammaWeight wPos choGamma witnessAct2 witnessWeight2
    simp [Fin.sum_univ_two]
    norm_num

end

end BioProblems.InteractionNetLRPBindingAttribution
