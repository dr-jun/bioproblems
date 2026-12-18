import BioProblems.Statements.EMPLAHeterogeneousGraphAffinity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for EM-PLA: Environment-Aware Heterogeneous Graph-Based Multimodal Protein–Ligand Binding Affinity Prediction

Machine-verified Lean 4.33.1 + Mathlib proofs for all six theorem suites and four audited
published-paper errata of Xie, Zhang, Fan, Zhang & Lin (2025), *Bioinformatics* 41(7):btaf298,
PMC12255879, PMID:40354612, DOI:10.1093/bioinformatics/btaf298:

1. `solution_egnn_pocket_equivariance_and_multilayer_invariance`
2. `solution_multihead_cross_attention_bounds`
3. `solution_heterogeneous_sageconv_stability_and_eq3_erratum`
4. `solution_mse_convexity_and_metric_identities`
5. `solution_ols_sd_bound_and_published_table_errata`
6. `solution_multimodal_dilated_receptive_field_and_fusion`
-/

namespace BioProblems.EMPLAHeterogeneousGraphAffinity

noncomputable section

open Classical

/-! ### Helper Lemmas: Suite 1 (3D Orthogonal Geometry & EGNN) -/

private lemma orth3_entry {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (i j : Fin 3) :
    Q 0 i * Q 0 j + Q 1 i * Q 1 j + Q 2 i * Q 2 j = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun hQ i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h

private lemma dot3_matVec3_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u v : Fin 3 → ℝ) :
    dot3 (matVec3 Q u) (matVec3 Q v) = dot3 u v := by
  have h00 := orth3_entry hQ 0 0
  have h11 := orth3_entry hQ 1 1
  have h22 := orth3_entry hQ 2 2
  have h01 := orth3_entry hQ 0 1
  have h02 := orth3_entry hQ 0 2
  have h12 := orth3_entry hQ 1 2
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  unfold dot3 matVec3
  linear_combination
    (u 0 * v 0) * h00 + (u 1 * v 1) * h11 + (u 2 * v 2) * h22 +
    (u 0 * v 1 + u 1 * v 0) * h01 + (u 0 * v 2 + u 2 * v 0) * h02 +
    (u 1 * v 2 + u 2 * v 1) * h12

private lemma vecSub3_rigidAct (Q : Matrix (Fin 3) (Fin 3) ℝ) (t u v : Fin 3 → ℝ) :
    vecSub3 (rigidAct Q t u) (rigidAct Q t v) = matVec3 Q (vecSub3 u v) := by
  ext k
  unfold vecSub3 rigidAct matVec3
  ring

private lemma distSq3_rigidAct {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t u v : Fin 3 → ℝ) :
    distSq3 (rigidAct Q t u) (rigidAct Q t v) = distSq3 u v := by
  unfold distSq3 normSq3
  rw [vecSub3_rigidAct, dot3_matVec3_orth hQ]

private lemma distSq3_symm (u v : Fin 3 → ℝ) : distSq3 u v = distSq3 v u := by
  unfold distSq3 normSq3 dot3 vecSub3
  ring

private lemma pocketAdj_rigidAct {n : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t : Fin 3 → ℝ) (X : Fin n → Fin 3 → ℝ) (rSq : ℝ) (u v : Fin n) :
    pocketAdj (fun w => rigidAct Q t (X w)) rSq u v ↔ pocketAdj X rSq u v := by
  unfold pocketAdj
  rw [distSq3_rigidAct hQ]

private lemma pocketIndicator_rigidAct {n : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t : Fin 3 → ℝ) (X : Fin n → Fin 3 → ℝ) (rSq : ℝ) (u v : Fin n) :
    pocketIndicator (fun w => rigidAct Q t (X w)) rSq u v = pocketIndicator X rSq u v := by
  unfold pocketIndicator
  simp [pocketAdj_rigidAct hQ]

private lemma pocketIndicator_symm {n : ℕ} (X : Fin n → Fin 3 → ℝ) (rSq : ℝ) (u v : Fin n) :
    pocketIndicator X rSq u v = pocketIndicator X rSq v u := by
  unfold pocketIndicator pocketAdj
  have hiff : (u ≠ v ∧ distSq3 (X u) (X v) ≤ rSq) ↔ (v ≠ u ∧ distSq3 (X v) (X u) ≤ rSq) := by
    rw [ne_comm, distSq3_symm]
  simp [hiff]

private lemma egnnUpdateFeat_rigidAct {n d : ℕ} (L : EGNNLayer d)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t : Fin 3 → ℝ) (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ) :
    egnnUpdateFeat L V (fun w => rigidAct Q t (X w)) = egnnUpdateFeat L V X := by
  ext u r
  unfold egnnUpdateFeat egnnAggMsg egnnEdgeMsg
  simp only [pocketIndicator_rigidAct hQ, distSq3_rigidAct hQ]

private lemma egnnUpdateCoord_rigidAct {n d : ℕ} (L : EGNNLayer d)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t : Fin 3 → ℝ) (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ) (u : Fin n) :
    egnnUpdateCoord L V (fun w => rigidAct Q t (X w)) u =
      rigidAct Q t (egnnUpdateCoord L V X u) := by
  ext k
  unfold egnnUpdateCoord
  simp only [pocketIndicator_rigidAct hQ, distSq3_rigidAct hQ]
  let w : Fin n → ℝ := fun v =>
    pocketIndicator X L.rSq u v *
      L.phiCoord (L.phiEdge (V u) (V v) (distSq3 (X u) (X v)))
  change rigidAct Q t (X u) k +
      L.coordScale * ∑ v : Fin n, w v * (rigidAct Q t (X u) k - rigidAct Q t (X v) k) =
    rigidAct Q t (fun j => X u j + L.coordScale * ∑ v : Fin n, w v * (X u j - X v j)) k
  unfold rigidAct matVec3
  have hsum :
      ∑ v : Fin n, w v * ((Q k 0 * X u 0 + Q k 1 * X u 1 + Q k 2 * X u 2 + t k) -
        (Q k 0 * X v 0 + Q k 1 * X v 1 + Q k 2 * X v 2 + t k)) =
      Q k 0 * (∑ v : Fin n, w v * (X u 0 - X v 0)) +
      Q k 1 * (∑ v : Fin n, w v * (X u 1 - X v 1)) +
      Q k 2 * (∑ v : Fin n, w v * (X u 2 - X v 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    ring
  rw [hsum]
  ring

private lemma egnnStep_rigidAct {n d : ℕ} (L : EGNNLayer d)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (t : Fin 3 → ℝ) (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ) :
    egnnStep L (V, fun w => rigidAct Q t (X w)) =
      ((egnnStep L (V, X)).1, fun w => rigidAct Q t ((egnnStep L (V, X)).2 w)) := by
  unfold egnnStep
  refine Prod.ext (egnnUpdateFeat_rigidAct L hQ t V X) ?_
  ext w k
  exact congr_fun (egnnUpdateCoord_rigidAct L hQ t V X w) k

private lemma egnn_centroid_conservation {n d : ℕ} (L : EGNNLayer d)
    (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ)
    (hsym : ∀ h1 h2 r, L.phiEdge h1 h2 r = L.phiEdge h2 h1 r) (k : Fin 3) :
    ∑ u : Fin n, egnnUpdateCoord L V X u k = ∑ u : Fin n, X u k := by
  let w : Fin n → Fin n → ℝ := fun u v =>
    pocketIndicator X L.rSq u v *
      L.phiCoord (L.phiEdge (V u) (V v) (distSq3 (X u) (X v)))
  have hw_sym : ∀ u v, w u v = w v u := by
    intro u v
    dsimp only [w]
    rw [pocketIndicator_symm, distSq3_symm, hsym]
  have hzero : ∑ u : Fin n, ∑ v : Fin n, w u v * (X u k - X v k) = 0 := by
    have hsplit : ∑ u : Fin n, ∑ v : Fin n, w u v * (X u k - X v k) =
        (∑ u : Fin n, ∑ v : Fin n, w u v * X u k) -
        (∑ u : Fin n, ∑ v : Fin n, w u v * X v k) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * X v k) =
        ∑ u : Fin n, ∑ v : Fin n, w u v * X u k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro u _
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [hw_sym]
    rw [hswap, sub_self]
  unfold egnnUpdateCoord
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ u : Fin n, X u k) + L.coordScale * (∑ u : Fin n, ∑ v : Fin n, w u v * (X u k - X v k)) =
    ∑ u : Fin n, X u k
  rw [hzero, mul_zero, add_zero]

private lemma pocketIndicator_perm {n : ℕ} (X : Fin n → Fin 3 → ℝ) (rSq : ℝ)
    (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    pocketIndicator (X ∘ σ) rSq u v = pocketIndicator X rSq (σ u) (σ v) := by
  unfold pocketIndicator pocketAdj
  have hne : (u ≠ v) ↔ (σ u ≠ σ v) := by
    constructor
    · intro h hEq; exact h (σ.injective hEq)
    · intro h hEq; exact h (congr_arg σ hEq)
  simp only [hne, Function.comp_apply]
  split_ifs <;> rfl

private lemma egnnUpdateFeat_perm {n d : ℕ} (L : EGNNLayer d) (σ : Equiv.Perm (Fin n))
    (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ) :
    egnnUpdateFeat L (V ∘ σ) (X ∘ σ) = (egnnUpdateFeat L V X) ∘ σ := by
  ext u r
  unfold egnnUpdateFeat egnnAggMsg egnnEdgeMsg
  simp only [Function.comp_apply]
  congr 1
  ext c
  have hsum :
      ∑ v : Fin n, pocketIndicator (X ∘ σ) L.rSq u v *
        L.phiEdge (V (σ u)) (V (σ v)) (distSq3 (X (σ u)) (X (σ v))) c =
      ∑ v : Fin n, pocketIndicator X L.rSq (σ u) v *
        L.phiEdge (V (σ u)) (V v) (distSq3 (X (σ u)) (X v)) c := by
    simp_rw [pocketIndicator_perm]
    exact Equiv.sum_comp σ (fun v =>
      pocketIndicator X L.rSq (σ u) v *
        L.phiEdge (V (σ u)) (V v) (distSq3 (X (σ u)) (X v)) c)
  exact hsum

private lemma egnnUpdateCoord_perm {n d : ℕ} (L : EGNNLayer d) (σ : Equiv.Perm (Fin n))
    (V : Fin n → Fin d → ℝ) (X : Fin n → Fin 3 → ℝ) :
    egnnUpdateCoord L (V ∘ σ) (X ∘ σ) = (egnnUpdateCoord L V X) ∘ σ := by
  ext u k
  unfold egnnUpdateCoord
  simp only [Function.comp_apply]
  congr 2
  simp_rw [pocketIndicator_perm]
  exact Equiv.sum_comp σ (fun v =>
    pocketIndicator X L.rSq (σ u) v *
      L.phiCoord (L.phiEdge (V (σ u)) (V v) (distSq3 (X (σ u)) (X v))) *
      (X (σ u) k - X v k))

/-- Theorem 1: Exact `E(3)`-equivariance of pocket EGNN coordinates, `E(3)`-invariance of pairwise
    distances, `5 Å` contact graph, node features `V_p^{i+1}`, and 3-layer concatenated readout
    `P_{3d} = Concat(V_p^1, V_p^2, V_p^3)`, centroid conservation, and permutation equivariance. -/
theorem solution_egnn_pocket_equivariance_and_multilayer_invariance :
    TargetEGNNPocketEquivariance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ t u v
    exact ⟨dot3_matVec3_orth hQ u v, distSq3_rigidAct hQ t u v⟩
  · intro n d L Q hQ t V X
    exact ⟨fun u v => pocketAdj_rigidAct hQ t X L.rSq u v,
           egnnUpdateFeat_rigidAct L hQ t V X,
           fun u => egnnUpdateCoord_rigidAct L hQ t V X u⟩
  · intro n d L V X hsym k
    exact egnn_centroid_conservation L V X hsym k
  · intro n d L0 L1 L2 Q hQ t V0 X0
    have hs1 := egnnStep_rigidAct L0 hQ t V0 X0
    have hs2 := egnnStep_rigidAct L1 hQ t (egnnStep L0 (V0, X0)).1 (egnnStep L0 (V0, X0)).2
    have hs3 := egnnStep_rigidAct L2 hQ t
      (egnnStep L1 (egnnStep L0 (V0, X0))).1 (egnnStep L1 (egnnStep L0 (V0, X0))).2
    constructor
    · ext u l r
      unfold egnn3LayerP3d
      rw [hs1, hs2, hs3]
    · intro u
      unfold egnn3LayerX3
      rw [hs1, hs2, hs3]
  · intro n d L σ V X
    exact ⟨egnnUpdateFeat_perm L σ V X, egnnUpdateCoord_perm L σ V X⟩

/-! ### Helper Lemmas: Suite 2 (Multi-Head Cross-Attention & Softmax Lipschitz) -/

private lemma softmax_denom_pos {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    0 < ∑ k : Fin m, Real.exp (z k) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun k _ => Real.exp_pos (z k)) hne

private lemma softmaxWeight_pos {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (j : Fin m) :
    0 < softmaxWeight z j :=
  div_pos (Real.exp_pos (z j)) (softmax_denom_pos hm z)

private lemma softmaxWeight_sum_one {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    ∑ j : Fin m, softmaxWeight z j = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (softmax_denom_pos hm z))

private lemma softmaxWeight_le_one {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (j : Fin m) :
    softmaxWeight z j ≤ 1 := by
  have hsum := softmaxWeight_sum_one hm z
  have hle : softmaxWeight z j ≤ ∑ k : Fin m, softmaxWeight z k :=
    Finset.single_le_sum (fun k _ => (softmaxWeight_pos hm z k).le) (Finset.mem_univ j)
  linarith

private lemma softmaxWeight_shift {m : ℕ} (z : Fin m → ℝ) (c : ℝ) (j : Fin m) :
    softmaxWeight (fun k => z k + c) j = softmaxWeight z j := by
  unfold softmaxWeight
  simp only [Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right (Real.exp (z j)) (∑ k : Fin m, Real.exp (z k)) (ne_of_gt (Real.exp_pos c))

private lemma softmax_convex_hull {m : ℕ} (hm : 0 < m) (z v : Fin m → ℝ) {a b : ℝ}
    (ha : ∀ j, a ≤ v j) (hb : ∀ j, v j ≤ b) :
    a ≤ ∑ j : Fin m, softmaxWeight z j * v j ∧ ∑ j : Fin m, softmaxWeight z j * v j ≤ b := by
  have hsum := softmaxWeight_sum_one hm z
  constructor
  · calc a = (∑ j : Fin m, softmaxWeight z j) * a := by rw [hsum, one_mul]
      _ = ∑ j : Fin m, softmaxWeight z j * a := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin m, softmaxWeight z j * v j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ha j) (softmaxWeight_pos hm z j).le)
  · calc ∑ j : Fin m, softmaxWeight z j * v j
        ≤ ∑ j : Fin m, softmaxWeight z j * b :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (softmaxWeight_pos hm z j).le)
      _ = (∑ j : Fin m, softmaxWeight z j) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hsum, one_mul]

private lemma softmax_abs_le {m : ℕ} (hm : 0 < m) (z v : Fin m → ℝ) {M : ℝ}
    (_hM : 0 ≤ M) (hv : ∀ j, |v j| ≤ M) :
    |∑ j : Fin m, softmaxWeight z j * v j| ≤ M := by
  have hbounds := softmax_convex_hull hm z v
    (fun j => (abs_le.mp (hv j)).1) (fun j => (abs_le.mp (hv j)).2)
  exact abs_le.mpr hbounds

private lemma softmax_sq_le {m : ℕ} (hm : 0 < m) (z v : Fin m → ℝ) :
    (∑ j : Fin m, softmaxWeight z j * v j) ^ 2 ≤ ∑ j : Fin m, softmaxWeight z j * (v j) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => Real.sqrt (softmaxWeight z j))
    (fun j => Real.sqrt (softmaxWeight z j) * v j)
  have h1 : (∑ j : Fin m, Real.sqrt (softmaxWeight z j) * (Real.sqrt (softmaxWeight z j) * v j)) =
      ∑ j : Fin m, softmaxWeight z j * v j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← mul_assoc, Real.mul_self_sqrt (softmaxWeight_pos hm z j).le]
  have h2 : (∑ j : Fin m, (Real.sqrt (softmaxWeight z j)) ^ 2) = 1 := by
    calc ∑ j : Fin m, (Real.sqrt (softmaxWeight z j)) ^ 2
        = ∑ j : Fin m, softmaxWeight z j :=
          Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (softmaxWeight_pos hm z j).le)
      _ = 1 := softmaxWeight_sum_one hm z
  have h3 : (∑ j : Fin m, (Real.sqrt (softmaxWeight z j) * v j) ^ 2) =
      ∑ j : Fin m, softmaxWeight z j * (v j) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_pow, Real.sq_sqrt (softmaxWeight_pos hm z j).le]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

private lemma softmaxExpect_hasDerivAt {m : ℕ} (hm : 0 < m) (z u v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (softmaxExpect z u v) (softmaxCov (fun k => z k + t * u k) u v) t := by
  let e : Fin m → ℝ → ℝ := fun j s => Real.exp (z j + s * u j)
  let num : ℝ → ℝ := fun s => ∑ j : Fin m, e j s * v j
  let den : ℝ → ℝ := fun s => ∑ j : Fin m, e j s
  have heq : softmaxExpect z u v = fun s => num s / den s := by
    ext s
    unfold softmaxExpect softmaxWeight
    simp only [num, den, e, Finset.sum_div, div_mul_eq_mul_div]
  have hterm_e : ∀ j : Fin m, HasDerivAt (e j) (e j t * u j) t := by
    intro j
    have hlin : HasDerivAt (fun s => z j + s * u j) (u j) t := by
      simpa using ((hasDerivAt_id t).mul_const (u j)).const_add (z j)
    simpa [e] using hlin.exp
  have hden : HasDerivAt den (∑ j : Fin m, e j t * u j) t := by
    simpa [den] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m)))
      (fun j _ => hterm_e j)
  have hnum : HasDerivAt num (∑ j : Fin m, e j t * u j * v j) t := by
    simpa [num] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m)))
      (fun j _ => (hterm_e j).mul_const (v j))
  have hden_pos : 0 < den t := softmax_denom_pos hm (fun k => z k + t * u k)
  have hdiv := hnum.div hden (ne_of_gt hden_pos)
  suffices hval : softmaxCov (fun k => z k + t * u k) u v =
      ((∑ j : Fin m, e j t * u j * v j) * den t - num t * (∑ j : Fin m, e j t * u j)) / (den t) ^ 2 by
    rw [heq, hval]
    exact hdiv
  -- Show softmaxCov equals the quotient-rule derivative
  unfold softmaxCov softmaxWeight
  set D := ∑ k : Fin m, Real.exp (z k + t * u k)
  have hDne : D ≠ 0 := ne_of_gt hden_pos
  have hsum_w : (∑ j : Fin m, Real.exp (z j + t * u j) / D) = 1 :=
    softmaxWeight_sum_one hm (fun k => z k + t * u k)
  set mu := ∑ k : Fin m, (Real.exp (z k + t * u k) / D) * u k
  set mv := ∑ k : Fin m, (Real.exp (z k + t * u k) / D) * v k
  have hcov_expand :
      ∑ j : Fin m, (Real.exp (z j + t * u j) / D) * (u j - mu) * (v j - mv) =
      (∑ j : Fin m, (Real.exp (z j + t * u j) / D) * u j * v j) - mu * mv := by
    have h1 : ∀ j : Fin m,
        (Real.exp (z j + t * u j) / D) * (u j - mu) * (v j - mv) =
        (Real.exp (z j + t * u j) / D) * u j * v j -
        mv * ((Real.exp (z j + t * u j) / D) * u j) -
        mu * ((Real.exp (z j + t * u j) / D) * v j) +
        (mu * mv) * (Real.exp (z j + t * u j) / D) := by
      intro j; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_w]
    change (∑ j : Fin m, Real.exp (z j + t * u j) / D * u j * v j) - mv * mu - mu * mv +
        mu * mv * 1 = _
    ring
  rw [hcov_expand]
  have hnum_eq : num t = D * mv := by
    simp only [num, mv, e, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp [hDne]
  have hden'_eq : (∑ j : Fin m, e j t * u j) = D * mu := by
    simp only [mu, e, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp [hDne]
  have hnum'_eq : (∑ j : Fin m, e j t * u j * v j) =
      D * ∑ j : Fin m, (Real.exp (z j + t * u j) / D) * u j * v j := by
    simp only [e, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp [hDne]
  have hden_eq : den t = D := rfl
  rw [hnum_eq, hden'_eq, hnum'_eq, hden_eq]
  field_simp [hDne]

private lemma softmax_var_le {m : ℕ} (hm : 0 < m) (z u : Fin m → ℝ) {Mu : ℝ}
    (hMu : 0 ≤ Mu) (hu : ∀ j, |u j| ≤ Mu) :
    ∑ j : Fin m, softmaxWeight z j * (u j - ∑ k : Fin m, softmaxWeight z k * u k) ^ 2 ≤ Mu ^ 2 := by
  set mu := ∑ k : Fin m, softmaxWeight z k * u k
  have hsum_w := softmaxWeight_sum_one hm z
  have hexpand :
      ∑ j : Fin m, softmaxWeight z j * (u j - mu) ^ 2 =
      (∑ j : Fin m, softmaxWeight z j * (u j) ^ 2) - mu ^ 2 := by
    have h1 : ∀ j : Fin m,
        softmaxWeight z j * (u j - mu) ^ 2 =
        softmaxWeight z j * (u j) ^ 2 - 2 * mu * (softmaxWeight z j * u j) +
        mu ^ 2 * softmaxWeight z j := by
      intro j; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_w]
    change (∑ j : Fin m, softmaxWeight z j * (u j) ^ 2) - 2 * mu * mu + mu ^ 2 * 1 = _
    ring
  rw [hexpand]
  have hsq_le : ∑ j : Fin m, softmaxWeight z j * (u j) ^ 2 ≤ Mu ^ 2 := by
    calc ∑ j : Fin m, softmaxWeight z j * (u j) ^ 2
        ≤ ∑ j : Fin m, softmaxWeight z j * Mu ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro j _
          refine mul_le_mul_of_nonneg_left ?_ (softmaxWeight_pos hm z j).le
          have habs := hu j
          nlinarith [sq_abs (u j), abs_nonneg (u j)]
      _ = (∑ j : Fin m, softmaxWeight z j) * Mu ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = Mu ^ 2 := by rw [hsum_w, one_mul]
  nlinarith [sq_nonneg mu]

private lemma softmaxCov_abs_le {m : ℕ} (hm : 0 < m) (z u v : Fin m → ℝ) {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hu : ∀ j, |u j| ≤ Mu) (hv : ∀ j, |v j| ≤ Mv) :
    |softmaxCov z u v| ≤ Mu * Mv := by
  set mu := ∑ k : Fin m, softmaxWeight z k * u k
  set mv := ∑ k : Fin m, softmaxWeight z k * v k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => Real.sqrt (softmaxWeight z j) * (u j - mu))
    (fun j => Real.sqrt (softmaxWeight z j) * (v j - mv))
  have hlhs :
      (∑ j : Fin m, (Real.sqrt (softmaxWeight z j) * (u j - mu)) *
        (Real.sqrt (softmaxWeight z j) * (v j - mv))) = softmaxCov z u v := by
    unfold softmaxCov
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsq := Real.mul_self_sqrt (softmaxWeight_pos hm z j).le
    calc Real.sqrt (softmaxWeight z j) * (u j - mu) *
            (Real.sqrt (softmaxWeight z j) * (v j - mv))
        = (Real.sqrt (softmaxWeight z j) * Real.sqrt (softmaxWeight z j)) *
            (u j - mu) * (v j - mv) := by ring
      _ = softmaxWeight z j * (u j - mu) * (v j - mv) := by rw [hsq]
  have hr1 : (∑ j : Fin m, (Real.sqrt (softmaxWeight z j) * (u j - mu)) ^ 2) =
      ∑ j : Fin m, softmaxWeight z j * (u j - mu) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_pow, Real.sq_sqrt (softmaxWeight_pos hm z j).le]
  have hr2 : (∑ j : Fin m, (Real.sqrt (softmaxWeight z j) * (v j - mv)) ^ 2) =
      ∑ j : Fin m, softmaxWeight z j * (v j - mv) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_pow, Real.sq_sqrt (softmaxWeight_pos hm z j).le]
  rw [hlhs, hr1, hr2] at hcs
  have hvu := softmax_var_le hm z u hMu hu
  have hvv := softmax_var_le hm z v hMv hv
  have hvar_u_nn : 0 ≤ ∑ j : Fin m, softmaxWeight z j * (u j - mu) ^ 2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (softmaxWeight_pos hm z j).le (sq_nonneg _))
  have hsq_bound : (softmaxCov z u v) ^ 2 ≤ (Mu * Mv) ^ 2 := by
    calc (softmaxCov z u v) ^ 2
        ≤ (∑ j : Fin m, softmaxWeight z j * (u j - mu) ^ 2) *
          (∑ j : Fin m, softmaxWeight z j * (v j - mv) ^ 2) := hcs
      _ ≤ Mu ^ 2 * Mv ^ 2 := mul_le_mul hvu hvv
          (Finset.sum_nonneg (fun j _ => mul_nonneg (softmaxWeight_pos hm z j).le (sq_nonneg _)))
          (sq_nonneg Mu)
      _ = (Mu * Mv) ^ 2 := by ring
  have hnn : 0 ≤ Mu * Mv := mul_nonneg hMu hMv
  exact abs_le_of_sq_le_sq hsq_bound hnn

private lemma softmax_lipschitz {m : ℕ} (hm : 0 < m) (z z' v : Fin m → ℝ) {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hz : ∀ j, |z' j - z j| ≤ Mu) (hv : ∀ j, |v j| ≤ Mv) :
    |∑ j : Fin m, softmaxWeight z' j * v j - ∑ j : Fin m, softmaxWeight z j * v j| ≤ Mu * Mv := by
  let u : Fin m → ℝ := fun j => z' j - z j
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := softmaxExpect z u v)
    (f' := fun t => softmaxCov (fun k => z k + t * u k) u v)
    (s := Set.univ) (x := (0 : ℝ)) (y := (1 : ℝ)) (C := Mu * Mv)
    (fun t _ => (softmaxExpect_hasDerivAt hm z u v t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs]
      exact softmaxCov_abs_le hm (fun k => z k + t * u k) u v hMu hMv hz hv)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have hg0 : softmaxExpect z u v 0 = ∑ j : Fin m, softmaxWeight z j * v j := by
    unfold softmaxExpect; simp
  have hg1 : softmaxExpect z u v 1 = ∑ j : Fin m, softmaxWeight z' j * v j := by
    unfold softmaxExpect
    refine Finset.sum_congr rfl ?_
    intro j _
    congr 1
    have hfun : (fun k => z k + 1 * u k) = z' := by
      ext k; simp [u]
    rw [hfun]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hg1, hg0] at hmvt
  simpa [Finset.sum_sub_distrib] using hmvt

private lemma attentionHead_perm_kv {Lq Lk dk dv : ℕ}
    (Q : Fin Lq → Fin dk → ℝ) (K : Fin Lk → Fin dk → ℝ) (V : Fin Lk → Fin dv → ℝ)
    (π : Equiv.Perm (Fin Lk)) (p : Fin Lq) (r : Fin dv) :
    attentionHead Q (K ∘ π) (V ∘ π) p r = attentionHead Q K V p r := by
  unfold attentionHead softmaxWeight scaledDotLogit
  have hden :
      (∑ k : Fin Lk, Real.exp ((∑ c : Fin dk, Q p c * (K ∘ π) k c) / Real.sqrt (dk : ℝ))) =
      ∑ k : Fin Lk, Real.exp ((∑ c : Fin dk, Q p c * K k c) / Real.sqrt (dk : ℝ)) :=
    Equiv.sum_comp π (fun k => Real.exp ((∑ c : Fin dk, Q p c * K k c) / Real.sqrt (dk : ℝ)))
  simp_rw [hden]
  exact Equiv.sum_comp π (fun j =>
    Real.exp ((∑ c : Fin dk, Q p c * K j c) / Real.sqrt (dk : ℝ)) /
      (∑ k : Fin Lk, Real.exp ((∑ c : Fin dk, Q p c * K k c) / Real.sqrt (dk : ℝ))) * V j r)

/-- Theorem 2: Multi-head scaled dot-product Cross-Attention simplex normalization, shift
    invariance, convex-hull / `ℓ_∞` and `ℓ_2` contractions, exact covariance derivative & tight
    `1 / √d_k` Lipschitz stability, key-value permutation invariance, and 2-head `W^O` bound. -/
theorem solution_multihead_cross_attention_bounds : TargetMultiHeadCrossAttention := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm z v c a b M
    refine ⟨fun j => ⟨softmaxWeight_pos hm z j, softmaxWeight_le_one hm z j⟩,
            softmaxWeight_sum_one hm z,
            fun j => softmaxWeight_shift z c j,
            fun ha hb => softmax_convex_hull hm z v ha hb,
            fun hM hv => softmax_abs_le hm z v hM hv⟩
  · intro Lq Lk dk dv hLk Q K V M hV p
    calc ∑ r : Fin dv, (attentionHead Q K V p r) ^ 2
        ≤ ∑ r : Fin dv, ∑ j : Fin Lk, softmaxWeight (scaledDotLogit Q K p) j * (V j r) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro r _
          exact softmax_sq_le hLk (scaledDotLogit Q K p) (fun j => V j r)
      _ = ∑ j : Fin Lk, ∑ r : Fin dv, softmaxWeight (scaledDotLogit Q K p) j * (V j r) ^ 2 :=
          Finset.sum_comm
      _ = ∑ j : Fin Lk, softmaxWeight (scaledDotLogit Q K p) j * (∑ r : Fin dv, (V j r) ^ 2) := by
          refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ j : Fin Lk, softmaxWeight (scaledDotLogit Q K p) j * M ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul_of_nonneg_left (hV j) (softmaxWeight_pos hLk _ j).le
      _ = (∑ j : Fin Lk, softmaxWeight (scaledDotLogit Q K p) j) * M ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = M ^ 2 := by rw [softmaxWeight_sum_one hLk, one_mul]
  · intro m hm z z' u v t Mu Mv
    refine ⟨softmaxExpect_hasDerivAt hm z u v t, ?_⟩
    intro hMu hMv hz hv
    have hlip := softmax_lipschitz hm z z' v hMu hMv hz hv
    simpa [Finset.sum_sub_distrib] using hlip
  · intro Lq Lk dk dv hLk hdk Q Q' K K' V p r Δ Mv hΔ hMv hdot hV
    have hsq_pos : 0 < Real.sqrt (dk : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdk)
    have hMu : 0 ≤ Δ / Real.sqrt (dk : ℝ) := div_nonneg hΔ hsq_pos.le
    have hlogit : ∀ j : Fin Lk, |scaledDotLogit Q' K' p j - scaledDotLogit Q K p j| ≤
        Δ / Real.sqrt (dk : ℝ) := by
      intro j
      unfold scaledDotLogit
      rw [← sub_div, abs_div, abs_of_pos hsq_pos]
      exact div_le_div_of_nonneg_right (hdot j) hsq_pos.le
    have hlip := softmax_lipschitz hLk (scaledDotLogit Q K p) (scaledDotLogit Q' K' p)
      (fun j => V j r) hMu hMv hlogit hV
    unfold attentionHead
    simpa [Finset.sum_sub_distrib] using hlip
  · intro Lq Lk dq dkv dk dv dout hLk Q K V WQ1 WQ2 WK1 WK2 WV1 WV2 WO1 WO2 π M CO
    constructor
    · intro p o
      unfold crossAttention2
      have hK1 : linProj (K ∘ π) WK1 = (linProj K WK1) ∘ π := rfl
      have hV1 : linProj (V ∘ π) WV1 = (linProj V WV1) ∘ π := rfl
      have hK2 : linProj (K ∘ π) WK2 = (linProj K WK2) ∘ π := rfl
      have hV2 : linProj (V ∘ π) WV2 = (linProj V WV2) ∘ π := rfl
      rw [hK1, hV1, hK2, hV2]
      have ha1 : ∀ r, attentionHead (linProj Q WQ1) (linProj K WK1 ∘ π) (linProj V WV1 ∘ π) p r =
          attentionHead (linProj Q WQ1) (linProj K WK1) (linProj V WV1) p r :=
        fun r => attentionHead_perm_kv _ _ _ π p r
      have ha2 : ∀ r, attentionHead (linProj Q WQ2) (linProj K WK2 ∘ π) (linProj V WV2 ∘ π) p r =
          attentionHead (linProj Q WQ2) (linProj K WK2) (linProj V WV2) p r :=
        fun r => attentionHead_perm_kv _ _ _ π p r
      simp_rw [ha1, ha2]
    · intro hM hV1 hV2 hWO p o
      unfold crossAttention2
      set A1 := attentionHead (linProj Q WQ1) (linProj K WK1) (linProj V WV1)
      set A2 := attentionHead (linProj Q WQ2) (linProj K WK2) (linProj V WV2)
      have hA1 : ∀ r, |A1 p r| ≤ M := fun r =>
        softmax_abs_le hLk (scaledDotLogit (linProj Q WQ1) (linProj K WK1) p)
          (fun j => linProj V WV1 j r) hM (fun j => hV1 j r)
      have hA2 : ∀ r, |A2 p r| ≤ M := fun r =>
        softmax_abs_le hLk (scaledDotLogit (linProj Q WQ2) (linProj K WK2) p)
          (fun j => linProj V WV2 j r) hM (fun j => hV2 j r)
      have hb1 : |∑ r : Fin dv, A1 p r * WO1 r o| ≤ (∑ r : Fin dv, |WO1 r o|) * M := by
        calc |∑ r : Fin dv, A1 p r * WO1 r o|
            ≤ ∑ r : Fin dv, |A1 p r * WO1 r o| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin dv, |A1 p r| * |WO1 r o| := by simp_rw [abs_mul]
          _ ≤ ∑ r : Fin dv, M * |WO1 r o| :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hA1 r) (abs_nonneg _))
          _ = (∑ r : Fin dv, |WO1 r o|) * M := by rw [← Finset.mul_sum, mul_comm]
      have hb2 : |∑ r : Fin dv, A2 p r * WO2 r o| ≤ (∑ r : Fin dv, |WO2 r o|) * M := by
        calc |∑ r : Fin dv, A2 p r * WO2 r o|
            ≤ ∑ r : Fin dv, |A2 p r * WO2 r o| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin dv, |A2 p r| * |WO2 r o| := by simp_rw [abs_mul]
          _ ≤ ∑ r : Fin dv, M * |WO2 r o| :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hA2 r) (abs_nonneg _))
          _ = (∑ r : Fin dv, |WO2 r o|) * M := by rw [← Finset.mul_sum, mul_comm]
      calc |(∑ r : Fin dv, A1 p r * WO1 r o) + (∑ r : Fin dv, A2 p r * WO2 r o)|
          ≤ |∑ r : Fin dv, A1 p r * WO1 r o| + |∑ r : Fin dv, A2 p r * WO2 r o| :=
            abs_add_le _ _
        _ ≤ (∑ r : Fin dv, |WO1 r o|) * M + (∑ r : Fin dv, |WO2 r o|) * M := add_le_add hb1 hb2
        _ = ((∑ r : Fin dv, |WO1 r o|) + (∑ r : Fin dv, |WO2 r o|)) * M := by ring
        _ ≤ CO * M := mul_le_mul_of_nonneg_right (hWO o) hM

/-! ### Helper Lemmas: Suite 3 (Heterogeneous `SAGEConv` & Published Errata 1–2) -/

private lemma meanAgg_perm {nSrc dSrc : ℕ} (nbr : Fin nSrc → Prop)
    (σ : Equiv.Perm (Fin nSrc)) (X : Fin nSrc → Fin dSrc → ℝ) (c : Fin dSrc) :
    meanAgg (fun v => nbr (σ v)) (X ∘ σ) c = meanAgg nbr X c := by
  unfold meanAgg
  have hcard :
      (Finset.univ.filter (fun v : Fin nSrc => nbr (σ v))).card =
      (Finset.univ.filter nbr).card := by
    have h1 : (Finset.univ.filter (fun v : Fin nSrc => nbr (σ v))).card =
        ∑ v : Fin nSrc, if nbr (σ v) then (1 : ℕ) else 0 := by
      simp
    have h2 : (Finset.univ.filter nbr).card =
        ∑ v : Fin nSrc, if nbr v then (1 : ℕ) else 0 := by
      simp
    rw [h1, h2]
    exact Equiv.sum_comp σ (fun v => if nbr v then (1 : ℕ) else 0)
  have hsum :
      (∑ v ∈ Finset.univ.filter (fun v : Fin nSrc => nbr (σ v)), (X ∘ σ) v c) =
      ∑ v ∈ Finset.univ.filter nbr, X v c := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Equiv.sum_comp σ (fun v => if nbr v then X v c else 0)
  simp only [hcard, hsum]

private lemma sageConv_perm {nDst nSrc dDst dSrc dOut : ℕ}
    (Wself : Fin dDst → Fin dOut → ℝ) (Wnbr : Fin dSrc → Fin dOut → ℝ)
    (adj : Fin nDst → Fin nSrc → Prop)
    (σdst : Equiv.Perm (Fin nDst)) (σsrc : Equiv.Perm (Fin nSrc))
    (Xdst : Fin nDst → Fin dDst → ℝ) (Xsrc : Fin nSrc → Fin dSrc → ℝ) :
    sageConv Wself Wnbr (fun u v => adj (σdst u) (σsrc v)) (Xdst ∘ σdst) (Xsrc ∘ σsrc) =
      (sageConv Wself Wnbr adj Xdst Xsrc) ∘ σdst := by
  ext u o
  unfold sageConv
  simp only [Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [meanAgg_perm (adj (σdst u)) σsrc Xsrc c]

private lemma meanAgg_abs_le {nSrc dSrc : ℕ} (nbr : Fin nSrc → Prop)
    (X : Fin nSrc → Fin dSrc → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ v c, |X v c| ≤ M) (c : Fin dSrc) :
    |meanAgg nbr X c| ≤ M := by
  unfold meanAgg
  set S := Finset.univ.filter nbr
  by_cases hcard : S.card = 0
  · simp [hcard, hM]
  · simp only [hcard, ↓reduceIte]
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    calc |(1 / (S.card : ℝ)) * ∑ v ∈ S, X v c|
        = (1 / (S.card : ℝ)) * |∑ v ∈ S, X v c| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
      _ ≤ (1 / (S.card : ℝ)) * ∑ v ∈ S, |X v c| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hpos).le
      _ ≤ (1 / (S.card : ℝ)) * ∑ _v ∈ S, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _ => hX v c))
            (one_div_pos.mpr hpos).le
      _ = (1 / (S.card : ℝ)) * ((S.card : ℝ) * M) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = M := by field_simp [ne_of_gt hpos]

private lemma sageConv_abs_le {nDst nSrc dDst dSrc dOut : ℕ}
    (Wself : Fin dDst → Fin dOut → ℝ) (Wnbr : Fin dSrc → Fin dOut → ℝ)
    (adj : Fin nDst → Fin nSrc → Prop)
    (Xdst : Fin nDst → Fin dDst → ℝ) (Xsrc : Fin nSrc → Fin dSrc → ℝ)
    {Mdst Msrc α β : ℝ} (hMdst : 0 ≤ Mdst) (hMsrc : 0 ≤ Msrc)
    (hα : matColL1Bound Wself α) (hβ : matColL1Bound Wnbr β)
    (hXdst : ∀ u c, |Xdst u c| ≤ Mdst) (hXsrc : ∀ v c, |Xsrc v c| ≤ Msrc)
    (u : Fin nDst) (o : Fin dOut) :
    |sageConv Wself Wnbr adj Xdst Xsrc u o| ≤ α * Mdst + β * Msrc := by
  unfold sageConv
  have h1 : |∑ c : Fin dDst, Xdst u c * Wself c o| ≤ α * Mdst := by
    calc |∑ c : Fin dDst, Xdst u c * Wself c o|
        ≤ ∑ c : Fin dDst, |Xdst u c * Wself c o| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : Fin dDst, |Xdst u c| * |Wself c o| := by simp_rw [abs_mul]
      _ ≤ ∑ c : Fin dDst, Mdst * |Wself c o| :=
        Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (hXdst u c) (abs_nonneg _))
      _ = (∑ c : Fin dDst, |Wself c o|) * Mdst := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ α * Mdst := mul_le_mul_of_nonneg_right (hα.2 o) hMdst
  have h2 : |∑ c : Fin dSrc, meanAgg (adj u) Xsrc c * Wnbr c o| ≤ β * Msrc := by
    calc |∑ c : Fin dSrc, meanAgg (adj u) Xsrc c * Wnbr c o|
        ≤ ∑ c : Fin dSrc, |meanAgg (adj u) Xsrc c * Wnbr c o| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : Fin dSrc, |meanAgg (adj u) Xsrc c| * |Wnbr c o| := by simp_rw [abs_mul]
      _ ≤ ∑ c : Fin dSrc, Msrc * |Wnbr c o| :=
        Finset.sum_le_sum (fun c _ =>
          mul_le_mul_of_nonneg_right (meanAgg_abs_le (adj u) Xsrc hMsrc hXsrc c) (abs_nonneg _))
      _ = (∑ c : Fin dSrc, |Wnbr c o|) * Msrc := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ β * Msrc := mul_le_mul_of_nonneg_right (hβ.2 o) hMsrc
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma hgtRolloutPublished_env_indep {Nc Ne dc de : ℕ} (layers : ℕ → HGTLayer dc de)
    (adjCC : Fin Nc → Fin Nc → Prop) (adjCE : Fin Ne → Fin Nc → Prop)
    (k : ℕ) (Vc0 : Fin Nc → Fin dc → ℝ) (Ve0 Ve0' : Fin Ne → Fin de → ℝ) :
    (hgtRolloutPublished layers adjCC adjCE k (Vc0, Ve0)).1 =
    (hgtRolloutPublished layers adjCC adjCE k (Vc0, Ve0')).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold hgtRolloutPublished hgtLayerPublished
    dsimp only
    rw [ih]

/-- Theorem 3: Heterogeneous `SAGEConv` permutation equivariance, `E(3)`-invariance of
    distance-based message passing, exact `ℓ_∞` multi-layer stability, plus verbatim Published
    Erratum 1 (Eq. 3 LHS clash / Step-2 overwrite / zero environmental sensitivity) and Published
    Erratum 2 (Sec. 2.2.3 `A_l` vs `A_c` dimension collision). -/
theorem solution_heterogeneous_sageconv_stability_and_eq3_erratum :
    TargetHeterogeneousSAGEConvAndEq3Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Nc Ne dc de L adjEC adjCC adjCE σc σe Vc Ve
    unfold hgtLayerRepaired
    dsimp only
    have hs1 : sageConv L.W1Self L.W1Nbr (fun u e => adjEC (σc u) (σe e)) (Vc ∘ σc) (Ve ∘ σe) =
        (sageConv L.W1Self L.W1Nbr adjEC Vc Ve) ∘ σc :=
      sageConv_perm L.W1Self L.W1Nbr adjEC σc σe Vc Ve
    rw [hs1]
    have hs2 :
        sageConv L.W2Self L.W2Nbr (fun u v => adjCC (σc u) (σc v))
          ((sageConv L.W1Self L.W1Nbr adjEC Vc Ve) ∘ σc)
          ((sageConv L.W1Self L.W1Nbr adjEC Vc Ve) ∘ σc) =
        (sageConv L.W2Self L.W2Nbr adjCC
          (sageConv L.W1Self L.W1Nbr adjEC Vc Ve)
          (sageConv L.W1Self L.W1Nbr adjEC Vc Ve)) ∘ σc :=
      sageConv_perm L.W2Self L.W2Nbr adjCC σc σc _ _
    rw [hs2]
    have hs3 :
        sageConv L.W3Self L.W3Nbr (fun e u => adjCE (σe e) (σc u)) (Ve ∘ σe)
          ((sageConv L.W2Self L.W2Nbr adjCC
            (sageConv L.W1Self L.W1Nbr adjEC Vc Ve)
            (sageConv L.W1Self L.W1Nbr adjEC Vc Ve)) ∘ σc) =
        (sageConv L.W3Self L.W3Nbr adjCE Ve
          (sageConv L.W2Self L.W2Nbr adjCC
            (sageConv L.W1Self L.W1Nbr adjEC Vc Ve)
            (sageConv L.W1Self L.W1Nbr adjEC Vc Ve))) ∘ σe :=
      sageConv_perm L.W3Self L.W3Nbr adjCE σe σc Ve _
    rw [hs3]
  · intro Nc Ne dc de layers Q hQ t X rSq k Vc0 Ve0
    have hadj : pocketAdj (fun w => rigidAct Q t (X w)) rSq = pocketAdj X rSq := by
      ext u v
      exact pocketAdj_rigidAct hQ t X rSq u v
    rw [hadj]
  · intro Nc Ne dc de L adjEC adjCC adjCE Vc Ve Mc Me α1 β1 α2 β2 α3 β3
      hMc hMe hα1 hβ1 hα2 hβ2 hα3 hβ3 hVc hVe
    unfold hgtLayerRepaired
    dsimp only
    set VcMid := sageConv L.W1Self L.W1Nbr adjEC Vc Ve
    set M1 := α1 * Mc + β1 * Me
    have hM1_nn : 0 ≤ M1 := add_nonneg (mul_nonneg hα1.1 hMc) (mul_nonneg hβ1.1 hMe)
    have hVcMid : ∀ u c, |VcMid u c| ≤ M1 := fun u c =>
      sageConv_abs_le L.W1Self L.W1Nbr adjEC Vc Ve hMc hMe hα1 hβ1 hVc hVe u c
    set VcNext := sageConv L.W2Self L.W2Nbr adjCC VcMid VcMid
    have hVcNext : ∀ u c, |VcNext u c| ≤ (α2 + β2) * M1 := by
      intro u c
      have h := sageConv_abs_le L.W2Self L.W2Nbr adjCC VcMid VcMid hM1_nn hM1_nn hα2 hβ2
        hVcMid hVcMid u c
      linarith
    have hM2_nn : 0 ≤ (α2 + β2) * M1 := mul_nonneg (add_nonneg hα2.1 hβ2.1) hM1_nn
    refine ⟨hVcNext, fun e c =>
      sageConv_abs_le L.W3Self L.W3Nbr adjCE Ve VcNext hMe hM2_nn hα3 hβ3 hVe hVcNext e c⟩
  · intro Nc Ne dc de layers adjEC adjCC adjCE Vc0 Ve0 M hM hL hVc0 hVe0 k
    induction k with
    | zero => exact ⟨hVc0, hVe0⟩
    | succ k ih =>
      obtain ⟨α1, β1, α2, β2, α3, β3, hα1, hβ1, hs1, hα2, hβ2, hs2, hα3, hβ3, hs3⟩ := hL k
      unfold hgtRolloutRepaired hgtLayerRepaired
      dsimp only
      set st := hgtRolloutRepaired layers adjEC adjCC adjCE k (Vc0, Ve0)
      have hmid : ∀ u c, |sageConv (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2 u c| ≤ M := by
        intro u c
        have h := sageConv_abs_le (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2
          hM hM hα1 hβ1 ih.1 ih.2 u c
        nlinarith
      have hcnext : ∀ u c, |sageConv (layers k).W2Self (layers k).W2Nbr adjCC
          (sageConv (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2)
          (sageConv (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2) u c| ≤ M := by
        intro u c
        have h := sageConv_abs_le (layers k).W2Self (layers k).W2Nbr adjCC _ _
          hM hM hα2 hβ2 hmid hmid u c
        nlinarith
      have henext : ∀ e c, |sageConv (layers k).W3Self (layers k).W3Nbr adjCE st.2
          (sageConv (layers k).W2Self (layers k).W2Nbr adjCC
            (sageConv (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2)
            (sageConv (layers k).W1Self (layers k).W1Nbr adjEC st.1 st.2)) e c| ≤ M := by
        intro e c
        have h := sageConv_abs_le (layers k).W3Self (layers k).W3Nbr adjCE st.2 _
          hM hM hα3 hβ3 ih.2 hcnext e c
        nlinarith
      exact ⟨hcnext, henext⟩
  · intro Nc Ne dc de layers adjCC adjCE k Vc0 Ve0 Ve0'
    exact hgtRolloutPublished_env_indep layers adjCC adjCE k Vc0 Ve0 Ve0'
  · -- Concrete witness for Published Erratum 1 (Eq. 3)
    let L : HGTLayer 1 1 :=
      { W1Self := fun _ _ => 0
        W1Nbr := fun _ _ => 1
        W2Self := fun _ _ => 1
        W2Nbr := fun _ _ => 0
        W3Self := fun _ _ => 0
        W3Nbr := fun _ _ => 0 }
    let Vc0 : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
    let Ve0 : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let Ve0' : Fin 1 → Fin 1 → ℝ := fun _ _ => 2
    refine ⟨L, Vc0, Ve0, Ve0', ?_, ?_, ?_⟩
    · intro heq
      have h := congr_fun (congr_fun heq 0) 0
      simp [L, Vc0, Ve0, hgtStep1, hgtStep2Published, sageConv, meanAgg] at h
    · rfl
    · intro heq
      have h := congr_fun (congr_fun heq 0) 0
      simp [L, Vc0, Ve0, Ve0', hgtLayerRepaired, sageConv, meanAgg] at h
  · exact ⟨rfl, rfl, by decide⟩

/-! ### Helper Lemmas: Suite 4 (`L_MSE` Convexity, Bias–Variance & Metrics) -/

private lemma sum_centered_eq_zero {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i - sampleMean v) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]
  ring

private lemma sampleMean_affine {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (a b : ℝ) :
    sampleMean (fun i => a * v i + b) = a * sampleMean v + b := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]

private lemma mseLoss_nonneg {N : ℕ} (y yhat : Fin N → ℝ) : 0 ≤ mseLoss y yhat := by
  unfold mseLoss
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg (fun i _ => sq_nonneg _))

private lemma mseLoss_eq_zero_iff {N : ℕ} (hN : 0 < N) (y yhat : Fin N → ℝ) :
    mseLoss y yhat = 0 ↔ yhat = y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold mseLoss
  constructor
  · intro h
    have hsum : ∑ i : Fin N, (y i - yhat i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with hinv | hsum
      · exfalso; exact ne_of_gt (one_div_pos.mpr hNpos) hinv
      · exact hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i - yhat i))).mp hsum
    ext i
    have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    linarith
  · intro h
    rw [h]
    simp

private lemma mseLoss_convex_excess {N : ℕ} (y u v : Fin N → ℝ) (t : ℝ) :
    t * mseLoss y u + (1 - t) * mseLoss y v -
      mseLoss y (fun i => t * u i + (1 - t) * v i) = t * (1 - t) * mseLoss u v := by
  unfold mseLoss
  have hmul :
      t * ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - u i) ^ 2) +
      (1 - t) * ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - v i) ^ 2) -
      (1 / (N : ℝ)) * ∑ i : Fin N, (y i - (t * u i + (1 - t) * v i)) ^ 2 =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (t * (y i - u i) ^ 2 + (1 - t) * (y i - v i) ^ 2 -
          (y i - (t * u i + (1 - t) * v i)) ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hmul]
  have hterm :
      (∑ i : Fin N, (t * (y i - u i) ^ 2 + (1 - t) * (y i - v i) ^ 2 -
          (y i - (t * u i + (1 - t) * v i)) ^ 2)) =
      ∑ i : Fin N, (t * (1 - t)) * (u i - v i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hterm, ← Finset.mul_sum]
  ring

private lemma mseLoss_hasDerivAt {N : ℕ} (y yhat h : Fin N → ℝ) :
    HasDerivAt (fun s => mseLoss y (fun i => yhat i + s * h i))
      ((2 / (N : ℝ)) * ∑ i : Fin N, (yhat i - y i) * h i) 0 := by
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun s => (y i - (yhat i + s * h i)) ^ 2)
        (2 * (yhat i - y i) * h i) 0 := by
    intro i
    have h1 : HasDerivAt (fun s => yhat i + s * h i) (h i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (yhat i)
    have hlin : HasDerivAt (fun s => y i - (yhat i + s * h i)) (-h i) 0 := by
      simpa using h1.const_sub (y i)
    have hsq := hlin.pow 2
    have hval : 2 * (yhat i - y i) * h i =
        ↑2 * (y i - (yhat i + 0 * h i)) ^ (2 - 1) * (-h i) := by ring
    rw [hval]
    exact hsq
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) (fun i _ => hterm i)
  have hscaled := hsum.const_mul (1 / (N : ℝ))
  have h2 : (2 / (N : ℝ)) * ∑ i : Fin N, (yhat i - y i) * h i =
      (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (yhat i - y i) * h i := by
    have hs : ∑ i : Fin N, 2 * (yhat i - y i) * h i = 2 * ∑ i : Fin N, (yhat i - y i) * h i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hs]; ring
  unfold mseLoss
  rw [h2]
  exact hscaled

private lemma mseLoss_bias_variance {N : ℕ} (hN : 0 < N) (y yhat : Fin N → ℝ) :
    mseLoss y yhat =
      (sampleMean (fun i => yhat i - y i)) ^ 2 + popVar (fun i => yhat i - y i) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let e : Fin N → ℝ := fun i => yhat i - y i
  set me := sampleMean e
  have hcen : ∑ i : Fin N, (e i - me) = 0 := sum_centered_eq_zero hN e
  have hsum_eq :
      ∑ i : Fin N, (y i - yhat i) ^ 2 =
      (∑ i : Fin N, (e i - me) ^ 2) + (N : ℝ) * me ^ 2 := by
    have h1 : ∀ i : Fin N, (y i - yhat i) ^ 2 =
        (e i - me) ^ 2 + (2 * me) * (e i - me) + me ^ 2 := by
      intro i; dsimp only [e]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcen, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold mseLoss popVar
  change (1 / (N : ℝ)) * ∑ i : Fin N, (y i - yhat i) ^ 2 =
    me ^ 2 + (1 / (N : ℝ)) * ∑ i : Fin N, (e i - me) ^ 2
  rw [hsum_eq]
  field_simp [hNne]
  ring

private lemma mseLoss_const {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (c : ℝ) :
    mseLoss y (fun _ => c) = (c - sampleMean y) ^ 2 + popVar y := by
  have hbv := mseLoss_bias_variance hN y (fun _ => c)
  have hmean : sampleMean (fun i => c - y i) = c - sampleMean y := by
    have h := sampleMean_affine hN y (-1) c
    have hfun : (fun i => (-1 : ℝ) * y i + c) = (fun i => c - y i) := by ext i; ring
    rw [hfun] at h
    linarith
  have hvar : popVar (fun i => c - y i) = popVar y := by
    unfold popVar
    rw [hmean]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hbv, hmean, hvar]

private lemma mae_le_rmse_le_sqrtN_mae {N : ℕ} (hN : 0 < N) (y yhat : Fin N → ℝ) :
    0 ≤ mae y yhat ∧ mae y yhat ≤ rmse y yhat ∧ rmse y yhat ≤ Real.sqrt (N : ℝ) * mae y yhat := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmae_nn : 0 ≤ mae y yhat :=
    mul_nonneg (one_div_nonneg.mpr hNpos.le) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  refine ⟨hmae_nn, ?_, ?_⟩
  · -- mae ≤ rmse via Cauchy-Schwarz
    unfold rmse
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun i => |y i - yhat i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    unfold mae mseLoss
    have h1 : ((1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|) ^ 2 =
        ((∑ i : Fin N, |y i - yhat i|) ^ 2) / ((N : ℝ) ^ 2) := by ring
    rw [h1]
    rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
    have h2 : (1 / (N : ℝ)) * (∑ i : Fin N, (y i - yhat i) ^ 2) * (N : ℝ) ^ 2 =
        (N : ℝ) * ∑ i : Fin N, (y i - yhat i) ^ 2 := by
      field_simp [ne_of_gt hNpos]
    linarith
  · -- rmse ≤ √N * mae via ∑ a_i^2 ≤ (∑ a_i)^2 for a_i ≥ 0
    have hsum_le : ∑ i : Fin N, (y i - yhat i) ^ 2 ≤ (∑ i : Fin N, |y i - yhat i|) ^ 2 := by
      have hsq : ∀ i : Fin N, (y i - yhat i) ^ 2 = |y i - yhat i| ^ 2 := fun i => (sq_abs _).symm
      simp_rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
    have hrhs_nn : 0 ≤ Real.sqrt (N : ℝ) * mae y yhat :=
      mul_nonneg (Real.sqrt_nonneg _) hmae_nn
    unfold rmse
    refine (Real.sqrt_le_iff).mpr ⟨hrhs_nn, ?_⟩
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    unfold mseLoss mae
    have h2 : (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|) ^ 2 =
        (1 / (N : ℝ)) * (∑ i : Fin N, |y i - yhat i|) ^ 2 := by
      field_simp [ne_of_gt hNpos]
    rw [h2]
    exact mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hNpos.le)

private lemma pearsonR_abs_le_one {N : ℕ} (y yhat : Fin N → ℝ) : |pearsonR y yhat| ≤ 1 := by
  unfold pearsonR
  dsimp only
  set Syy := ∑ i : Fin N, (y i - sampleMean y) ^ 2
  set Shh := ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2
  set Syh := ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)
  have hSyy_nn : 0 ≤ Syy := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hShh_nn : 0 ≤ Shh := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hden_nn : 0 ≤ Real.sqrt Syy * Real.sqrt Shh :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hden : Real.sqrt Syy * Real.sqrt Shh = 0
  · rw [hden]; simp
  · have hden_pos : 0 < Real.sqrt Syy * Real.sqrt Shh := lt_of_le_of_ne hden_nn (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hcs : Syh ^ 2 ≤ (Real.sqrt Syy * Real.sqrt Shh) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hSyy_nn, Real.sq_sqrt hShh_nn]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => y i - sampleMean y) (fun i => yhat i - sampleMean yhat)
    exact abs_le_of_sq_le_sq hcs hden_pos.le

private lemma pearsonR_affine {N : ℕ} (y yhat : Fin N → ℝ) (a b : ℝ) :
    (0 < a → pearsonR y (fun i => a * yhat i + b) = pearsonR y yhat) ∧
    (a < 0 → pearsonR y (fun i => a * yhat i + b) = -pearsonR y yhat) := by
  by_cases hN0 : N = 0
  · subst hN0
    unfold pearsonR
    simp
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    have hdiff : ∀ i : Fin N,
        (a * yhat i + b) - sampleMean (fun j => a * yhat j + b) =
        a * (yhat i - sampleMean yhat) := by
      intro i
      rw [sampleMean_affine hN yhat a b]
      ring
    have hnum :
        ∑ i : Fin N, (y i - sampleMean y) *
          ((a * yhat i + b) - sampleMean (fun j => a * yhat j + b)) =
        a * ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat) := by
      simp_rw [hdiff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hden :
        ∑ i : Fin N, ((a * yhat i + b) - sampleMean (fun j => a * yhat j + b)) ^ 2 =
        a ^ 2 * ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 := by
      simp_rw [hdiff, mul_pow, ← Finset.mul_sum]
    have hsqrt :
        Real.sqrt (a ^ 2 * ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) =
        |a| * Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
    constructor
    · intro ha
      unfold pearsonR
      dsimp only
      rw [hnum, hden, hsqrt, abs_of_pos ha]
      have hne : a ≠ 0 := ne_of_gt ha
      calc (a * ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              (a * Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)))
          = (a * ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (a * (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2))) := by ring
        _ = (∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)) :=
            mul_div_mul_left _ _ hne
    · intro ha
      unfold pearsonR
      dsimp only
      rw [hnum, hden, hsqrt, abs_of_neg ha]
      have hne : a ≠ 0 := ne_of_lt ha
      calc (a * ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              (-a * Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)))
          = -((a * ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (a * (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)))) := by ring
        _ = -((∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
            (Real.sqrt (∑ i : Fin N, (y i - sampleMean y) ^ 2) *
              Real.sqrt (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2))) := by
            rw [mul_div_mul_left _ _ hne]

private lemma ciKernel_bounds (u v : ℝ) : 0 ≤ ciKernel u v ∧ ciKernel u v ≤ 1 := by
  unfold ciKernel
  split_ifs <;> norm_num

private lemma ciKernel_neg (u v : ℝ) : ciKernel (-u) (-v) = 1 - ciKernel u v := by
  unfold ciKernel
  by_cases h1 : v < u
  · have h2 : ¬ (-v < -u) := by linarith
    have h3 : ¬ (-u = -v) := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : u = v
    · subst h2
      simp only [lt_irrefl, ↓reduceIte]
      norm_num
    · have h3 : -v < -u := by
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · linarith
        · exact absurd hgt h1
      simp [h1, h2, h3]

private lemma ciKernel_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (u v : ℝ) :
    ciKernel (φ u) (φ v) = ciKernel u v := by
  unfold ciKernel
  have hlt : (φ v < φ u) ↔ (v < u) := hφ.lt_iff_lt
  have heq : (φ u = φ v) ↔ (u = v) := hφ.injective.eq_iff
  simp [hlt, heq]

/-- Theorem 4: Exact `L_MSE` strict convexity & strong-convexity quadratic excess, unique global
    minimizer, directional gradient, bias–variance decomposition, Cauchy–Schwarz `MAE ≤ RMSE ≤
    √N · MAE`, Pearson `|R| ≤ 1` & affine laws, and Concordance Index (`CI`) properties. -/
theorem solution_mse_convexity_and_metric_identities : TargetMSELossAndMetrics := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN y yhat u v h t c
    refine ⟨mseLoss_nonneg y yhat,
            mseLoss_eq_zero_iff hN y yhat,
            mseLoss_convex_excess y u v t,
            ?_,
            mseLoss_hasDerivAt y yhat h,
            mseLoss_bias_variance hN y yhat,
            mseLoss_const hN y c⟩
    intro ht0 ht1 huv
    have hex := mseLoss_convex_excess y u v t
    have hpos_mse : 0 < mseLoss u v := by
      refine lt_of_le_of_ne (mseLoss_nonneg u v) ?_
      intro hzero
      exact huv ((mseLoss_eq_zero_iff hN u v).mp hzero.symm).symm
    have hprod : 0 < t * (1 - t) * mseLoss u v :=
      mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hpos_mse
    linarith
  · intro N hN y yhat
    exact mae_le_rmse_le_sqrtN_mae hN y yhat
  · intro N y yhat a b
    exact ⟨pearsonR_abs_le_one y yhat, (pearsonR_affine y yhat a b).1,
      (pearsonR_affine y yhat a b).2⟩
  · intro N y yhat c φ
    constructor
    · intro hne
      have hcard_pos : (0 : ℝ) < ((orderedPairs y).card : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      have hcard_ne : ((orderedPairs y).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold concordanceIndex
        exact mul_nonneg (one_div_nonneg.mpr hcard_pos.le)
          (Finset.sum_nonneg (fun p _ => (ciKernel_bounds _ _).1))
      · unfold concordanceIndex
        calc (1 / ((orderedPairs y).card : ℝ)) * ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2)
            ≤ (1 / ((orderedPairs y).card : ℝ)) * ∑ _p ∈ orderedPairs y, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum (fun p _ => (ciKernel_bounds _ _).2))
                (one_div_nonneg.mpr hcard_pos.le)
          _ = 1 := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              field_simp [hcard_ne]
      · unfold concordanceIndex
        have hconst : ciKernel c c = (1 / 2 : ℝ) := by
          unfold ciKernel; simp
        simp_rw [hconst, Finset.sum_const, nsmul_eq_mul]
        field_simp [hcard_ne]
      · unfold concordanceIndex
        simp_rw [ciKernel_neg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp [hcard_ne]
    · intro hφ
      unfold concordanceIndex
      congr 1
      refine Finset.sum_congr rfl ?_
      intro p _
      exact ciKernel_strictMono hφ (yhat p.1) (yhat p.2)

/-! ### Helper Lemmas: Suite 5 (OLS Regression `SD` & Published Errata 3–4) -/

private lemma ols_orthogonal_decomp {N : ℕ} (hN2 : 2 ≤ N) (y yhat : Fin N → ℝ)
    (hShh : ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 ≠ 0) (a b : ℝ) :
    ∑ i : Fin N, (y i - (a * yhat i + b)) ^ 2 =
      (∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2) +
      (a - olsSlope y yhat) ^ 2 * (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) +
      (N : ℝ) * ((b - olsIntercept y yhat) + (a - olsSlope y yhat) * sampleMean yhat) ^ 2 := by
  have hN : 0 < N := by omega
  set my := sampleMean y
  set mh := sampleMean yhat
  set a0 := olsSlope y yhat
  set b0 := olsIntercept y yhat
  set Δa := a - a0
  set Δc := (b - b0) + Δa * mh
  have hsum_y : ∑ i : Fin N, (y i - my) = 0 := sum_centered_eq_zero hN y
  have hsum_h : ∑ i : Fin N, (yhat i - mh) = 0 := sum_centered_eq_zero hN yhat
  -- Residual `r i = (y i - my) - a0 * (yhat i - mh) = y i - (a0 * yhat i + b0)`
  let r : Fin N → ℝ := fun i => y i - (a0 * yhat i + b0)
  have hr_eq : ∀ i : Fin N, r i = (y i - my) - a0 * (yhat i - mh) := by
    intro i; dsimp only [r, b0, olsIntercept]; ring
  have hsum_r : ∑ i : Fin N, r i = 0 := by
    calc ∑ i : Fin N, r i
        = ∑ i : Fin N, ((y i - my) - a0 * (yhat i - mh)) :=
          Finset.sum_congr rfl (fun i _ => hr_eq i)
      _ = (∑ i : Fin N, (y i - my)) - a0 * (∑ i : Fin N, (yhat i - mh)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [hsum_y, hsum_h]; ring
  have hsum_rh : ∑ i : Fin N, r i * (yhat i - mh) = 0 := by
    have hexp : ∀ i : Fin N, r i * (yhat i - mh) =
        (y i - my) * (yhat i - mh) - a0 * (yhat i - mh) ^ 2 := by
      intro i; rw [hr_eq]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) -
      ((∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) /
        (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2)) *
      (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) = 0
    rw [div_mul_cancel₀ _ hShh, sub_self]
  have hsplit : ∀ i : Fin N,
      (y i - (a * yhat i + b)) ^ 2 =
      (r i) ^ 2 + Δa ^ 2 * (yhat i - mh) ^ 2 + Δc ^ 2 -
      (2 * Δa) * (r i * (yhat i - mh)) -
      (2 * Δc) * r i +
      (2 * Δa * Δc) * (yhat i - mh) := by
    intro i
    have hlin : y i - (a * yhat i + b) = r i - Δa * (yhat i - mh) - Δc := by
      dsimp only [r, Δa, Δc, b0, olsIntercept]; ring
    rw [hlin]
    ring
  calc ∑ i : Fin N, (y i - (a * yhat i + b)) ^ 2
      = ∑ i : Fin N, ((r i) ^ 2 + Δa ^ 2 * (yhat i - mh) ^ 2 + Δc ^ 2 -
          (2 * Δa) * (r i * (yhat i - mh)) - (2 * Δc) * r i +
          (2 * Δa * Δc) * (yhat i - mh)) :=
        Finset.sum_congr rfl (fun i _ => hsplit i)
    _ = (∑ i : Fin N, (r i) ^ 2) + Δa ^ 2 * (∑ i : Fin N, (yhat i - mh) ^ 2) +
          (N : ℝ) * Δc ^ 2 - (2 * Δa) * (∑ i : Fin N, r i * (yhat i - mh)) -
          (2 * Δc) * (∑ i : Fin N, r i) + (2 * Δa * Δc) * (∑ i : Fin N, (yhat i - mh)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i : Fin N, (r i) ^ 2) + Δa ^ 2 * (∑ i : Fin N, (yhat i - mh) ^ 2) +
          (N : ℝ) * Δc ^ 2 := by
        rw [hsum_rh, hsum_r, hsum_h]; ring

private lemma ols_rss_eq {N : ℕ} (y yhat : Fin N → ℝ)
    (hShh : ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 ≠ 0) :
    ∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2 =
      (∑ i : Fin N, (y i - sampleMean y) ^ 2) -
      (∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)) ^ 2 /
        (∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2) := by
  set my := sampleMean y
  set mh := sampleMean yhat
  set Syy := ∑ i : Fin N, (y i - my) ^ 2
  set Shh := ∑ i : Fin N, (yhat i - mh) ^ 2
  set Syh := ∑ i : Fin N, (y i - my) * (yhat i - mh)
  set a0 := Syh / Shh
  have hterm : ∀ i : Fin N,
      (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2 =
      (y i - my) ^ 2 - (2 * a0) * ((y i - my) * (yhat i - mh)) +
      a0 ^ 2 * (yhat i - mh) ^ 2 := by
    intro i
    unfold olsIntercept olsSlope
    change (y i - (a0 * yhat i + (my - a0 * mh))) ^ 2 = _
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change Syy - 2 * a0 * Syh + a0 ^ 2 * Shh = Syy - Syh ^ 2 / Shh
  dsimp only [a0]
  field_simp [hShh]
  ring

private lemma olsSD_sq_eq {N : ℕ} (hN2 : 2 ≤ N) (y yhat : Fin N → ℝ)
    (hShh : ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 ≠ 0)
    (hSyy : ∑ i : Fin N, (y i - sampleMean y) ^ 2 ≠ 0) :
    (olsSD y yhat) ^ 2 = sampleVar y * (1 - (pearsonR y yhat) ^ 2) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hrad_nn : 0 ≤ (1 / ((N : ℝ) - 1)) *
      ∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hN1_pos.le) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  unfold olsSD regSD
  rw [Real.sq_sqrt hrad_nn, ols_rss_eq y yhat hShh]
  set Syy := ∑ i : Fin N, (y i - sampleMean y) ^ 2
  set Shh := ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2
  set Syh := ∑ i : Fin N, (y i - sampleMean y) * (yhat i - sampleMean yhat)
  have hSyy_nn : 0 ≤ Syy := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hShh_nn : 0 ≤ Shh := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hRsq : (pearsonR y yhat) ^ 2 = Syh ^ 2 / (Syy * Shh) := by
    unfold pearsonR
    rw [div_pow, mul_pow, Real.sq_sqrt hSyy_nn, Real.sq_sqrt hShh_nn]
  rw [hRsq]
  unfold sampleVar
  change (1 / ((N : ℝ) - 1)) * (Syy - Syh ^ 2 / Shh) =
    (1 / ((N : ℝ) - 1)) * Syy * (1 - Syh ^ 2 / (Syy * Shh))
  field_simp [hSyy, hShh, ne_of_gt hN1_pos]

private lemma olsSD_le_rmse_bound {N : ℕ} (hN2 : 2 ≤ N) (y yhat : Fin N → ℝ)
    (hShh : ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 ≠ 0) :
    (olsSD y yhat) ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (rmse y yhat) ^ 2 ∧
    olsSD y yhat ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) * rmse y yhat := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdecomp := ols_orthogonal_decomp hN2 y yhat hShh 1 0
  have hShh_nn : 0 ≤ ∑ i : Fin N, (yhat i - sampleMean yhat) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hrss_le :
      ∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2 ≤
      ∑ i : Fin N, (y i - yhat i) ^ 2 := by
    have h10 : ∑ i : Fin N, (y i - (1 * yhat i + 0)) ^ 2 = ∑ i : Fin N, (y i - yhat i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h10] at hdecomp
    nlinarith [sq_nonneg (1 - olsSlope y yhat),
      sq_nonneg ((0 - olsIntercept y yhat) + (1 - olsSlope y yhat) * sampleMean yhat)]
  have hrad_nn : 0 ≤ (1 / ((N : ℝ) - 1)) *
      ∑ i : Fin N, (y i - (olsSlope y yhat * yhat i + olsIntercept y yhat)) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hN1_pos.le) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hsq : (olsSD y yhat) ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (rmse y yhat) ^ 2 := by
    unfold olsSD regSD rmse
    rw [Real.sq_sqrt hrad_nn, Real.sq_sqrt (mseLoss_nonneg y yhat)]
    unfold mseLoss
    have hrhs : ((N : ℝ) / ((N : ℝ) - 1)) * ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - yhat i) ^ 2) =
        (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (y i - yhat i) ^ 2 := by
      field_simp [ne_of_gt hN_pos, ne_of_gt hN1_pos]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hrss_le (one_div_nonneg.mpr hN1_pos.le)
  refine ⟨hsq, ?_⟩
  have hsd_nn : 0 ≤ olsSD y yhat := Real.sqrt_nonneg _
  have hrmse_nn : 0 ≤ rmse y yhat := Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) * rmse y yhat :=
    mul_nonneg (Real.sqrt_nonneg _) hrmse_nn
  have hsq2 : (olsSD y yhat) ^ 2 ≤ (Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) * rmse y yhat) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN_pos.le hN1_pos.le)]
    exact hsq
  nlinarith

/-- Theorem 5: Exact OLS orthogonal decomposition, dataset-invariant identity `SD^2 = s_y^2 (1 - R^2)`,
    universal bound `SD^2 ≤ (N / (N - 1)) · RMSE^2`, plus verbatim Published Erratum 3 (Table 1
    OnionNet Core-290 impossibility vs EM-PLA CSAR-36/51 validity) and Published Erratum 4
    (Sec. 3.2 ablation direction & denominator inversion vs Table 4). -/
theorem solution_ols_sd_bound_and_published_table_errata : TargetOLSSDBoundAndTableAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN2 y yhat hShh
    refine ⟨fun a b => ols_orthogonal_decomp hN2 y yhat hShh a b,
            fun hSyy => olsSD_sq_eq hN2 y yhat hShh hSyy,
            (olsSD_le_rmse_bound hN2 y yhat hShh).1,
            (olsSD_le_rmse_bound hN2 y yhat hShh).2⟩
  · -- Published Erratum 3: Table 1 OnionNet Core-290 non-existence
    rintro ⟨y, yhat, hShh, hrmse, hsd⟩
    have hbound := (olsSD_le_rmse_bound (by decide : 2 ≤ 290) y yhat hShh).1
    rw [hrmse, hsd] at hbound
    norm_num at hbound
  · -- EM-PLA CSAR-36 and CSAR-51 SD > RMSE consistency
    norm_num
  · -- General denominator-inversion lemma
    intro a b ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    have hb : 0 < b := lt_trans ha hab
    constructor
    · rw [div_lt_div_iff₀ hb ha]
      nlinarith
    · field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hba]
  · -- Exact Table 4 Core-290 ablation audit (Published Erratum 4)
    norm_num

/-! ### Helper Lemmas: Suite 6 (1D Dilated CNN Receptive Fields & Adam Decay) -/

private lemma dilatedRFRec_eq (k : ℕ) (d : ℕ → ℕ) (L : ℕ) :
    dilatedRFRec k d L = 1 + (k - 1) * ∑ l ∈ Finset.range L, d l := by
  induction L with
  | zero => simp [dilatedRFRec]
  | succ L ih =>
    rw [dilatedRFRec, ih, Finset.sum_range_succ, mul_add]
    omega

private lemma sum_pow_two_range (L : ℕ) :
    ∑ l ∈ Finset.range L, 2 ^ l = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega

private lemma linear_lt_exp_minus_one {L : ℕ} (hL : 2 ≤ L) : L < 2 ^ L - 1 := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma sum_lrStage (eta0 gamma : ℝ) (hgamma : gamma ≠ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, lrStage eta0 gamma j = eta0 * (1 - gamma ^ k) / (1 - gamma) := by
  have h1 : 1 - gamma ≠ 0 := sub_ne_zero.mpr (Ne.symm hgamma)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold lrStage
    field_simp [h1]
    ring

/-- Theorem 6: Exact 1D dilated CNN receptive-field recurrence, exponential dyadic advantage for
    EM-PLA's 5-layer protein `[1, 2, 4, 8, 16]` and 4-layer ligand `[1, 2, 4, 8]` branches, and
    Adam step-decay learning-rate convergence ceiling (`1 / 9000`). -/
theorem solution_multimodal_dilated_receptive_field_and_fusion :
    TargetMultimodalDilatedReceptiveFieldAndFusion := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k L d
    exact dilatedRFRec_eq k d L
  · intro k L
    refine ⟨sum_pow_two_range L, ?_⟩
    rw [dilatedRFRec_eq, sum_pow_two_range]
  · intro k L hk hL
    rw [dilatedRFRec_eq, dilatedRFRec_eq, sum_pow_two_range]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hlt := linear_lt_exp_minus_one hL
    have hk1 : 0 < k - 1 := by omega
    have hmul : (k - 1) * L < (k - 1) * (2 ^ L - 1) := Nat.mul_lt_mul_of_pos_left hlt hk1
    omega
  · decide
  · intro eta0 gamma heta hgp hglt k
    have h1 : 0 < 1 - gamma := sub_pos.mpr hglt
    have hpow : 0 < gamma ^ k := pow_pos hgp k
    have hsum := sum_lrStage eta0 gamma (ne_of_lt hglt) k
    refine ⟨mul_pos heta hpow, ?_, hsum, ?_⟩
    · unfold lrStage
      rw [pow_succ]
      nlinarith [mul_pos heta hpow]
    · rw [hsum]
      rw [div_lt_div_iff_of_pos_right h1]
      nlinarith
  · unfold witnessTrain
    norm_num

end

end BioProblems.EMPLAHeterogeneousGraphAffinity
