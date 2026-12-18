import BioProblems.Statements.BalancedNeuralNetworkSymmetries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formal Proofs for Symmetries Constrain Dynamics in a Family of Balanced Neural Networks

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and 6 verbatim-verified published mathematical errata for:

A. K. Barreiro, J. N. Kutz & E. Shlizerman (2017),
*Symmetries Constrain Dynamics in a Family of Balanced Neural Networks*,
*Journal of Mathematical Neuroscience* 7:10 (2017), DOI:10.1186/s13408-017-0052-6, PMC5635020.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.BalancedNeuralNetworkSymmetries

noncomputable section

open Matrix Polynomial Finset

/-! ### Auxiliary Hyperbolic, Matrix & Combinatorial Helpers -/

private lemma network_N_pos (p : EINetworkParams) : 0 < p.N :=
  Nat.add_pos_left p.nE_pos p.nI

private lemma network_N_real_pos (p : EINetworkParams) : (0 : ℝ) < (p.N : ℝ) :=
  Nat.cast_pos.mpr (network_N_pos p)

private lemma network_sqrtN_pos (p : EINetworkParams) : 0 < Real.sqrt (p.N : ℝ) :=
  Real.sqrt_pos.mpr (network_N_real_pos p)

private lemma network_muI_neg (p : EINetworkParams) : p.μI < 0 := by
  unfold EINetworkParams.μI
  nlinarith [p.α_pos, p.μE_pos]

private lemma card_filter_lt_add (a b : ℕ) :
    (Finset.univ.filter (fun i : Fin (a + b) => i.val < a)).card = a := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (a + b) => i.val < a)).card =
        (Finset.univ : Finset (Fin a)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i1 _ i2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
  simpa using hbij

private lemma card_filter_not_lt_add (a b : ℕ) :
    (Finset.univ.filter (fun i : Fin (a + b) => ¬ i.val < a)).card = b := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (a + b) => ¬ i.val < a)).card =
        (Finset.univ : Finset (Fin b)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - a, ?_⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · have hge : ¬ i.val < a := (Finset.mem_filter.mp hi).2
      have hlt := i.isLt
      omega
    · intro i1 hi1 i2 hi2 h
      have h1 : ¬ i1.val < a := (Finset.mem_filter.mp hi1).2
      have h2 : ¬ i2.val < a := (Finset.mem_filter.mp hi2).2
      have hv : i1.val - a = i2.val - a := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨a + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
  simpa using hbij

private lemma card_filter_isExc (p : EINetworkParams) :
    (Finset.univ.filter (fun i : Fin p.N => p.isExc i)).card = p.nE :=
  card_filter_lt_add p.nE p.nI

private lemma card_filter_not_isExc (p : EINetworkParams) :
    (Finset.univ.filter (fun i : Fin p.N => ¬ p.isExc i)).card = p.nI :=
  card_filter_not_lt_add p.nE p.nI

private lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma tanh_zero_eq : Real.tanh 0 = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div]

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    linarith
  have h1 : |Real.sinh x| ^ 2 < |Real.cosh x| ^ 2 := by
    simpa [sq_abs] using hsq
  have h2 : |Real.sinh x| < |Real.cosh x| := by
    nlinarith [abs_nonneg (Real.sinh x), abs_nonneg (Real.cosh x)]
  rwa [abs_of_pos (Real.cosh_pos x)] at h2

private lemma one_sub_tanh_mul_pos (a b : ℝ) : 0 < 1 - Real.tanh a * Real.tanh b := by
  have ha := abs_lt.mp (abs_tanh_lt_one a)
  have hb := abs_lt.mp (abs_tanh_lt_one b)
  nlinarith

private lemma tanh_sub_identity (a b : ℝ) :
    Real.tanh a - Real.tanh b = Real.tanh (a - b) * (1 - Real.tanh a * Real.tanh b) := by
  have hca : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hcb : Real.cosh b ≠ 0 := ne_of_gt (Real.cosh_pos b)
  have hcab : Real.cosh (a - b) ≠ 0 := ne_of_gt (Real.cosh_pos (a - b))
  have hs : Real.sinh (a - b) = Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b := by
    rw [sub_eq_add_neg, Real.sinh_add, Real.sinh_neg, Real.cosh_neg]
    ring
  have hc : Real.cosh (a - b) = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b := by
    rw [sub_eq_add_neg, Real.cosh_add, Real.sinh_neg, Real.cosh_neg]
    ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [hca, hcb, hcab]
  rw [hs, hc]

private lemma mul_tanh_nonneg {g x : ℝ} (hg : 0 ≤ g) : 0 ≤ x * Real.tanh (g * x) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh (g * x) := Real.cosh_pos _
  rw [← mul_div_assoc]
  apply div_nonneg _ (le_of_lt hc)
  rcases le_or_gt 0 x with hx | hx
  · exact mul_nonneg hx (Real.sinh_nonneg_iff.mpr (mul_nonneg hg hx))
  · have hgx : g * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg (le_of_lt hx)
    have hsh : Real.sinh (g * x) ≤ 0 := Real.sinh_nonpos_iff.mpr hgx
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hx) hsh

private lemma mul_tanh_pos {g x : ℝ} (hg : 0 < g) (hx : x ≠ 0) :
    0 < x * Real.tanh (g * x) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh (g * x) := Real.cosh_pos _
  rw [← mul_div_assoc]
  apply div_pos _ hc
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · have hsh : Real.sinh (g * x) < 0 := Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hg hxlt)
    exact mul_pos_of_neg_of_neg hxlt hsh
  · have hsh : 0 < Real.sinh (g * x) := Real.sinh_pos_iff.mpr (mul_pos hg hxgt)
    exact mul_pos hxgt hsh

private lemma sinh_gt_self {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  have h1 : 1 + u < Real.exp u := by
    have h := Real.add_one_lt_exp (ne_of_gt hu)
    linarith
  have h2 : 1 - u < Real.exp (-u) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hu))
    linarith
  -- Stronger bound via derivative of sinh t - t:
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh t - 1) t :=
    fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hcont : ContinuousOn (fun x => Real.sinh x - x) (Set.Icc 0 u) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  obtain ⟨c, ⟨hc0, hcu⟩, hmean⟩ := exists_hasDerivAt_eq_slope (fun x => Real.sinh x - x)
    (fun t => Real.cosh t - 1) hu hcont (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hcs : 0 < Real.sinh c ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr hc0)
  have hcosh_gt : 1 < Real.cosh c := by
    have hsq := Real.cosh_sq_sub_sinh_sq c
    nlinarith [Real.cosh_pos c]
  have hpos : 0 < (Real.sinh u - u - (Real.sinh 0 - 0)) / (u - 0) := by
    rw [← hmean]; linarith
  rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hpos
  have := (div_pos_iff_of_pos_right hu).mp hpos
  linarith

private lemma tanh_lt_self {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (t * Real.sinh t) t := by
    intro t _
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    exact h2.congr_deriv (by simp [id])
  have hcont : ContinuousOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Icc 0 u) :=
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  obtain ⟨c, ⟨hc0, _⟩, hmean⟩ := exists_hasDerivAt_eq_slope
    (fun x => x * Real.cosh x - Real.sinh x) (fun t => t * Real.sinh t) hu hcont
    (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hcs_pos : 0 < c * Real.sinh c := mul_pos hc0 (Real.sinh_pos_iff.mpr hc0)
  have hnum_pos : 0 < u * Real.cosh u - Real.sinh u := by
    have hslope : 0 < (u * Real.cosh u - Real.sinh u - (0 * Real.cosh 0 - Real.sinh 0)) / (u - 0) := by
      rw [← hmean]; exact hcs_pos
    rw [zero_mul, Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right hu).mp hslope
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos u)]
  linarith

private lemma two_mul_div_sinh_two_lt_one {u : ℝ} (hu : 0 < u) :
    (2 * u) / Real.sinh (2 * u) < 1 := by
  have h2u : 0 < 2 * u := by linarith
  have hsh : 2 * u < Real.sinh (2 * u) := sinh_gt_self h2u
  exact (div_lt_one (lt_trans h2u hsh)).mpr hsh

private lemma u_div_tanh_gt_one {u : ℝ} (hu : 0 < u) : 1 < u / Real.tanh u := by
  have ht : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  exact (one_lt_div ht).mpr (tanh_lt_self hu)

private lemma cosh_sub_one_le_half_sq_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u - 1 ≤ (u ^ 2 / 2) * Real.cosh u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => (x ^ 2 / 2) * Real.cosh x - (Real.cosh x - 1))
        ((t * Real.cosh t - Real.sinh t) + (t ^ 2 / 2) * Real.sinh t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const 2
      exact hp.congr_deriv (by ring)
    have h2 := (h1.mul (Real.hasDerivAt_cosh t)).sub ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1))
    exact h2.congr_deriv (by ring)
  have hcont : ContinuousOn (fun x => (x ^ 2 / 2) * Real.cosh x - (Real.cosh x - 1)) (Set.Icc 0 u) :=
    ((((continuous_pow 2).div_const 2).mul Real.continuous_cosh).sub
      (Real.continuous_cosh.sub continuous_const)).continuousOn
  obtain ⟨c, ⟨hc0, _⟩, hmean⟩ := exists_hasDerivAt_eq_slope
    (fun x => (x ^ 2 / 2) * Real.cosh x - (Real.cosh x - 1))
    (fun t => (t * Real.cosh t - Real.sinh t) + (t ^ 2 / 2) * Real.sinh t)
    hpos hcont (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have ht1 : Real.sinh c < c * Real.cosh c := by
    have h := tanh_lt_self hc0
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos c)] at h
    exact h
  have ht2 : 0 < (c ^ 2 / 2) * Real.sinh c := mul_pos (by positivity) (Real.sinh_pos_iff.mpr hc0)
  have hslope_pos : 0 < ((u ^ 2 / 2) * Real.cosh u - (Real.cosh u - 1) -
      ((0 ^ 2 / 2) * Real.cosh 0 - (Real.cosh 0 - 1))) / (u - 0) := by
    rw [← hmean]; linarith
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, Real.cosh_zero, sub_self,
    sub_zero] at hslope_pos
  have hpos2 := (div_pos_iff_of_pos_right hpos).mp hslope_pos
  linarith

/-! ### Suite 2 Core: Clustered Column-Structured Charpoly Factorization (Lemmas 1-2) -/

/-- Exact characteristic polynomial factorization for any `(K + 1)`-cluster column-structured matrix
    `J = -I + K * Lambda + B` (strengthened Lemma 2, valid even for defective `Jtilde`!). -/
private lemma clusteredJac_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : ClusterPartition ι κ) (a b : κ → ℝ) :
    (clusteredJac P a b).charpoly =
      (reducedJac P a b).charpoly *
        ∏ k : κ, (X - C (-1 - a k + b k)) ^ (P.clusterSize k - 1) := by
  let τ := { i : ι // i ≠ P.rep (P.cls i) }
  -- Equivalence e : ι ≃ κ ⊕ τ sending rep k to inl k and non-reps to inr ⟨i, hi⟩
  have hrep_inj : Function.Injective P.rep := by
    intro k1 k2 h
    have h1 := P.cls_rep k1
    have h2 := P.cls_rep k2
    rw [h] at h1
    exact h1.symm.trans h2
  let e : ι ≃ κ ⊕ τ :=
    { toFun := fun i =>
        if h : i = P.rep (P.cls i) then Sum.inl (P.cls i) else Sum.inr ⟨i, h⟩
      invFun := fun s =>
        match s with
        | Sum.inl k => P.rep k
        | Sum.inr j => j.1
      left_inv := by
        intro i
        dsimp only
        by_cases h : i = P.rep (P.cls i)
        · rw [dif_pos h]; exact h.symm
        · rw [dif_neg h]
      right_inv := by
        rintro (k | ⟨i, hi⟩)
        · dsimp only
          have hk : P.rep k = P.rep (P.cls (P.rep k)) := by rw [P.cls_rep k]
          rw [dif_pos hk, P.cls_rep k]
        · dsimp only
          rw [dif_neg hi] }
  -- Reindexed matrix J' on κ ⊕ τ
  let J' : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ := Matrix.reindex e e (clusteredJac P a b)
  -- Cluster size positivity
  have hsz_pos : ∀ k : κ, (0 : ℝ) < (P.clusterSize k : ℝ) := by
    intro k
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨P.rep k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.cls_rep k⟩⟩
  have hsz_ne : ∀ k : κ, (P.clusterSize k : ℝ) ≠ 0 := fun k => ne_of_gt (hsz_pos k)
  -- Change of basis matrices Pmat and Qmat on κ ⊕ τ:
  -- Columns of Pmat:
  --   col (inl k) = indicator of cluster k (in reindexed coords: s ↦ 1 if cls (e.symm s) = k else 0)
  --   col (inr j) = e_{inr j} - e_{inl (cls j.1)}
  let Pmat : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ := Matrix.of fun row col =>
    match col with
    | Sum.inl k => if P.cls (e.symm row) = k then 1 else 0
    | Sum.inr j =>
        if row = Sum.inr j then 1
        else if row = Sum.inl (P.cls j.1) then -1
        else 0
  -- Rows of Qmat:
  --   row (inl k) = (1 / n_k) * indicator of cluster k
  --   row (inr j) = e_{inr j}^T - (1 / n_{cls j.1}) * indicator of cluster (cls j.1)
  let Qmat : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ := Matrix.of fun row col =>
    match row with
    | Sum.inl k => if P.cls (e.symm col) = k then (P.clusterSize k : ℝ)⁻¹ else 0
    | Sum.inr j =>
        (if col = Sum.inr j then 1 else 0) -
        (if P.cls (e.symm col) = P.cls j.1 then (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0)
  -- Helper: sum of indicator of cluster k over κ ⊕ τ equals clusterSize k
  have hsum_ind : ∀ k : κ,
      ∑ s : κ ⊕ τ, (if P.cls (e.symm s) = k then (1 : ℝ) else 0) = (P.clusterSize k : ℝ) := by
    intro k
    rw [Equiv.sum_comp e.symm (fun i => if P.cls i = k then (1 : ℝ) else 0)]
    simp [ClusterPartition.clusterSize, Finset.sum_boole]
  -- Step 1: Prove Qmat * Pmat = 1
  have hQP : Qmat * Pmat = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    cases r with
    | inl k =>
      cases c with
      | inl k' =>
        simp only [Qmat, Pmat, Matrix.of_apply, Matrix.one_apply]
        by_cases hkk : k = k'
        · subst hkk
          have h1 : ∀ s : κ ⊕ τ,
              (if P.cls (e.symm s) = k then (P.clusterSize k : ℝ)⁻¹ else 0) *
                (if P.cls (e.symm s) = k then (1 : ℝ) else 0) =
              (P.clusterSize k : ℝ)⁻¹ * (if P.cls (e.symm s) = k then (1 : ℝ) else 0) := by
            intro s; split_ifs <;> ring
          simp_rw [h1, ← Finset.mul_sum, hsum_ind k, inv_mul_cancel₀ (hsz_ne k)]
          simp
        · have h0 : ∀ s : κ ⊕ τ,
              (if P.cls (e.symm s) = k then (P.clusterSize k : ℝ)⁻¹ else 0) *
                (if P.cls (e.symm s) = k' then (1 : ℝ) else 0) = 0 := by
            intro s
            split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) hkk
            · simp
            · simp
            · simp
          simp [h0, hkk]
      | inr j =>
        simp only [Qmat, Pmat, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        have hterm : ∀ s : κ ⊕ τ,
            (if P.cls (e.symm s) = k then (P.clusterSize k : ℝ)⁻¹ else 0) *
              (if s = Sum.inr j then (1 : ℝ) else if s = Sum.inl (P.cls j.1) then -1 else 0) =
            (if s = Sum.inr j then
              (if P.cls j.1 = k then (P.clusterSize k : ℝ)⁻¹ else 0) else 0) +
            (if s = Sum.inl (P.cls j.1) then
              (if P.cls j.1 = k then -(P.clusterSize k : ℝ)⁻¹ else 0) else 0) := by
          intro s
          by_cases h1 : s = Sum.inr j
          · subst h1
            simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, reduceCtorEq, mul_one, add_zero]
          · by_cases h2 : s = Sum.inl (P.cls j.1)
            · subst h2
              simp only [e, Equiv.coe_fn_symm_mk, P.cls_rep, reduceCtorEq, ↓reduceIte, zero_add]
              split_ifs <;> ring
            · simp [h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        split_ifs <;> ring
    | inr j =>
      cases c with
      | inl k' =>
        simp only [Qmat, Pmat, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        have hsplit : ∀ s : κ ⊕ τ,
            ((if s = Sum.inr j then (1 : ℝ) else 0) -
              if P.cls (e.symm s) = P.cls j.1 then (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) *
              (if P.cls (e.symm s) = k' then (1 : ℝ) else 0) =
            (if s = Sum.inr j then (if P.cls j.1 = k' then (1 : ℝ) else 0) else 0) -
              (if P.cls (e.symm s) = P.cls j.1 ∧ P.cls (e.symm s) = k' then
                (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) := by
          intro s
          by_cases h1 : s = Sum.inr j
          · subst h1
            have hsym : e.symm (Sum.inr j) = j.1 := rfl
            rw [hsym]
            by_cases h3 : P.cls j.1 = k' <;> simp [h3]
          · by_cases h2 : P.cls (e.symm s) = P.cls j.1 <;>
              by_cases h3 : P.cls (e.symm s) = k' <;>
              simp [h1, h2, h3]
            · split_ifs <;> ring
            · split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hjk : P.cls j.1 = k'
        · subst hjk
          have h2 : ∀ s : κ ⊕ τ,
              (if P.cls (e.symm s) = P.cls j.1 ∧ P.cls (e.symm s) = P.cls j.1 then
                (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) =
              (P.clusterSize (P.cls j.1) : ℝ)⁻¹ *
                (if P.cls (e.symm s) = P.cls j.1 then (1 : ℝ) else 0) := by
            intro s; by_cases h : P.cls (e.symm s) = P.cls j.1 <;> simp [h]
          simp_rw [h2, ← Finset.mul_sum, hsum_ind (P.cls j.1), inv_mul_cancel₀ (hsz_ne _)]
          simp
        · have h2 : ∀ s : κ ⊕ τ,
              (if P.cls (e.symm s) = P.cls j.1 ∧ P.cls (e.symm s) = k' then
                (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) = 0 := by
            intro s
            split_ifs with h
            · exact absurd (h.1.symm.trans h.2) hjk
            · rfl
          simp [h2, hjk]
      | inr j' =>
        simp only [Qmat, Pmat, Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq]
        have hterm : ∀ s : κ ⊕ τ,
            ((if s = Sum.inr j then (1 : ℝ) else 0) -
              if P.cls (e.symm s) = P.cls j.1 then (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) *
              (if s = Sum.inr j' then (1 : ℝ) else if s = Sum.inl (P.cls j'.1) then -1 else 0) =
            (if s = Sum.inr j' then
              ((if j' = j then (1 : ℝ) else 0) -
                if P.cls j'.1 = P.cls j.1 then (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) else 0) +
            (if s = Sum.inl (P.cls j'.1) then
              (if P.cls j'.1 = P.cls j.1 then (P.clusterSize (P.cls j.1) : ℝ)⁻¹ else 0) else 0) := by
          intro s
          by_cases h1 : s = Sum.inr j'
          · subst h1
            simp only [e, Equiv.coe_fn_symm_mk, Sum.inr.injEq, ↓reduceIte, reduceCtorEq, mul_one,
              add_zero]
          · by_cases h2 : s = Sum.inl (P.cls j'.1)
            · subst h2
              simp only [e, Equiv.coe_fn_symm_mk, P.cls_rep, reduceCtorEq, ↓reduceIte, zero_sub,
                zero_add]
              split_ifs <;> ring
            · simp [h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hjj : j = j'
        · subst hjj; simp
        · have hjj' : j' ≠ j := Ne.symm hjj
          simp [hjj, hjj']
  -- Step 2: Prove J' * Pmat = Pmat * fromBlocks (reducedJac P a b) 0 0 (diagonal d)
  let d : τ → ℝ := fun j => -1 - a (P.cls j.1) + b (P.cls j.1)
  let Bmat : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ :=
    Matrix.fromBlocks (reducedJac P a b) 0 0 (Matrix.diagonal d)
  have hJP : J' * Pmat = Pmat * Bmat := by
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    cases c with
    | inl k =>
      -- LHS = sum_s J'_{r, s} * 1_{cls(e.symm s) = k}
      -- RHS = sum_{k'} Pmat_{r, inl k'} * reducedJac_{k', k} = reducedJac_{cls(e.symm r), k}
      have hrhs : ∑ s : κ ⊕ τ, Pmat r s * Bmat s (Sum.inl k) =
          reducedJac P a b (P.cls (e.symm r)) k := by
        rw [Fintype.sum_sum_type]
        have hright : ∑ j : τ, Pmat r (Sum.inr j) * Bmat (Sum.inr j) (Sum.inl k) = 0 := by
          simp [Bmat, Matrix.fromBlocks_apply₂₁]
        rw [hright, add_zero]
        have hleft : ∀ k' : κ,
            Pmat r (Sum.inl k') * Bmat (Sum.inl k') (Sum.inl k) =
              if k' = P.cls (e.symm r) then reducedJac P a b (P.cls (e.symm r)) k else 0 := by
          intro k'
          simp only [Pmat, Bmat, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          by_cases h : k' = P.cls (e.symm r)
          · subst h; simp
          · have h' : P.cls (e.symm r) ≠ k' := Ne.symm h
            simp [h, h']
        simp_rw [hleft, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hrhs]
      -- Compute LHS via e.symm equivalence
      have hlhs : ∑ s : κ ⊕ τ, J' r s * Pmat s (Sum.inl k) =
          ∑ j : ι, clusteredJac P a b (e.symm r) j * (if P.cls j = k then (1 : ℝ) else 0) := by
        rw [← Equiv.sum_comp e.symm (fun j =>
          clusteredJac P a b (e.symm r) j * (if P.cls j = k then (1 : ℝ) else 0))]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [J', Pmat, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hlhs]
      set i0 := e.symm r
      by_cases hk : P.cls i0 = k
      · subst hk
        simp only [reducedJac, Matrix.of_apply, ↓reduceIte]
        have hsplit : ∀ j : ι,
            clusteredJac P a b i0 j * (if P.cls j = P.cls i0 then (1 : ℝ) else 0) =
              (if j = i0 then -1 + b (P.cls i0) - a (P.cls i0) else 0) +
              (if P.cls j = P.cls i0 then a (P.cls i0) else 0) := by
          intro j
          simp only [clusteredJac, Matrix.of_apply]
          by_cases hji : j = i0
          · subst hji; simp
          · have hij : i0 ≠ j := Ne.symm hji
            by_cases hcl : P.cls j = P.cls i0 <;> simp [hji, hij, hcl]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcard : ∑ j : ι, (if P.cls j = P.cls i0 then a (P.cls i0) else 0) =
            (P.clusterSize (P.cls i0) : ℝ) * a (P.cls i0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rfl
        rw [hcard]
        ring
      · simp only [reducedJac, Matrix.of_apply, hk, ↓reduceIte]
        have hterm : ∀ j : ι,
            clusteredJac P a b i0 j * (if P.cls j = k then (1 : ℝ) else 0) =
              if P.cls j = k then a k else 0 := by
          intro j
          simp only [clusteredJac, Matrix.of_apply]
          by_cases hcl : P.cls j = k
          · have hij : i0 ≠ j := by intro h; exact hk (by rw [h, hcl])
            simp [hij, hcl]
          · simp [hcl]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
    | inr j =>
      -- RHS = Pmat r (inr j) * d j
      have hrhs : ∑ s : κ ⊕ τ, Pmat r s * Bmat s (Sum.inr j) = Pmat r (Sum.inr j) * d j := by
        rw [Fintype.sum_sum_type]
        have hleft : ∑ k' : κ, Pmat r (Sum.inl k') * Bmat (Sum.inl k') (Sum.inr j) = 0 := by
          simp [Bmat, Matrix.fromBlocks_apply₁₂]
        rw [hleft, zero_add]
        have hright : ∀ j' : τ,
            Pmat r (Sum.inr j') * Bmat (Sum.inr j') (Sum.inr j) =
              if j' = j then Pmat r (Sum.inr j) * d j else 0 := by
          intro j'
          simp only [Bmat, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
          by_cases h : j' = j
          · subst h; simp
          · simp [h]
        simp_rw [hright, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hrhs]
      -- LHS = J' r (inr j) - J' r (inl (cls j.1))
      have hlhs : ∑ s : κ ⊕ τ, J' r s * Pmat s (Sum.inr j) =
          J' r (Sum.inr j) - J' r (Sum.inl (P.cls j.1)) := by
        have hterm : ∀ s : κ ⊕ τ,
            J' r s * Pmat s (Sum.inr j) =
              (if s = Sum.inr j then J' r (Sum.inr j) else 0) +
              (if s = Sum.inl (P.cls j.1) then -J' r (Sum.inl (P.cls j.1)) else 0) := by
          intro s
          simp only [Pmat, Matrix.of_apply]
          by_cases h1 : s = Sum.inr j
          · subst h1; simp
          · by_cases h2 : s = Sum.inl (P.cls j.1)
            · subst h2; simp
            · simp [h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [hlhs]
      simp only [J', Pmat, d, Matrix.reindex_apply, Matrix.submatrix_apply, clusteredJac,
        Matrix.of_apply]
      have hsym_inr : e.symm (Sum.inr j) = j.1 := rfl
      have hsym_inl : e.symm (Sum.inl (P.cls j.1)) = P.rep (P.cls j.1) := rfl
      rw [hsym_inr, hsym_inl, P.cls_rep]
      by_cases h1 : r = Sum.inr j
      · subst h1
        have hne : j.1 ≠ P.rep (P.cls j.1) := j.2
        simp [hsym_inr, hne]
        ring
      · by_cases h2 : r = Sum.inl (P.cls j.1)
        · subst h2
          have hne : P.rep (P.cls j.1) ≠ j.1 := Ne.symm j.2
          simp [hsym_inl, P.cls_rep, hne]
          ring
        · have hne1 : e.symm r ≠ j.1 := by
            intro h
            apply h1
            have h' := congrArg e h
            rw [e.apply_symm_apply] at h'
            exact h'.trans (by dsimp [e]; rw [dif_neg j.2])
          have hne2 : e.symm r ≠ P.rep (P.cls j.1) := by
            intro h
            apply h2
            have h' := congrArg e h
            rw [e.apply_symm_apply] at h'
            have hk : P.rep (P.cls j.1) = P.rep (P.cls (P.rep (P.cls j.1))) := by rw [P.cls_rep]
            exact h'.trans (by dsimp [e]; rw [dif_pos hk, P.cls_rep])
          simp [h1, h2, hne1, hne2]
  -- Step 3: Conclude similarity Qmat * J' * Pmat = Bmat and take charpoly
  have hQJP : Qmat * J' * Pmat = Bmat := by
    rw [Matrix.mul_assoc, hJP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hPQ : Pmat * Qmat = 1 := mul_eq_one_comm.mp hQP
  have hchar_eq : (clusteredJac P a b).charpoly = Bmat.charpoly := by
    calc
      (clusteredJac P a b).charpoly = J'.charpoly := (Matrix.charpoly_reindex e (clusteredJac P a b)).symm
      _ = (J' * (Pmat * Qmat)).charpoly := by rw [hPQ, Matrix.mul_one]
      _ = ((J' * Pmat) * Qmat).charpoly := by rw [Matrix.mul_assoc]
      _ = (Qmat * (J' * Pmat)).charpoly := Matrix.charpoly_mul_comm (J' * Pmat) Qmat
      _ = (Qmat * J' * Pmat).charpoly := by rw [Matrix.mul_assoc]
      _ = Bmat.charpoly := by rw [hQJP]
  rw [hchar_eq]
  -- Step 4: Expand Bmat.charpoly via fromBlocks and diagonal
  have hBchar : Bmat.charpoly = (reducedJac P a b).charpoly * (Matrix.diagonal d).charpoly :=
    Matrix.charpoly_fromBlocks_zero₂₁ (reducedJac P a b) 0 (Matrix.diagonal d)
  rw [hBchar, Matrix.charpoly_diagonal]
  congr 1
  -- Group product over τ by cluster k : κ
  have hfiber :
      ∏ j : τ, (X - C (d j)) =
        ∏ k : κ, ∏ j ∈ Finset.univ.filter (fun j : τ => P.cls j.1 = k), (X - C (d j)) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun j : τ => P.cls j.1)
      (fun _ _ => Finset.mem_univ _)]
  rw [hfiber]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hconst :
      ∏ j ∈ Finset.univ.filter (fun j : τ => P.cls j.1 = k), (X - C (d j)) =
        ∏ _j ∈ Finset.univ.filter (fun j : τ => P.cls j.1 = k), (X - C (-1 - a k + b k)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : P.cls j.1 = k := (Finset.mem_filter.mp hj).2
    simp [d, hjk]
  rw [hconst, Finset.prod_const]
  congr 1
  -- Show card { j : τ | cls j.1 = k } = clusterSize k - 1
  have hcard_eq :
      (Finset.univ.filter (fun j : τ => P.cls j.1 = k)).card + 1 = P.clusterSize k := by
    unfold ClusterPartition.clusterSize
    have hmem : P.rep k ∈ Finset.univ.filter (fun i : ι => P.cls i = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.cls_rep k⟩
    have herase :
        (Finset.univ.filter (fun i : ι => P.cls i = k)).card =
          ((Finset.univ.filter (fun i : ι => P.cls i = k)).erase (P.rep k)).card + 1 :=
      (Finset.card_erase_add_one hmem).symm
    rw [herase]
    congr 1
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      have hjk : P.cls j.1 = k := (Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩
      simpa [hjk] using j.2
    · intro j1 _ j2 _ h
      exact Subtype.ext h
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hfilt⟩
      have hik : P.cls i = k := (Finset.mem_filter.mp hfilt).2
      refine ⟨⟨i, by simpa [hik] using hne⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
  omega

/-- Exact determinant factorization for `clusteredJac P a b` as a direct corollary of
    `clusteredJac_charpoly`. -/
private lemma clusteredJac_det {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : ClusterPartition ι κ) (a b : κ → ℝ) :
    (clusteredJac P a b).det =
      (reducedJac P a b).det * ∏ k : κ, (-1 - a k + b k) ^ (P.clusterSize k - 1) := by
  have hchar := clusteredJac_charpoly P a b
  have heval := congrArg (Polynomial.eval 0) hchar
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub] at heval
  have hdet1 : Polynomial.eval 0 (clusteredJac P a b).charpoly =
      (-1 : ℝ) ^ Fintype.card ι * (clusteredJac P a b).det := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc,
      ← mul_pow]
    norm_num
  have hdet2 : Polynomial.eval 0 (reducedJac P a b).charpoly =
      (-1 : ℝ) ^ Fintype.card κ * (reducedJac P a b).det := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc,
      ← mul_pow]
    norm_num
  rw [hdet1, hdet2] at heval
  -- Count sum of (clusterSize k - 1) + card κ = card ι
  have hsum_sz : ∑ k : κ, P.clusterSize k = Fintype.card ι := by
    unfold ClusterPartition.clusterSize
    rw [← Finset.card_eq_sum_card_fiberwise (f := P.cls) (fun _ _ => Finset.mem_univ _)]
    exact Finset.card_univ
  have hsz_ge1 : ∀ k : κ, 1 ≤ P.clusterSize k := fun k =>
    Finset.card_pos.mpr ⟨P.rep k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.cls_rep k⟩⟩
  have hcard_sum : Fintype.card κ + ∑ k : κ, (P.clusterSize k - 1) = Fintype.card ι := by
    have h1 : ∑ k : κ, (1 + (P.clusterSize k - 1)) = ∑ k : κ, P.clusterSize k :=
      Finset.sum_congr rfl fun k _ => by have := hsz_ge1 k; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    omega
  have hprod_sign :
      ∏ k : κ, (-(-1 - a k + b k)) ^ (P.clusterSize k - 1) =
        (-1 : ℝ) ^ (∑ k : κ, (P.clusterSize k - 1)) *
          ∏ k : κ, (-1 - a k + b k) ^ (P.clusterSize k - 1) := by
    have hterm : ∀ k : κ,
        (-(-1 - a k + b k)) ^ (P.clusterSize k - 1) =
          (-1 : ℝ) ^ (P.clusterSize k - 1) * (-1 - a k + b k) ^ (P.clusterSize k - 1) := by
      intro k
      rw [neg_eq_neg_one_mul, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_sign] at heval
  have hpow : (-1 : ℝ) ^ Fintype.card ι =
      (-1 : ℝ) ^ Fintype.card κ * (-1 : ℝ) ^ (∑ k : κ, (P.clusterSize k - 1)) := by
    rw [← pow_add, hcard_sum]
  rw [hpow] at heval
  have hne : (-1 : ℝ) ^ Fintype.card κ * (-1 : ℝ) ^ (∑ k : κ, (P.clusterSize k - 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have heval' :
      ((-1 : ℝ) ^ Fintype.card κ * (-1 : ℝ) ^ (∑ k : κ, (P.clusterSize k - 1))) *
          (clusteredJac P a b).det =
      ((-1 : ℝ) ^ Fintype.card κ * (-1 : ℝ) ^ (∑ k : κ, (P.clusterSize k - 1))) *
          ((reducedJac P a b).det * ∏ k : κ, (-1 - a k + b k) ^ (P.clusterSize k - 1)) := by
    linarith
  exact mul_left_cancel₀ hne heval'

/-- Cluster sizes of `eiPartition p` are `nE` and `nI`. -/
private lemma eiPartition_sizes (p : EINetworkParams) :
    (eiPartition p).clusterSize 0 = p.nE ∧ (eiPartition p).clusterSize 1 = p.nI := by
  constructor
  · unfold ClusterPartition.clusterSize eiPartition
    simpa using card_filter_isExc p
  · unfold ClusterPartition.clusterSize eiPartition
    have h : (Finset.univ.filter (fun i : Fin p.N => (if p.isExc i then (0 : Fin 2) else 1) = 1)) =
        Finset.univ.filter (fun i : Fin p.N => ¬ p.isExc i) := by
      ext i; simp
    rw [h]
    exact card_filter_not_isExc p

/-- `HMat p` is an instance of `clusteredJac (eiPartition p)` with `b_k` shifted by `+1`. -/
private lemma HMat_eq_clusteredJac (p : EINetworkParams) :
    HMat p = clusteredJac (eiPartition p)
      (fun k => if k = 0 then p.μE else p.μI)
      (fun k => if k = 0 then 1 + p.bE * p.μE else 1 + p.bI * p.μI) := by
  ext i j
  simp only [HMat, clusteredJac, eiPartition, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    by_cases he : p.isExc i <;> simp [he]
  · by_cases he : p.isExc j <;> simp [hij, he]

/-- Exact closed-form determinant of the mean connectivity matrix `H` (Eq. 3). -/
private lemma HMat_det_exact (p : EINetworkParams) :
    (HMat p).det =
      (-(1 - p.bE) * p.μE) ^ (p.nE - 1) * ((1 - p.bI) * p.α * p.μE) ^ (p.nI - 1) *
        (p.α * p.μE ^ 2 * ((p.nE : ℝ) * (1 - p.bI) + (p.nI : ℝ) * (1 - p.bE) -
          (1 - p.bE) * (1 - p.bI))) := by
  rw [HMat_eq_clusteredJac p, clusteredJac_det]
  have ⟨hsz0, hsz1⟩ := eiPartition_sizes p
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.prod_univ_two, hsz0, hsz1, Matrix.det_fin_two]
  simp only [reducedJac, Matrix.of_apply, hsz0, hsz1, ↓reduceIte, h01, h10, EINetworkParams.μI]
  ring

/-! ### Theorem Suite 1: Balanced E-I Network Equivariance, Example 1.2 & Rank Classification -/

/-- **Theorem Suite 1 (Eqs. 1-4, 11-12, Example 1.2, Discussion Sec. 5.1 & Errata 1 & 5c)**:
    For the deterministic N-neuron Dale's-Law E-I neural network:
    1. **Dale's Law**: every column of `H` is single-signed (`>= 0` on E columns, `<= 0` on I
       columns, strictly off-diagonal).
    2. **E-I balance & row sums**: for balanced `alpha = nE / nI`, row `i` of `H` sums to
       `-(1 - bE) * muE` (if `i` is E) or `+(1 - bI) * alpha * muE` (if `i` is I); at full
       self-coupling `bE = bI = 1`, every row sum is exactly `0`.
    3. **Exact `(S_{nE} x S_{nI}) x Z_2` equivariance**: `F(gamma . x, g) = gamma . F(x, g)` for
       every E/I permutation `gamma = prodPerm σE σI`, AND odd symmetry `F(-x, g) = -F(x, g)`,
       with the origin `0` an equilibrium for all `g` and `Fix(S_{nE} x S_{nI})` invariant.
    4. **Example 1.2 & Verbatim Erratum 1 (XML L1319-1329)**: at `bE = bI = 1` (balanced):
       - True rank-one factorization is `H = 1 u^T` (constant columns), with `H^2 = 0` (nilpotent),
         so `H.charpoly = X^N` (every eigenvalue of `H` is `0`, refuting XML L1319's claim that
         every eigenvalue of `H` is `-1`), while the Jacobian `J = -I + (g / sqrt N) H` satisfies
         `(J + I)^2 = 0` and `J.charpoly = (X + 1)^N` (all eigenvalues `-1`, defective whenever
         `g != 0`).
       - Eq. (12)'s printed `H_err = u 1^T = H^T` fails to equal `H`, violates Dale's Law (every
         column has both `+muE > 0` and `muI < 0`), and violates E-I balance (row sums are
         `N * muE > 0` and `N * muI < 0` instead of `0`).
    5. **Exact `det(H)` & Rank Classification (Verbatim Erratum 5c, XML L4637)**:
       `det(H) != 0` (full rank) if `bE < 1` and `bI < 1`, whereas one-sided self-coupling
       reduction (`bE = 1, bI < 1` with `nE >= 2`, or `bE < 1, bI = 1` with `nI >= 2`) leaves
       `det(H) = 0` (singular, NOT full rank). -/
theorem solution_balanced_network_equivariance_and_rank_audit (p : EINetworkParams) :
    -- (1) Dale's Law: single-signed columns of H
    (∀ i j : Fin p.N,
      (p.isExc j → 0 ≤ HMat p i j ∧ (i ≠ j → 0 < HMat p i j)) ∧
      (¬ p.isExc j → HMat p i j ≤ 0 ∧ (i ≠ j → HMat p i j < 0))) ∧
    -- (2) Balanced row sums
    (p.IsBalanced → ∀ i : Fin p.N,
      ∑ j : Fin p.N, HMat p i j =
        if p.isExc i then -(1 - p.bE) * p.μE else (1 - p.bI) * p.α * p.μE) ∧
    -- (3) Exact (S_{nE} x S_{nI}) x Z_2 equivariance, origin fixed point & Fix invariance
    (∀ g : ℝ, ∀ x : Fin p.N → ℝ,
      (∀ σE : Equiv.Perm (Fin p.nE), ∀ σI : Equiv.Perm (Fin p.nI),
        networkRHS p g (permAct (prodPerm p.nE p.nI σE σI) x) =
          permAct (prodPerm p.nE p.nI σE σI) (networkRHS p g x)) ∧
      networkRHS p g (-x) = -networkRHS p g x ∧
      networkRHS p g 0 = 0) ∧
    (∀ g xE xI : ℝ, ∃ yE yI : ℝ,
      networkRHS p g (syncEILift p xE xI) = syncEILift p yE yI) ∧
    -- (4) Example 1.2 & Verbatim Erratum 1 (H = 1 u^T vs Eq. 12's u 1^T, charpoly H = X^N vs J)
    (p.bE = 1 → p.bI = 1 → p.IsBalanced →
      HMat p = HMatRankOneTrue p ∧
      HMat p * HMat p = 0 ∧
      (HMat p).charpoly = X ^ p.N ∧
      (∀ g : ℝ,
        (networkJacobian p g 0 + 1) * (networkJacobian p g 0 + 1) = 0 ∧
        (networkJacobian p g 0).charpoly = (X + 1) ^ p.N ∧
        (g ≠ 0 → networkJacobian p g 0 + 1 ≠ 0)) ∧
      HMatRankOnePrintedErr p = (HMat p)ᵀ ∧
      HMatRankOnePrintedErr p ≠ HMat p ∧
      (∀ j : Fin p.N, ∃ i1 i2 : Fin p.N,
        0 < HMatRankOnePrintedErr p i1 j ∧ HMatRankOnePrintedErr p i2 j < 0) ∧
      (∀ i : Fin p.N,
        ∑ j : Fin p.N, HMatRankOnePrintedErr p i j =
          if p.isExc i then (p.N : ℝ) * p.μE else (p.N : ℝ) * p.μI)) ∧
    -- (5) Exact determinant & full-rank classification (Verbatim Erratum 5c)
    ((HMat p).det =
      (-(1 - p.bE) * p.μE) ^ (p.nE - 1) * ((1 - p.bI) * p.α * p.μE) ^ (p.nI - 1) *
        (p.α * p.μE ^ 2 * ((p.nE : ℝ) * (1 - p.bI) + (p.nI : ℝ) * (1 - p.bE) -
          (1 - p.bE) * (1 - p.bI))) ∧
     (p.bE < 1 → p.bI < 1 → (HMat p).det ≠ 0) ∧
     (2 ≤ p.nE → p.bE = 1 → (HMat p).det = 0) ∧
     (2 ≤ p.nI → p.bI = 1 → (HMat p).det = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Dale's Law
    intro i j
    constructor
    · intro hj
      simp only [HMat, Matrix.of_apply, hj, ↓reduceIte]
      constructor
      · split_ifs
        · exact mul_nonneg p.bE_nonneg (le_of_lt p.μE_pos)
        · exact le_of_lt p.μE_pos
      · intro hne; simp [hne, p.μE_pos]
    · intro hj
      simp only [HMat, Matrix.of_apply, hj, ↓reduceIte]
      have hmuI := network_muI_neg p
      constructor
      · split_ifs
        · exact mul_nonpos_of_nonneg_of_nonpos p.bI_nonneg (le_of_lt hmuI)
        · exact le_of_lt hmuI
      · intro hne; simp [hne, hmuI]
  · -- (2) Balanced row sums
    intro hbal i
    have hsplit : ∀ j : Fin p.N,
        HMat p i j =
          (if p.isExc j then p.μE else p.μI) +
          (if j = i then (if p.isExc i then (p.bE - 1) * p.μE else (p.bI - 1) * p.μI) else 0) := by
      intro j
      simp only [HMat, Matrix.of_apply]
      by_cases hji : j = i
      · subst hji; by_cases he : p.isExc j <;> simp [he] <;> ring
      · have hij : i ≠ j := Ne.symm hji
        by_cases he : p.isExc j <;> simp [hij, hji, he]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hbase : ∑ j : Fin p.N, (if p.isExc j then p.μE else p.μI) = 0 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_isExc p,
        card_filter_not_isExc p, nsmul_eq_mul, nsmul_eq_mul]
      unfold EINetworkParams.μI
      unfold EINetworkParams.IsBalanced at hbal
      rw [← hbal]; ring
    rw [hbase, zero_add]
    unfold EINetworkParams.μI
    split_ifs <;> ring
  · -- (3) Equivariance, odd symmetry, origin equilibrium
    intro g x
    refine ⟨?_, ?_, ?_⟩
    · intro σE σI
      let γ : Equiv.Perm (Fin p.N) := prodPerm p.nE p.nI σE σI
      -- Show γ preserves isExc
      have hγ_exc : ∀ i : Fin p.N, p.isExc (γ i) ↔ p.isExc i := by
        have hgen : ∀ (i : Fin (p.nE + p.nI)),
            (prodPerm p.nE p.nI σE σI i).val < p.nE ↔ i.val < p.nE := by
          intro i
          unfold prodPerm
          simp only [Equiv.trans_apply]
          cases h : finSumFinEquiv.symm i with
          | inl a =>
            have hi : i = finSumFinEquiv (Sum.inl a) := by
              have := congrArg finSumFinEquiv h; simpa using this
            rw [hi]
            simp [finSumFinEquiv_apply_left]
          | inr b =>
            have hi : i = finSumFinEquiv (Sum.inr b) := by
              have := congrArg finSumFinEquiv h; simpa using this
            rw [hi]
            simp [finSumFinEquiv_apply_right]
        exact hgen
      have hγsym_exc : ∀ i : Fin p.N, p.isExc (γ.symm i) ↔ p.isExc i := by
        intro i
        have h := (hγ_exc (γ.symm i)).symm
        rwa [γ.apply_symm_apply] at h
      funext i
      simp only [networkRHS, permAct]
      congr 2
      change ∑ j : Fin p.N, HMat p i j * Real.tanh (g * x (γ.symm j)) =
          ∑ j : Fin p.N, HMat p (γ.symm i) j * Real.tanh (g * x j)
      rw [← Equiv.sum_comp γ.symm (fun j => HMat p (γ.symm i) j * Real.tanh (g * x j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [HMat, Matrix.of_apply, hγsym_exc j, EmbeddingLike.apply_eq_iff_eq]
    · funext i
      simp only [networkRHS, Pi.neg_apply, mul_neg, tanh_neg_eq, mul_neg, Finset.sum_neg_distrib]
      ring
    · funext i
      simp [networkRHS]
  · -- Fix(S_nE x S_nI) invariance
    intro g xE xI
    refine ⟨-xE + (1 / Real.sqrt (p.N : ℝ)) *
              (((p.nE : ℝ) - 1 + p.bE) * p.μE * Real.tanh (g * xE) +
                (p.nI : ℝ) * p.μI * Real.tanh (g * xI)),
            -xI + (1 / Real.sqrt (p.N : ℝ)) *
              ((p.nE : ℝ) * p.μE * Real.tanh (g * xE) +
                ((p.nI : ℝ) - 1 + p.bI) * p.μI * Real.tanh (g * xI)), ?_⟩
    funext i
    simp only [networkRHS, syncEILift]
    have hsum : ∀ i0 : Fin p.N,
        ∑ j : Fin p.N, HMat p i0 j * Real.tanh (g * (if p.isExc j then xE else xI)) =
          if p.isExc i0 then
            ((p.nE : ℝ) - 1 + p.bE) * p.μE * Real.tanh (g * xE) +
              (p.nI : ℝ) * p.μI * Real.tanh (g * xI)
          else
            (p.nE : ℝ) * p.μE * Real.tanh (g * xE) +
              ((p.nI : ℝ) - 1 + p.bI) * p.μI * Real.tanh (g * xI) := by
      intro i0
      have hsplit : ∀ j : Fin p.N,
          HMat p i0 j * Real.tanh (g * (if p.isExc j then xE else xI)) =
            (if p.isExc j then p.μE * Real.tanh (g * xE) else p.μI * Real.tanh (g * xI)) +
            (if j = i0 then
              (if p.isExc i0 then (p.bE - 1) * p.μE * Real.tanh (g * xE)
               else (p.bI - 1) * p.μI * Real.tanh (g * xI))
             else 0) := by
        intro j
        simp only [HMat, Matrix.of_apply]
        by_cases hji : j = i0
        · subst hji; by_cases he : p.isExc j <;> simp [he] <;> ring
        · have hij : i0 ≠ j := Ne.symm hji
          by_cases he : p.isExc j <;> simp [hij, hji, he]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_isExc p,
        card_filter_not_isExc p, nsmul_eq_mul, nsmul_eq_mul]
      split_ifs <;> ring
    rw [hsum i]
    split_ifs <;> rfl
  · -- (4) Example 1.2 & Verbatim Erratum 1
    intro hbE hbI hbal
    have hHtrue : HMat p = HMatRankOneTrue p := by
      ext i j
      simp only [HMat, HMatRankOneTrue, Matrix.vecMulVec_apply, onesVec, uVec, Matrix.of_apply,
        hbE, hbI, one_mul]
      by_cases he : p.isExc j <;> simp [he]
    have hu_sum : ∑ k : Fin p.N, uVec p k = 0 := by
      unfold uVec
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_isExc p,
        card_filter_not_isExc p, nsmul_eq_mul, nsmul_eq_mul]
      unfold EINetworkParams.μI
      unfold EINetworkParams.IsBalanced at hbal
      rw [← hbal]; ring
    have hH2 : HMat p * HMat p = 0 := by
      rw [hHtrue]
      ext i j
      simp only [Matrix.mul_apply, HMatRankOneTrue, Matrix.vecMulVec_apply, onesVec, one_mul,
        Matrix.zero_apply]
      rw [← Finset.sum_mul, hu_sum, zero_mul]
    have hHchar : (HMat p).charpoly = X ^ p.N := by
      rw [HMat_eq_clusteredJac p, clusteredJac_charpoly]
      have ⟨hsz0, hsz1⟩ := eiPartition_sizes p
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.prod_univ_two, hsz0, hsz1]
      simp only [hbE, hbI, ↓reduceIte, h10, one_mul]
      have hred_char : (reducedJac (eiPartition p)
          (fun k => if k = 0 then p.μE else p.μI)
          (fun k => if k = 0 then 1 + p.μE else 1 + p.μI)).charpoly = X ^ 2 := by
        have hM : reducedJac (eiPartition p)
            (fun k => if k = 0 then p.μE else p.μI)
            (fun k => if k = 0 then 1 + p.μE else 1 + p.μI) =
            !![(p.nE : ℝ) * p.μE, -(p.nE : ℝ) * p.μE;
               (p.nE : ℝ) * p.μE, -(p.nE : ℝ) * p.μE] := by
          ext r c
          fin_cases r <;> fin_cases c <;>
            simp [reducedJac, hsz0, hsz1, EINetworkParams.μI] <;>
            unfold EINetworkParams.IsBalanced at hbal <;>
            rw [← hbal] <;> ring
        rw [hM, Matrix.charpoly_fin_two]
        simp [Matrix.trace_fin_two, Matrix.det_fin_two]
      rw [hred_char]
      have hzero1 : -1 - p.μE + (1 + p.μE) = 0 := by ring
      have hzero2 : -1 - p.μI + (1 + p.μI) = 0 := by ring
      rw [hzero1, hzero2, map_zero, sub_zero, ← pow_add, ← pow_add]
      congr 1
      have := p.nE_pos; have := p.nI_pos; unfold EINetworkParams.N; omega
    have hJac : ∀ g : ℝ,
        (networkJacobian p g 0 + 1) * (networkJacobian p g 0 + 1) = 0 ∧
        (networkJacobian p g 0).charpoly = (X + 1) ^ p.N ∧
        (g ≠ 0 → networkJacobian p g 0 + 1 ≠ 0) := by
      intro g
      have hJp1 : networkJacobian p g 0 + 1 = (g / Real.sqrt (p.N : ℝ)) • HMat p := by
        ext i j
        simp [networkJacobian, Real.cosh_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hJp1, Matrix.smul_mul, Matrix.mul_smul, hH2, smul_zero, smul_zero]
      · have hJ_clust : networkJacobian p g 0 = clusteredJac (eiPartition p)
            (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ))
            (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ)) := by
          ext i j
          simp only [networkJacobian, clusteredJac, eiPartition, HMat, Matrix.of_apply,
            Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Pi.zero_apply, mul_zero,
            Real.cosh_zero, one_pow, div_one, mul_one, hbE, hbI, one_mul]
          by_cases hij : i = j
          · subst hij; by_cases he : p.isExc i <;> simp [he] <;> ring
          · by_cases he : p.isExc j <;> simp [hij, he] <;> ring
        rw [hJ_clust, clusteredJac_charpoly]
        have ⟨hsz0, hsz1⟩ := eiPartition_sizes p
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [Fin.prod_univ_two, hsz0, hsz1]
        simp only [↓reduceIte, h10]
        have hred : (reducedJac (eiPartition p)
            (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ))
            (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ))).charpoly =
            (X + 1) ^ 2 := by
          let c := g * p.μE / Real.sqrt (p.N : ℝ)
          have hM : reducedJac (eiPartition p)
              (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ))
              (fun k => if k = 0 then g * p.μE / Real.sqrt (p.N : ℝ) else g * p.μI / Real.sqrt (p.N : ℝ)) =
              !![-1 + (p.nE : ℝ) * c, -(p.nE : ℝ) * c;
                 (p.nE : ℝ) * c, -1 - (p.nE : ℝ) * c] := by
            ext r c'
            fin_cases r <;> fin_cases c' <;>
              simp [reducedJac, c, EINetworkParams.μI, hsz0, hsz1] <;>
              unfold EINetworkParams.IsBalanced at hbal <;>
              rw [← hbal] <;> ring
          rw [hM, Matrix.charpoly_fin_two]
          simp [Matrix.trace_fin_two, Matrix.det_fin_two]
          ring
        rw [hred]
        have hs1 : -1 - g * p.μE / Real.sqrt (p.N : ℝ) + g * p.μE / Real.sqrt (p.N : ℝ) = -1 := by ring
        have hs2 : -1 - g * p.μI / Real.sqrt (p.N : ℝ) + g * p.μI / Real.sqrt (p.N : ℝ) = -1 := by ring
        rw [hs1, hs2, map_neg, map_one, sub_neg_eq_add, ← pow_add, ← pow_add]
        congr 1
        have := p.nE_pos; have := p.nI_pos; unfold EINetworkParams.N; omega
      · intro hg hzero
        rw [hJp1] at hzero
        let i0 : Fin p.N := ⟨0, lt_of_lt_of_le p.nE_pos (Nat.le_add_right _ _)⟩
        have hent := congrFun (congrFun hzero i0) i0
        simp only [Matrix.smul_apply, smul_eq_mul, HMat, Matrix.of_apply, EINetworkParams.isExc,
          i0, p.nE_pos, ↓reduceIte, hbE, one_mul, Matrix.zero_apply] at hent
        have hc_ne : g / Real.sqrt (p.N : ℝ) ≠ 0 :=
          div_ne_zero hg (ne_of_gt (network_sqrtN_pos p))
        exact mul_ne_zero hc_ne (ne_of_gt p.μE_pos) hent
    have hErrT : HMatRankOnePrintedErr p = (HMat p)ᵀ := by
      rw [hHtrue]
      ext i j
      simp [HMatRankOnePrintedErr, HMatRankOneTrue, Matrix.vecMulVec_apply, mul_comm]
    have hErrNe : HMatRankOnePrintedErr p ≠ HMat p := by
      intro heq
      let iE : Fin p.N := ⟨0, lt_of_lt_of_le p.nE_pos (Nat.le_add_right _ _)⟩
      let iI : Fin p.N := ⟨p.nE, Nat.lt_add_of_pos_right p.nI_pos⟩
      have hent := congrFun (congrFun heq iE) iI
      rw [hHtrue] at hent
      simp only [HMatRankOnePrintedErr, HMatRankOneTrue, Matrix.vecMulVec_apply, onesVec, uVec,
        EINetworkParams.isExc, iE, iI, p.nE_pos, lt_irrefl, ↓reduceIte, mul_one, one_mul] at hent
      linarith [p.μE_pos, network_muI_neg p]
    have hErrDale : ∀ j : Fin p.N, ∃ i1 i2 : Fin p.N,
        0 < HMatRankOnePrintedErr p i1 j ∧ HMatRankOnePrintedErr p i2 j < 0 := by
      intro j
      refine ⟨⟨0, lt_of_lt_of_le p.nE_pos (Nat.le_add_right _ _)⟩,
        ⟨p.nE, Nat.lt_add_of_pos_right p.nI_pos⟩, ?_, ?_⟩
      · simp [HMatRankOnePrintedErr, Matrix.vecMulVec_apply, onesVec, uVec,
          EINetworkParams.isExc, p.nE_pos, p.μE_pos]
      · simp [HMatRankOnePrintedErr, Matrix.vecMulVec_apply, onesVec, uVec,
          EINetworkParams.isExc, network_muI_neg p]
    have hErrRow : ∀ i : Fin p.N,
        ∑ j : Fin p.N, HMatRankOnePrintedErr p i j =
          if p.isExc i then (p.N : ℝ) * p.μE else (p.N : ℝ) * p.μI := by
      intro i
      simp only [HMatRankOnePrintedErr, Matrix.vecMulVec_apply, onesVec, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, uVec]
      split_ifs <;> rfl
    exact ⟨hHtrue, hH2, hHchar, hJac, hErrT, hErrNe, hErrDale, hErrRow⟩
  · -- (5) Exact determinant & full-rank classification
    refine ⟨HMat_det_exact p, ?_, ?_, ?_⟩
    · intro hbE hbI
      rw [HMat_det_exact p]
      have h1 : -(1 - p.bE) * p.μE ≠ 0 := by nlinarith [p.μE_pos]
      have h2 : (1 - p.bI) * p.α * p.μE ≠ 0 :=
        ne_of_gt (mul_pos (mul_pos (by linarith) p.α_pos) p.μE_pos)
      have hnE1 : (1 : ℝ) ≤ (p.nE : ℝ) := by exact_mod_cast p.nE_pos
      have hnI1 : (1 : ℝ) ≤ (p.nI : ℝ) := by exact_mod_cast p.nI_pos
      have h3 : 0 < (p.nE : ℝ) * (1 - p.bI) + (p.nI : ℝ) * (1 - p.bE) - (1 - p.bE) * (1 - p.bI) := by
        nlinarith [p.bE_nonneg, p.bI_nonneg]
      have h4 : p.α * p.μE ^ 2 *
          ((p.nE : ℝ) * (1 - p.bI) + (p.nI : ℝ) * (1 - p.bE) - (1 - p.bE) * (1 - p.bI)) ≠ 0 :=
        ne_of_gt (mul_pos (mul_pos p.α_pos (sq_pos_of_pos p.μE_pos)) h3)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) h4
    · intro hnE hbE
      rw [HMat_det_exact p, hbE]
      have hne0 : p.nE - 1 ≠ 0 := by omega
      simp [hne0]
    · intro hnI hbI
      rw [HMat_det_exact p, hbI]
      have hne0 : p.nI - 1 ≠ 0 := by omega
      simp [hne0]

/-! ### Theorem Suite 2: Lemmas 1-2 Exact Spectrum, Example 2 & Lemma 2 Proof Repair -/

/-- **Theorem Suite 2 (Lemmas 1-2, Eqs. 5-8, Example 2 & Verbatim Erratum 5a)**:
    1. **Lemma 1 (Eq. 5)**: For every `N >= 1`, `K_N = 1_N 1_N^T - I_N` has eigenvector `1_N` with
       eigenvalue `N - 1`, every vector orthogonal to `1_N` is an eigenvector with eigenvalue `-1`,
       and `K_N.charpoly = (X - C (N - 1)) * (X + 1)^(N - 1)`.
    2. **Strengthened Lemma 2 (Eqs. 6-8, repairing Verbatim Erratum 5a)**:
       For ANY partition `P` of `ι` into nonempty clusters `κ`, the clustered column-structured
       Jacobian `J = -I + K * Lambda + B` satisfies:
       - Every `v in intraClusterSubspace P k` is an eigenvector of `J` with eigenvalue
         `-1 - a k + b k`.
       - Block-constant lifting intertwines `J` and `Jtilde`:
         `J *ᵥ clusterLift P c = clusterLift P (reducedJac P a b *ᵥ c)`.
       - **Exact characteristic polynomial factorization** (valid even when `Jtilde` is defective
         or has eigenvectors with zero cluster entries!):
         `J.charpoly = (reducedJac P a b).charpoly * prod_k (X - C (-1 - a k + b k))^(n_{I_k} - 1)`.
       - **Refutation of Lemma 2 Proof's "nonzero on each index set" and diagonalizability
         assumptions (XML L773-800)**: explicit witnesses showing (a) `[0, 1, -1]^T` is an
         eigenvector of `equalBranchJ3` vanishing identically on the excitatory cluster, and
         (b) `originReducedJac witnessExample12 1` is defective (every eigenvector is collinear
         with `[1, 1]^T`, geometric multiplicity `1 < 2`).
    3. **Example 2 (3-Cluster Spectrum)**: For `E, I_1, I_2` populations (`nE, nI1, nI2 >= 1`),
       the full Jacobian at `(xE, xI1, xI2)` has exact characteristic polynomial factorization into
       `lambda_E` (mult `nE - 1`), `lambda_{I_1}` (mult `nI1 - 1`), `lambda_{I_2}` (mult `nI2 - 1`),
       and the `3 x 3` reduced Jacobian, with `lambda_E < 0` whenever `g >= 0, bE <= 1`. -/
theorem solution_clustered_jacobian_spectrum_and_lemma2_repair :
    -- (1) Lemma 1: K_N spectrum and exact charpoly
    (∀ N : ℕ, 0 < N →
      KMat N *ᵥ onesVec N = ((N : ℝ) - 1) • onesVec N ∧
      (∀ v : Fin N → ℝ, (∑ j : Fin N, v j = 0) → KMat N *ᵥ v = (-1 : ℝ) • v) ∧
      (KMat N).charpoly = (X - C ((N : ℝ) - 1)) * (X + 1) ^ (N - 1)) ∧
    -- (2) Strengthened Lemma 2: intra-cluster eigenvectors, lifting intertwiner, exact charpoly
    (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (P : ClusterPartition ι κ) (a b : κ → ℝ),
      (∀ k : κ, ∀ v ∈ intraClusterSubspace P k,
        clusteredJac P a b *ᵥ v = (-1 - a k + b k) • v) ∧
      (∀ c : κ → ℝ,
        clusteredJac P a b *ᵥ clusterLift P c = clusterLift P (reducedJac P a b *ᵥ c)) ∧
      (clusteredJac P a b).charpoly =
        (reducedJac P a b).charpoly *
          ∏ k : κ, (X - C (-1 - a k + b k)) ^ (P.clusterSize k - 1)) ∧
    -- (3) Verbatim Erratum 5a witnesses: zero-coordinate eigenvector & defective Jtilde
    ((∀ nE α c s : ℝ, α ≠ 0 →
        equalBranchJ3 nE α c s *ᵥ ![0, 1, -1] = (-1 + α * c * s) • ![0, 1, -1]) ∧
     (∀ v : Fin 2 → ℝ,
        originReducedJac witnessExample12 1 *ᵥ v = (-1 : ℝ) • v → v 0 = v 1)) ∧
    -- (4) Example 2: 3-cluster Jacobian spectrum and negative excitatory eigenvalue
    (∀ (nE nI1 nI2 : ℕ) (hnE : 0 < nE) (hnI1 : 0 < nI1) (hnI2 : 0 < nI2)
      (μE α bE bI g xE xI1 xI2 : ℝ),
      0 < μE → 0 < α → bE ≤ 1 → 0 ≤ g →
      let N : ℝ := ((nE + (nI1 + nI2) : ℕ) : ℝ)
      let P3 := threeClusterPartition nE nI1 nI2 hnE hnI1 hnI2
      let a : Fin 3 → ℝ :=
        ![g * μE / Real.sqrt N * (1 / Real.cosh (g * xE) ^ 2),
          -(g * α * μE / Real.sqrt N) * (1 / Real.cosh (g * xI1) ^ 2),
          -(g * α * μE / Real.sqrt N) * (1 / Real.cosh (g * xI2) ^ 2)]
      let b : Fin 3 → ℝ := ![bE * a 0, bI * a 1, bI * a 2]
      (clusteredJac P3 a b).charpoly =
        (reducedJac P3 a b).charpoly *
          (X - C (-1 - a 0 + b 0)) ^ (nE - 1) *
          (X - C (-1 - a 1 + b 1)) ^ (nI1 - 1) *
          (X - C (-1 - a 2 + b 2)) ^ (nI2 - 1) ∧
      -1 - a 0 + b 0 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Lemma 1
    intro N hN
    refine ⟨?_, ?_, ?_⟩
    · funext i
      simp only [Matrix.mulVec, dotProduct, KMat, Matrix.of_apply, onesVec, mul_one, Pi.smul_apply,
        smul_eq_mul]
      have h : ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
        have h1 : ∀ j : Fin N, (if i = j then (0 : ℝ) else (1 : ℝ)) = 1 - (if j = i then 1 else 0) := by
          intro j
          by_cases hij : j = i
          · subst hij; simp
          · have hji : i ≠ j := Ne.symm hij
            simp [hij, hji]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      exact h
    · intro v hv
      funext i
      simp only [Matrix.mulVec, dotProduct, KMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ j : Fin N, (if i = j then (0 : ℝ) else 1) * v j = v j - (if j = i then v i else 0) := by
        intro j
        by_cases hij : j = i
        · subst hij; simp
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji]
      simp_rw [h1, Finset.sum_sub_distrib, hv, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · -- Use clusteredJac_charpoly with 1 cluster (κ = Fin 1), a = 1, b = 1
      let P1 : ClusterPartition (Fin N) (Fin 1) :=
        { cls := fun _ => 0
          rep := fun _ => ⟨0, hN⟩
          cls_rep := fun k => by fin_cases k; rfl }
      have hK_eq : KMat N = clusteredJac P1 (fun _ => 1) (fun _ => 1) := by
        ext i j; simp [KMat, clusteredJac]
      rw [hK_eq, clusteredJac_charpoly]
      have hsz : P1.clusterSize 0 = N := by
        simp [ClusterPartition.clusterSize, P1]
      have hred : (reducedJac P1 (fun _ => 1) (fun _ => 1)).charpoly = X - C ((N : ℝ) - 1) := by
        have hM : reducedJac P1 (fun _ => 1) (fun _ => 1) =
            Matrix.diagonal (fun _ : Fin 1 => (N : ℝ) - 1) := by
          ext r c; fin_cases r; fin_cases c
          simp [reducedJac, hsz]
        rw [hM, Matrix.charpoly_diagonal]
        simp
      rw [hred, Fin.prod_univ_one, hsz]
      have h1 : (-1 : ℝ) - 1 + 1 = -1 := by ring
      rw [h1, map_neg, map_one, sub_neg_eq_add]
  · -- (2) Strengthened Lemma 2
    intro ι κ _ _ _ _ P a b
    refine ⟨?_, ?_, clusteredJac_charpoly P a b⟩
    · intro k v ⟨hsupp, hsum⟩
      funext i
      simp only [Matrix.mulVec, dotProduct, clusteredJac, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : P.cls i = k
      · have hsplit : ∀ j : ι,
            (if i = j then -1 + b (P.cls i) else a (P.cls j)) * v j =
              a k * v j + (if j = i then (-1 - a k + b k) * v i else 0) := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [hi]; ring
          · have hij : i ≠ j := Ne.symm hji
            by_cases hjk : P.cls j = k
            · simp [hij, hji, hjk]
            · simp [hij, hji, hsupp j hjk]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_add,
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · rw [hsupp i hi, mul_zero]
        have hsplit : ∀ j : ι,
            (if i = j then -1 + b (P.cls i) else a (P.cls j)) * v j = a k * v j := by
          intro j
          by_cases hjk : P.cls j = k
          · have hij : i ≠ j := by intro h; exact hi (by rw [h, hjk])
            simp [hij, hjk]
          · simp [hsupp j hjk]
        simp_rw [hsplit, ← Finset.mul_sum, hsum, mul_zero]
    · intro c
      funext i
      simp only [Matrix.mulVec, dotProduct, clusteredJac, reducedJac, clusterLift, Matrix.of_apply]
      set r := P.cls i
      have hterm : ∀ j : ι,
          (if i = j then -1 + b r else a (P.cls j)) * c (P.cls j) =
            a (P.cls j) * c (P.cls j) +
            (if j = i then (-1 - a r + b r) * c r else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [r]; ring
        · have hij : i ≠ j := Ne.symm hji
          simp [hij, hji]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.cls) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ s : κ,
          ∑ j ∈ Finset.univ.filter (fun j : ι => P.cls j = s), a (P.cls j) * c (P.cls j) =
            (P.clusterSize s : ℝ) * a s * c s := by
        intro s
        have hc : ∀ j ∈ Finset.univ.filter (fun j : ι => P.cls j = s),
            a (P.cls j) * c (P.cls j) = a s * c s := by
          intro j hj; rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rfl
      simp_rw [hfib]
      have hrhs : ∀ s : κ,
          (if r = s then -1 + ((P.clusterSize r : ℝ) - 1) * a r + b r
           else (P.clusterSize s : ℝ) * a s) * c s =
            (P.clusterSize s : ℝ) * a s * c s +
            (if s = r then (-1 - a r + b r) * c r else 0) := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simp; ring
        · have hrs : r ≠ s := Ne.symm hsr
          simp [hrs, hsr]
      simp_rw [hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
  · -- (3) Verbatim Erratum 5a witnesses
    refine ⟨?_, ?_⟩
    · intro nE α c s hα
      funext i
      fin_cases i <;>
        simp [equalBranchJ3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp [hα] <;> ring
    · intro v hv
      have h0 := congrFun hv 0
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [originReducedJac, originReducedCore, witnessExample12, EINetworkParams.N,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, ↓reduceIte, h01] at h0
      have hpos : (0 : ℝ) < (7 / 10 : ℝ) / Real.sqrt 5 * 4 := by positivity
      have hcast : (((4 + 1 : ℕ) : ℝ)) = 5 := by norm_num
      rw [hcast] at h0
      have hsimp : ((7 / 10 : ℝ) / Real.sqrt 5 * 4) * (v 0 - v 1) = 0 := by linarith
      have hdiff : v 0 - v 1 = 0 := (mul_eq_zero.mp hsimp).resolve_left (ne_of_gt hpos)
      linarith
  · -- (4) Example 2: 3-cluster Jacobian charpoly & negative excitatory eigenvalue
    intro nE nI1 nI2 hnE hnI1 hnI2 μE α bE bI g xE xI1 xI2 hμE hα hbE hg N P3 a b
    have hsz0 : P3.clusterSize 0 = nE := by
      unfold ClusterPartition.clusterSize P3 threeClusterPartition
      have hbij : (Finset.univ.filter (fun i : Fin (nE + (nI1 + nI2)) =>
          (if i.val < nE then (0 : Fin 3) else if i.val < nE + nI1 then 1 else 2) = 0)).card =
          (Finset.univ : Finset (Fin nE)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · have h := (Finset.mem_filter.mp hi).2
          by_contra hlt; split_ifs at h <;> simp_all
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j _
          refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j.isLt]⟩,
            by ext; rfl⟩
      simpa using hbij
    have hsz1 : P3.clusterSize 1 = nI1 := by
      unfold ClusterPartition.clusterSize P3 threeClusterPartition
      have hbij : (Finset.univ.filter (fun i : Fin (nE + (nI1 + nI2)) =>
          (if i.val < nE then (0 : Fin 3) else if i.val < nE + nI1 then 1 else 2) = 1)).card =
          (Finset.univ : Finset (Fin nI1)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - nE, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · have h := (Finset.mem_filter.mp hi).2
          by_cases h1 : i.val < nE
          · simp [h1] at h
          · by_cases h2 : i.val < nE + nI1
            · omega
            · simp [h1, h2] at h
        · intro i1 hi1 i2 hi2 heq
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have ha1 : ¬ i1.val < nE := by intro h; simp [h] at h1
          have ha2 : ¬ i2.val < nE := by intro h; simp [h] at h2
          have hv : i1.val - nE = i2.val - nE := by simpa using congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨nE + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hj := j.isLt
              have h1 : ¬ nE + j.val < nE := by omega
              have h2 : nE + j.val < nE + nI1 := by omega
              simp [h1, h2]⟩,
            by ext; dsimp; omega⟩
      simpa using hbij
    have hsz2 : P3.clusterSize 2 = nI2 := by
      have htot : P3.clusterSize 0 + P3.clusterSize 1 + P3.clusterSize 2 = nE + (nI1 + nI2) := by
        have hsum : ∑ k : Fin 3, P3.clusterSize k = Fintype.card (Fin (nE + (nI1 + nI2))) := by
          unfold ClusterPartition.clusterSize
          rw [← Finset.card_eq_sum_card_fiberwise (f := P3.cls) (fun _ _ => Finset.mem_univ _)]
          exact Finset.card_univ
        rw [Fin.sum_univ_three, Fintype.card_fin] at hsum
        exact hsum
      omega
    constructor
    · rw [clusteredJac_charpoly P3 a b, Fin.prod_univ_three, hsz0, hsz1, hsz2]
      ring
    · have ha0 : 0 ≤ a 0 := by
        simp only [a, Matrix.cons_val_zero]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        positivity
      have hb0 : b 0 = bE * a 0 := rfl
      rw [hb0]
      nlinarith

/-! ### Theorem Suite 3: Origin Spectrum, Reduced Self-Coupling & Inhibition-Dominated Networks -/

/-- **Theorem Suite 3 (Examples 1, 1.1, 1.2, Secs. 3.5-3.6, Eqs. 9-10 & Errata 2 & 5b)**:
    1. **Exact 2x2 origin spectrum & arithmetic-mean law**: in any balanced network (`alpha = nE/nI`),
       - `originReducedJac p g` matches Eq. (9) and has exact trace `2 * originComplexRe p g` and
         discriminant `-(g*muE/sqrt N)^2 * (alpha*(1-bI) + (1-bE)) * (4*nE - (alpha*(1-bI) + (1-bE)))`.
       - Exact arithmetic-mean law: `originComplexRe p g = (lambdaE p g + lambdaI p g) / 2`.
       - **Automatic Complex-Pair Theorem**: for EVERY integer balanced network (`nE, nI >= 1`,
         `0 <= bE, bI <= 1`), `4 * nE > alpha * (1 - bI) + (1 - bE)` holds AUTOMATICALLY; hence
         for `g > 0`, `originComplexIm p g > 0` and `lambdaE < Re(lambda_{1,2}) < lambdaI` hold
         **iff** `(bE, bI) != (1, 1)` (at `bE = bI = 1`, `omega = 0` and `lambdaE = lambda = lambdaI = -1`,
         proving **Verbatim Erratum 5b**, XML L957-994).
       - Exact `Eque` trace cancellation: `nE - alpha * nI = N * (1 - f) * (f/(1 - f) - alpha)`.
       - Example 1.1 stability for `alpha <= 1`: when `bE = bI = 0` and `alpha <= 1`,
         `originComplexRe p g < 0` for ALL `g >= 0` (clarifying XML L1209).
    2. **Verbatim Erratum 2 (Sec. 3.5, XML L2953-2962)**: for `0 <= bE <= 1`, `0 <= bI < 1`, and
       `alpha * (1 - bI) - (1 - bE) > 0`:
       - Exact ratio `gHopfB p / gStarB p = 2 * alpha * (1 - bI) / (alpha * (1 - bI) - (1 - bE)) >= 2 > 1`,
         hence **`gHopfB p >= 2 * gStarB p > gStarB p` strictly everywhere**, with
         `gHopfB p = 2 * gStarB p` iff `bE = 1` (refuting XML L2953-2962's claim that
         `g^{*,b} <= g^{H,b}` with equality iff `bE = 1`!).
       - Exact threshold comparison: for `alpha > 1`, `gHopfB p >= gHopf p <-> bE - alpha * bI <= 0`,
         and `gStarB p >= gStar p`.
    3. **Inhibition-Dominated Networks (Sec. 3.6, `Equq`-`Equr`)**:
       - Exact algebraic equivalence of `Equq` and `Equr`.
       - **Automatic Complex-Pair Sufficiency Theorem**: whenever `alpha >= nE / nI` (balanced or
         inhibition-dominated) and `tr(M_inh) > 0` (`Equq`), the discriminant of `M_inh` is
         STRICTLY NEGATIVE (`tr(M_inh)^2 - 4 * det(M_inh) < 0`), guaranteeing a genuine Hopf
         bifurcation at `g = gHopfInh p > 0`, with `gHopfInh p > 2 * gStarB p` strictly! -/
theorem solution_origin_spectrum_bifurcation_thresholds_and_erratum2 (p : EINetworkParams) :
    -- (1) Balanced origin spectrum, arithmetic-mean law, automatic complex pair & Erratum 5b
    (p.IsBalanced → ∀ g : ℝ,
      originReducedJac p g =
        -(1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (g * p.μE / Real.sqrt (p.N : ℝ)) •
            !![(p.nE : ℝ) - (1 - p.bE), -(p.nE : ℝ);
               (p.nE : ℝ), -(p.nE : ℝ) + p.α * (1 - p.bI)] ∧
      Matrix.trace (originReducedJac p g) = 2 * originComplexRe p g ∧
      originComplexRe p g = (lambdaE p g + lambdaI p g) / 2 ∧
      (Matrix.trace (originReducedCore p)) ^ 2 - 4 * Matrix.det (originReducedCore p) =
        -(p.α * (1 - p.bI) + (1 - p.bE)) *
          (4 * (p.nE : ℝ) - (p.α * (1 - p.bI) + (1 - p.bE))) ∧
      (p.α * (1 - p.bI) + (1 - p.bE)) / 4 < (p.nE : ℝ) ∧
      (0 < g →
        ((0 < originComplexIm p g ↔ (p.bE < 1 ∨ p.bI < 1)) ∧
         (lambdaE p g < originComplexRe p g ∧ originComplexRe p g < lambdaI p g ↔
            (p.bE < 1 ∨ p.bI < 1)))) ∧
      (p.bE = 1 → p.bI = 1 →
        originComplexIm p g = 0 ∧
        lambdaE p g = -1 ∧ originComplexRe p g = -1 ∧ lambdaI p g = -1)) ∧
    -- (2) Exact Eque trace scaling identity & Example 1.1 stability for alpha <= 1
    ((p.nE : ℝ) - p.α * (p.nI : ℝ) =
      (p.N : ℝ) * (1 - p.fFrac) * (p.fFrac / (1 - p.fFrac) - p.α)) ∧
    (p.bE = 0 → p.bI = 0 → p.α ≤ 1 → ∀ g : ℝ, 0 ≤ g → originComplexRe p g < 0) ∧
    -- (3) Reduced self-coupling & Verbatim Erratum 2 (g^{H,b} >= 2 g^{*,b} > g^{*,b})
    (p.bI < 1 →
      gStar p ≤ gStarB p ∧
      (0 < p.α * (1 - p.bI) - (1 - p.bE) →
        gHopfB p / gStarB p =
          2 * p.α * (1 - p.bI) / (p.α * (1 - p.bI) - (1 - p.bE)) ∧
        2 * gStarB p ≤ gHopfB p ∧
        gStarB p < gHopfB p ∧
        (gHopfB p = 2 * gStarB p ↔ p.bE = 1) ∧
        gHopfB p ≠ gStarB p ∧
        (1 < p.α → (gHopf p ≤ gHopfB p ↔ p.bE - p.α * p.bI ≤ 0)))) ∧
    -- (4) Inhibition-dominated networks (Sec. 3.6): Equq <-> Equr & automatic complex-pair Hopf
    (((p.nE : ℝ) - p.α * (p.nI : ℝ) + p.α * (1 - p.bI) - (1 - p.bE) > 0 ↔
        p.α * (1 - p.bI) - (1 - p.bE) >
          (p.α - (p.nE : ℝ) / (p.nI : ℝ)) * (1 - p.fFrac) * (p.N : ℝ)) ∧
     ((p.nE : ℝ) ≤ p.α * (p.nI : ℝ) →
      0 < Matrix.trace (originReducedCore p) →
        (Matrix.trace (originReducedCore p)) ^ 2 - 4 * Matrix.det (originReducedCore p) < 0 ∧
        0 < gHopfInh p ∧
        (p.bI < 1 → 2 * gStarB p ≤ gHopfInh p ∧
          (p.IsInhibitionDominated → 2 * gStarB p < gHopfInh p)))) := by
  have hsqN : 0 < Real.sqrt (p.N : ℝ) := network_sqrtN_pos p
  have hnE1 : (1 : ℝ) ≤ (p.nE : ℝ) := by exact_mod_cast p.nE_pos
  have hnI1 : (1 : ℝ) ≤ (p.nI : ℝ) := by exact_mod_cast p.nI_pos
  have hN_eq : (p.N : ℝ) = (p.nE : ℝ) + (p.nI : ℝ) := by
    unfold EINetworkParams.N; push_cast; rfl
  have hN_ne : (p.N : ℝ) ≠ 0 := ne_of_gt (network_N_real_pos p)
  have h1mf : 1 - p.fFrac = (p.nI : ℝ) / (p.N : ℝ) := by
    unfold EINetworkParams.fFrac
    field_simp [hN_ne]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Balanced origin spectrum & Erratum 5b
    intro hbal g
    unfold EINetworkParams.IsBalanced at hbal
    have hcore_bal : originReducedCore p =
        !![(p.nE : ℝ) - (1 - p.bE), -(p.nE : ℝ);
           (p.nE : ℝ), -(p.nE : ℝ) + p.α * (1 - p.bI)] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [originReducedCore] <;> linarith
    have htr_core : Matrix.trace (originReducedCore p) = p.α * (1 - p.bI) - (1 - p.bE) := by
      rw [hcore_bal, Matrix.trace_fin_two]; simp; ring
    have hdet_core : Matrix.det (originReducedCore p) =
        (p.nE : ℝ) * (p.α * (1 - p.bI) + (1 - p.bE)) - p.α * (1 - p.bE) * (1 - p.bI) := by
      rw [hcore_bal, Matrix.det_fin_two]; simp; ring
    have hauto : (p.α * (1 - p.bI) + (1 - p.bE)) / 4 < (p.nE : ℝ) := by
      have hle1 : p.α * (1 - p.bI) ≤ p.α := by nlinarith [p.α_pos, p.bI_nonneg]
      have hle2 : 1 - p.bE ≤ 1 := by linarith [p.bE_nonneg]
      have hα_le : p.α ≤ (p.nE : ℝ) := by nlinarith [p.α_pos]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, hauto, ?_, ?_⟩
    · rw [originReducedJac, hcore_bal]
    · simp only [originReducedJac, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_one,
        Matrix.trace_smul, smul_eq_mul, htr_core, originComplexRe]
      norm_num; ring
    · unfold originComplexRe lambdaE lambdaI; ring
    · rw [htr_core, hdet_core]; ring
    · intro hg
      have hc_pos : 0 < g * p.μE / Real.sqrt (p.N : ℝ) := by
        exact div_pos (mul_pos hg p.μE_pos) hsqN
      have hsum_pos_iff : 0 < p.α * (1 - p.bI) + (1 - p.bE) ↔ (p.bE < 1 ∨ p.bI < 1) := by
        constructor
        · intro h
          by_contra hnot
          push Not at hnot
          have hbE1 : p.bE = 1 := le_antisymm p.bE_le_one hnot.1
          have hbI1 : p.bI = 1 := le_antisymm p.bI_le_one hnot.2
          rw [hbE1, hbI1] at h
          linarith
        · rintro (hbE | hbI)
          · nlinarith [p.α_pos, p.bI_le_one]
          · nlinarith [p.α_pos, p.bE_le_one]
      constructor
      · unfold originComplexIm
        have hrad2 : 0 < Real.sqrt ((p.nE : ℝ) - (p.α * (1 - p.bI) + (1 - p.bE)) / 4) :=
          Real.sqrt_pos.mpr (by linarith)
        rw [mul_pos_iff_of_pos_right hrad2, mul_pos_iff_of_pos_left hc_pos, Real.sqrt_pos]
        exact hsum_pos_iff
      · unfold lambdaE originComplexRe lambdaI
        have hmul : g * p.α * p.μE / Real.sqrt (p.N : ℝ) =
            (g * p.μE / Real.sqrt (p.N : ℝ)) * p.α := by ring
        rw [hmul]
        constructor
        · intro ⟨h1, _⟩
          apply hsum_pos_iff.mp
          have hdiff : 0 < (g * p.μE / Real.sqrt (p.N : ℝ)) *
              ((p.α * (1 - p.bI) + (1 - p.bE)) / 2) := by linarith
          nlinarith
        · intro hor
          have hsp := hsum_pos_iff.mpr hor
          constructor <;> nlinarith
    · intro hbE hbI
      simp [originComplexIm, lambdaE, originComplexRe, lambdaI, hbE, hbI]
  · -- (2a) Exact Eque trace scaling identity
    have h1mf_ne : 1 - p.fFrac ≠ 0 := by
      rw [h1mf]; exact div_ne_zero (ne_of_gt (by linarith : (0 : ℝ) < p.nI)) hN_ne
    have hrat : p.fFrac / (1 - p.fFrac) = (p.nE : ℝ) / (p.nI : ℝ) := by
      rw [h1mf]; unfold EINetworkParams.fFrac
      field_simp [hN_ne, ne_of_gt (by linarith : (0 : ℝ) < p.nI)]
    rw [hrat, h1mf]
    field_simp [hN_ne, ne_of_gt (by linarith : (0 : ℝ) < p.nI)]
  · -- (2b) Example 1.1 stability for alpha <= 1
    intro hbE hbI hα g hg
    unfold originComplexRe
    rw [hbE, hbI]
    have h1 : 0 ≤ g * p.μE / Real.sqrt (p.N : ℝ) :=
      div_nonneg (mul_nonneg hg (le_of_lt p.μE_pos)) (le_of_lt hsqN)
    nlinarith
  · -- (3) Reduced self-coupling & Verbatim Erratum 2
    intro hbI
    have h1mbI : 0 < 1 - p.bI := by linarith
    have hdStarB : 0 < p.α * p.μE * (1 - p.bI) := mul_pos (mul_pos p.α_pos p.μE_pos) h1mbI
    have hdStar : 0 < p.α * p.μE := mul_pos p.α_pos p.μE_pos
    refine ⟨?_, ?_⟩
    · unfold gStar gStarB
      exact div_le_div_of_nonneg_left (le_of_lt hsqN) hdStarB
        (by nlinarith [p.bI_nonneg, p.α_pos, p.μE_pos])
    · intro hpos
      have hdHopfB : 0 < p.μE * (p.α * (1 - p.bI) - (1 - p.bE)) := mul_pos p.μE_pos hpos
      have hratio : gHopfB p / gStarB p =
          2 * p.α * (1 - p.bI) / (p.α * (1 - p.bI) - (1 - p.bE)) := by
        unfold gHopfB gStarB
        field_simp [ne_of_gt p.μE_pos, ne_of_gt p.α_pos, ne_of_gt h1mbI, ne_of_gt hpos,
          ne_of_gt hsqN]
      have hge2 : 2 * gStarB p ≤ gHopfB p := by
        unfold gHopfB gStarB
        rw [mul_div_assoc', div_le_div_iff₀ hdStarB hdHopfB]
        have h1mbE : 0 ≤ 1 - p.bE := by linarith [p.bE_le_one]
        have hfac : 0 < 2 * Real.sqrt (p.N : ℝ) * p.μE :=
          mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos
        nlinarith
      have hStarB_pos : 0 < gStarB p := div_pos hsqN hdStarB
      have hstrict : gStarB p < gHopfB p := by linarith
      have heq2 : gHopfB p = 2 * gStarB p ↔ p.bE = 1 := by
        unfold gHopfB gStarB
        rw [mul_div_assoc', div_eq_div_iff (ne_of_gt hdHopfB) (ne_of_gt hdStarB)]
        constructor
        · intro heq
          have hsub : 2 * Real.sqrt (p.N : ℝ) * p.μE * (1 - p.bE) = 0 := by linarith
          have hc_ne : 2 * Real.sqrt (p.N : ℝ) * p.μE ≠ 0 :=
            ne_of_gt (mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos)
          have h0 : 1 - p.bE = 0 := (mul_eq_zero.mp hsub).resolve_left hc_ne
          linarith
        · intro hbE1; rw [hbE1]; ring
      have hne : gHopfB p ≠ gStarB p := ne_of_gt hstrict
      refine ⟨hratio, hge2, hstrict, heq2, hne, ?_⟩
      intro hα1
      have hdHopf : 0 < p.μE * (p.α - 1) := mul_pos p.μE_pos (by linarith)
      unfold gHopf gHopfB
      rw [div_le_div_iff₀ hdHopf hdHopfB]
      constructor
      · intro hle
        have h0 : 0 ≤ 2 * Real.sqrt (p.N : ℝ) * p.μE * (p.α * p.bI - p.bE) := by linarith
        have hc : 0 < 2 * Real.sqrt (p.N : ℝ) * p.μE :=
          mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos
        nlinarith
      · intro hle
        have hc : 0 < 2 * Real.sqrt (p.N : ℝ) * p.μE :=
          mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos
        nlinarith
  · -- (4) Inhibition-dominated networks (Sec. 3.6)
    constructor
    · rw [h1mf]
      have hterm : (p.α - (p.nE : ℝ) / (p.nI : ℝ)) * ((p.nI : ℝ) / (p.N : ℝ)) * (p.N : ℝ) =
          p.α * (p.nI : ℝ) - (p.nE : ℝ) := by
        field_simp [hN_ne, ne_of_gt (by linarith : (0 : ℝ) < p.nI)]
      rw [hterm]
      constructor <;> intro h <;> linarith
    · intro hinh htr
      have htr_val : Matrix.trace (originReducedCore p) =
          ((p.nE : ℝ) - (1 - p.bE)) - p.α * ((p.nI : ℝ) - (1 - p.bI)) := by
        simp [originReducedCore, Matrix.trace_fin_two]; ring
      have hdet_val : Matrix.det (originReducedCore p) =
          -((p.nE : ℝ) - (1 - p.bE)) * (p.α * ((p.nI : ℝ) - (1 - p.bI))) +
            p.α * (p.nE : ℝ) * (p.nI : ℝ) := by
        simp [originReducedCore, Matrix.det_fin_two]; ring
      set Pval := (p.nE : ℝ) - (1 - p.bE)
      set Qval := p.α * ((p.nI : ℝ) - (1 - p.bI))
      have hQ_nonneg : 0 ≤ Qval := mul_nonneg (le_of_lt p.α_pos) (by linarith [p.bI_nonneg])
      have hQP : Qval < Pval := by linarith
      have hP_le : Pval ≤ (p.nE : ℝ) := by linarith [p.bE_le_one]
      have hPQ_lt : Pval + Qval < 2 * (p.nE : ℝ) := by linarith
      have hPQ_nonneg : 0 ≤ Pval + Qval := by linarith
      have hdisc : (Matrix.trace (originReducedCore p)) ^ 2 - 4 * Matrix.det (originReducedCore p) < 0 := by
        have hid : (Matrix.trace (originReducedCore p)) ^ 2 - 4 * Matrix.det (originReducedCore p) =
            (Pval + Qval) ^ 2 - 4 * p.α * (p.nE : ℝ) * (p.nI : ℝ) := by
          rw [htr_val, hdet_val]; ring
        rw [hid]
        have hsq1 : (Pval + Qval) ^ 2 < (2 * (p.nE : ℝ)) ^ 2 := by nlinarith
        have hsq2 : (2 * (p.nE : ℝ)) ^ 2 ≤ 4 * p.α * (p.nE : ℝ) * (p.nI : ℝ) := by nlinarith
        linarith
      have hdenom_eq : (p.nE : ℝ) - p.α * (p.nI : ℝ) + p.α * (1 - p.bI) - (1 - p.bE) =
          Matrix.trace (originReducedCore p) := by
        rw [htr_val]; ring
      have hgH_pos : 0 < gHopfInh p := by
        unfold gHopfInh
        rw [hdenom_eq]
        exact div_pos (mul_pos (by norm_num) hsqN) (mul_pos p.μE_pos htr)
      refine ⟨hdisc, hgH_pos, ?_⟩
      intro hbI
      have h1mbI : 0 < 1 - p.bI := by linarith
      have hd1 : 0 < p.α * p.μE * (1 - p.bI) := mul_pos (mul_pos p.α_pos p.μE_pos) h1mbI
      have hd2 : 0 < p.μE * Matrix.trace (originReducedCore p) := mul_pos p.μE_pos htr
      constructor
      · unfold gStarB gHopfInh
        rw [hdenom_eq, mul_div_assoc', div_le_div_iff₀ hd1 hd2]
        have hle : Matrix.trace (originReducedCore p) ≤ p.α * (1 - p.bI) := by
          rw [htr_val]; linarith [p.bE_le_one]
        have hfac : 0 < 2 * Real.sqrt (p.N : ℝ) * p.μE :=
          mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos
        nlinarith
      · intro hstrict_inh
        unfold EINetworkParams.IsInhibitionDominated at hstrict_inh
        unfold gStarB gHopfInh
        rw [hdenom_eq, mul_div_assoc', div_lt_div_iff₀ hd1 hd2]
        have hlt : Matrix.trace (originReducedCore p) < p.α * (1 - p.bI) := by
          rw [htr_val]; linarith [p.bE_le_one]
        have hfac : 0 < 2 * Real.sqrt (p.N : ℝ) * p.μE :=
          mul_pos (mul_pos (by norm_num) hsqN) p.μE_pos
        nlinarith

/-! ### Theorem Suite 4: Representation Theory, Absolute Irreducibility, Isotropy & Erratum 3 -/

/-- Helper: elementary difference vector `e_a - e_b` in `zeroSumSubspace n`. -/
private def diffVec {n : ℕ} (a b : Fin n) : Fin n → ℝ :=
  fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)

private lemma diffVec_mem_zeroSum {n : ℕ} (a b : Fin n) :
    diffVec a b ∈ zeroSumSubspace n := by
  change ∑ i : Fin n, ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) = 0
  simp [Finset.sum_sub_distrib]

private lemma permAct_swap_sub {n : ℕ} (a b : Fin n) (u : Fin n → ℝ) :
    u - permAct (Equiv.swap a b) u = (u a - u b) • diffVec a b := by
  funext i
  simp only [Pi.sub_apply, permAct, Equiv.symm_swap, Pi.smul_apply, smul_eq_mul, diffVec]
  by_cases hia : i = a
  · subst hia
    by_cases hab : i = b
    · subst hab; simp
    · simp [hab, Equiv.swap_apply_left]
  · by_cases hib : i = b
    · subst hib
      simp [hia, Equiv.swap_apply_right]
    · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]

private lemma permAct_diffVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    permAct σ (diffVec a b) = diffVec (σ a) (σ b) := by
  funext i
  simp only [permAct, diffVec, Equiv.symm_apply_eq]

/-- Any zero-sum vector `u in R^n` is a linear combination of `diffVec i 0` (for `n >= 1`). -/
private lemma zeroSum_eq_sum_diffVec {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (hu : ∑ i : Fin n, u i = 0) :
    u = ∑ i : Fin n, u i • diffVec i ⟨0, hn⟩ := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diffVec, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, (if j = i then u i else 0) = u j := by
    simp
  have h2 : ∑ i : Fin n, (if j = ⟨0, hn⟩ then u i else 0) = 0 := by
    by_cases hj : j = ⟨0, hn⟩
    · simp [hj, hu]
    · simp [hj]
  rw [h1, h2, sub_zero]

/-- **Theorem Suite 4 (Theorems 1-2, Secs. 3.1-3.2, 4.1, Eqs. 13-15, 21-22 & Verbatim Erratum 3)**:
    1. **Verbatim Erratum 3 (Sec. 3.1, XML L2367-2385)**: refutes the paper's false criterion that
       a single vector with full-rank orbit proves irreducibility via TWO explicit counterexamples:
       - `Z_2` acting on `R^2` via `σ(x, y) = (x, -y)`: the orbit of `(1, 1)` spans all of `R^2`,
         yet `{(x, 0)}` is a proper nonzero `Z_2`-invariant subspace (reducible!).
       - `S_3` permuting `R^3`: the orbit of `(1, 0, 0)` spans all of `R^3`, yet `span {1_3}` is a
         proper nonzero `S_3`-invariant subspace (reducible!).
    2. **Repaired Irreducibility Theorem**: for EVERY `nI >= 2`, the inhibitory kernel
       `V = zeroSumSubspace nI` is genuinely `S_{nI}`-irreducible: for EVERY nonzero `u in V`,
       the `R`-span of its `S_{nI}`-orbit equals ALL of `V`.
    3. **Repaired Absolute Irreducibility Theorem (Schur Endomorphism Rigidity)**: for EVERY
       `nI >= 2`, every `S_{nI}`-equivariant linear endomorphism `L : V -> V` is a scalar multiple
       `c • id_V` (the full hypothesis required by Theorem 1, the Equivariant Branching Lemma!),
       and the eigenvalue crossing rate at `g^*` is strictly positive (`d(lambda_I)/dg > 0` for
       `bI < 1`, supplying the transversality hypothesis omitted from Theorem 1).
    4. **Exact 2-Cluster Isotropy & `dim Fix_V(Sigma) = 1` (Eqs. 13, 15)**: for any `nI1, nI2 >= 1`,
       `fixInZeroSum (twoClusterSubgroup nI1 nI2) = R ∙ eq15Generator nI1 nI2` (1D span of Eq. 15's
       nonzero generator), AND `twoClusterSubgroup nI1 nI2` is the EXACT isotropy subgroup of
       `eq15Generator nI1 nI2` in `S_{nI1 + nI2}`.
    5. **Exact `k`-Cluster Fixed-Point Characterization (Sec. 4.1, Eqs. 21-22, e.g. 2-3-5 -> dim 2)**:
       for any `k`-cluster partition `P` of `Fin nI` (`k >= 1`), `fixInZeroSum (kClusterSubgroup P.cls)`
       is linearly isomorphic to `zeroSumSubspace k` (dimension `k - 1`, so `dim = 1` for 2-cluster
       `I_1/I_2` and `dim = 2` for 3-cluster `2-3-5` in `nI = 10`!). -/
theorem solution_representation_irreducibility_isotropy_and_erratum3 :
    -- (1) Verbatim Erratum 3 counterexamples: cyclic full-rank orbit does NOT imply irreducibility
    ((∃ (v : Fin 2 → ℝ) (W : Submodule ℝ (Fin 2 → ℝ)),
        (∀ w : Fin 2 → ℝ, w ∈ Submodule.span ℝ {v, ![v 0, -v 1]}) ∧
        W ≠ ⊥ ∧ W ≠ ⊤ ∧
        (∀ w ∈ W, (![w 0, -w 1] : Fin 2 → ℝ) ∈ W)) ∧
     (∃ (v : Fin 3 → ℝ) (W : Submodule ℝ (Fin 3 → ℝ)),
        (∀ w : Fin 3 → ℝ, w ∈ Submodule.span ℝ (Set.range fun σ : Equiv.Perm (Fin 3) => permAct σ v)) ∧
        W ≠ ⊥ ∧ W ≠ ⊤ ∧
        (∀ σ : Equiv.Perm (Fin 3), ∀ w ∈ W, permAct σ w ∈ W))) ∧
    -- (2) Repaired Irreducibility of V = zeroSumSubspace nI for every nI >= 2
    (∀ nI : ℕ, 2 ≤ nI → ∀ u ∈ zeroSumSubspace nI, u ≠ 0 →
      Submodule.span ℝ (Set.range fun σ : Equiv.Perm (Fin nI) => permAct σ u) =
        zeroSumSubspace nI) ∧
    -- (3) Repaired Absolute Irreducibility (End_{S_nI}(V) = R * id) + Transversality
    (∀ nI : ℕ, 2 ≤ nI →
      ∀ L : (Fin nI → ℝ) →ₗ[ℝ] (Fin nI → ℝ),
        (∀ u ∈ zeroSumSubspace nI, L u ∈ zeroSumSubspace nI) →
        (∀ σ : Equiv.Perm (Fin nI), ∀ u ∈ zeroSumSubspace nI,
          L (permAct σ u) = permAct σ (L u)) →
        ∃ c : ℝ, ∀ u ∈ zeroSumSubspace nI, L u = c • u) ∧
    (∀ p : EINetworkParams, p.bI < 1 →
      ∀ g : ℝ, HasDerivAt (lambdaI p) (p.α * p.μE / Real.sqrt (p.N : ℝ) * (1 - p.bI)) g ∧
        0 < p.α * p.μE / Real.sqrt (p.N : ℝ) * (1 - p.bI)) ∧
    -- (4) Eq. (15) exact 1D fixed-point subspace & exact isotropy subgroup property
    (∀ nI1 nI2 : ℕ, 0 < nI1 → 0 < nI2 →
      eq15Generator nI1 nI2 ≠ 0 ∧
      fixInZeroSum (twoClusterSubgroup nI1 nI2) = Submodule.span ℝ {eq15Generator nI1 nI2} ∧
      ∀ σ : Equiv.Perm (Fin (nI1 + nI2)),
        permAct σ (eq15Generator nI1 nI2) = eq15Generator nI1 nI2 ↔
          σ ∈ twoClusterSubgroup nI1 nI2) ∧
    -- (5) General k-cluster fixed-point subspace isomorphism with zeroSumSubspace k (dim = k - 1)
    (∀ (nI k : ℕ) (P : ClusterPartition (Fin nI) (Fin k)),
      Nonempty (fixInZeroSum (kClusterSubgroup P.cls) ≃ₗ[ℝ] zeroSumSubspace k)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Z_2 on R^2 counterexample
    let v : Fin 2 → ℝ := ![1, 1]
    let W : Submodule ℝ (Fin 2 → ℝ) :=
      { carrier := { w | w 1 = 0 }
        add_mem' := by intro a b ha hb; change a 1 + b 1 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := by intro c a ha; change c * a 1 = 0; rw [ha, mul_zero] }
    refine ⟨v, W, ?_, ?_, ?_, ?_⟩
    · intro w
      have hw : w = ((w 0 + w 1) / 2) • v + ((w 0 - w 1) / 2) • (![v 0, -v 1] : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> simp [v] <;> ring
      rw [hw]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · intro hbot
      have hmem : (![1, 0] : Fin 2 → ℝ) ∈ W := rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
      norm_num at h0
    · intro htop
      have hmem : (![0, 1] : Fin 2 → ℝ) ∈ W := by rw [htop]; trivial
      change (1 : ℝ) = 0 at hmem
      norm_num at hmem
    · intro w hw
      change -(w 1) = 0
      rw [hw, neg_zero]
  · -- (1b) S_3 on R^3 counterexample
    let v : Fin 3 → ℝ := ![1, 0, 0]
    let W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {onesVec 3}
    refine ⟨v, W, ?_, ?_, ?_, ?_⟩
    · intro w
      have h0 : permAct (1 : Equiv.Perm (Fin 3)) v = ![1, 0, 0] := by
        funext i; fin_cases i <;> rfl
      have h1 : permAct (Equiv.swap (0 : Fin 3) 1) v = ![0, 1, 0] := by
        funext i; fin_cases i <;> simp [permAct, v, Equiv.swap_apply_def]
      have h2 : permAct (Equiv.swap (0 : Fin 3) 2) v = ![0, 0, 1] := by
        funext i; fin_cases i <;> simp [permAct, v, Equiv.swap_apply_def]
      have hw : w = w 0 • permAct 1 v + w 1 • permAct (Equiv.swap 0 1) v +
          w 2 • permAct (Equiv.swap 0 2) v := by
        rw [h0, h1, h2]
        funext i; fin_cases i <;> simp
      rw [hw]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Equiv.swap 0 1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Equiv.swap 0 2, rfl⟩))
    · intro hbot
      have hmem : onesVec 3 ∈ W := Submodule.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
      norm_num [onesVec] at h0
    · intro htop
      have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ W := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp [onesVec] at h0 h1
      linarith
    · intro σ w hw
      rw [Submodule.mem_span_singleton] at hw ⊢
      rcases hw with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      funext i; simp [permAct, onesVec]
  · -- (2) Repaired Irreducibility of zeroSumSubspace nI for nI >= 2
    intro nI hnI u hu hune
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      change ∑ i : Fin nI, u (σ.symm i) = 0
      rw [Equiv.sum_comp σ.symm u]
      exact hu
    · -- Since u != 0 and sum u = 0, there exist a, b with u a != u b
      have hab : ∃ a b : Fin nI, u a ≠ u b := by
        by_contra hall
        push Not at hall
        have hpos : 0 < nI := by omega
        let i0 : Fin nI := ⟨0, hpos⟩
        have hsum : ∑ i : Fin nI, u i = (nI : ℝ) * u i0 := by
          have : ∀ i : Fin nI, u i = u i0 := fun i => hall i i0
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum0 : ∑ i : Fin nI, u i = 0 := hu
        rw [hsum] at hsum0
        have hnI_ne : (nI : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hui0 : u i0 = 0 := (mul_eq_zero.mp hsum0).resolve_left hnI_ne
        apply hune
        funext i
        rw [hall i i0, hui0]
        rfl
      rcases hab with ⟨a, b, hne⟩
      let S := Submodule.span ℝ (Set.range fun σ : Equiv.Perm (Fin nI) => permAct σ u)
      have hS_perm : ∀ σ : Equiv.Perm (Fin nI), ∀ w ∈ S, permAct σ w ∈ S := by
        intro σ w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨τ, rfl⟩
          have hcomp : permAct σ (permAct τ u) = permAct (σ * τ) u := by
            funext i
            change u (τ⁻¹ (σ⁻¹ i)) = u ((σ * τ)⁻¹ i)
            rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
          rw [hcomp]
          exact Submodule.subset_span ⟨σ * τ, rfl⟩
        | zero =>
          have : permAct σ (0 : Fin nI → ℝ) = 0 := by funext i; rfl
          rw [this]; exact S.zero_mem
        | add x y _ _ hx hy =>
          have : permAct σ (x + y) = permAct σ x + permAct σ y := by funext i; rfl
          rw [this]; exact S.add_mem hx hy
        | smul c x _ hx =>
          have : permAct σ (c • x) = c • permAct σ x := by funext i; rfl
          rw [this]; exact S.smul_mem c hx
      -- diffVec a b ∈ S because u - (a b) . u = (u a - u b) • diffVec a b
      have hdiff_ab : diffVec a b ∈ S := by
        have h1 : u ∈ S := by
          have : u = permAct 1 u := by funext i; rfl
          rw [this]; exact Submodule.subset_span ⟨1, rfl⟩
        have h2 : permAct (Equiv.swap a b) u ∈ S :=
          Submodule.subset_span ⟨Equiv.swap a b, rfl⟩
        have hsub : u - permAct (Equiv.swap a b) u ∈ S := S.sub_mem h1 h2
        rw [permAct_swap_sub] at hsub
        have hsc := S.smul_mem (u a - u b)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsc
      -- Every diffVec i j ∈ S by transitivity of S_{nI} on ordered pairs
      have hdiff_all : ∀ i j : Fin nI, diffVec i j ∈ S := by
        intro i j
        by_cases hij : i = j
        · subst hij
          have : diffVec i i = 0 := by funext k; simp [diffVec]
          rw [this]; exact S.zero_mem
        · have hab_ne : a ≠ b := fun h => hne (by rw [h])
          -- Construct permutation sending a -> i and b -> j
          let σ1 := Equiv.swap a i
          let b' := σ1 b
          have hb'_ne_i : b' ≠ i := by
            intro h
            have : σ1 b = σ1 a := by simp [b', h, σ1]
            exact hab_ne (σ1.injective this).symm
          let σ := Equiv.swap b' j * σ1
          have hσa : σ a = i := by
            simp only [σ, Equiv.Perm.mul_apply, σ1, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne hb'_ne_i.symm hij
          have hσb : σ b = j := by
            simp only [σ, Equiv.Perm.mul_apply, b', Equiv.swap_apply_left]
          have hmem := hS_perm σ (diffVec a b) hdiff_ab
          rwa [permAct_diffVec, hσa, hσb] at hmem
      intro w hw
      have hpos : 0 < nI := by omega
      rw [zeroSum_eq_sum_diffVec hpos w hw]
      exact S.sum_mem fun i _ => S.smul_mem (w i) (hdiff_all i ⟨0, hpos⟩)
  · -- (3a) Repaired Absolute Irreducibility: End_{S_{nI}}(V) = R * id
    intro nI hnI L hL_mem hL_eq
    let i0 : Fin nI := ⟨0, by omega⟩
    let i1 : Fin nI := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    -- Show L (diffVec i0 i1) = c • diffVec i0 i1
    have hL_d01 : ∃ c : ℝ, L (diffVec i0 i1) = c • diffVec i0 i1 := by
      let w := L (diffVec i0 i1)
      have hw_sum : ∑ k : Fin nI, w k = 0 := hL_mem _ (diffVec_mem_zeroSum i0 i1)
      -- Action of swap i0 i1 negates diffVec i0 i1, hence negates w
      have hswap_neg : permAct (Equiv.swap i0 i1) (diffVec i0 i1) = -diffVec i0 i1 := by
        rw [permAct_diffVec, Equiv.swap_apply_left, Equiv.swap_apply_right]
        funext k; simp [diffVec]
      have hw_neg : permAct (Equiv.swap i0 i1) w = -w := by
        calc
          permAct (Equiv.swap i0 i1) w = L (permAct (Equiv.swap i0 i1) (diffVec i0 i1)) :=
            (hL_eq _ _ (diffVec_mem_zeroSum i0 i1)).symm
          _ = L (-diffVec i0 i1) := by rw [hswap_neg]
          _ = -w := map_neg L _
      -- Hence w k = 0 for all k != i0, k != i1, and w i1 = -w i0!
      have hw_other : ∀ k : Fin nI, k ≠ i0 → k ≠ i1 → w k = 0 := by
        intro k hk0 hk1
        have hk := congrFun hw_neg k
        simp only [permAct, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          Pi.neg_apply] at hk
        linarith
      have hw_i1 : w i1 = -w i0 := by
        have h1 := congrFun hw_neg i1
        simp only [permAct, Equiv.symm_swap, Equiv.swap_apply_right, Pi.neg_apply] at h1
        linarith
      refine ⟨w i0, ?_⟩
      funext k
      change w k = w i0 * diffVec i0 i1 k
      simp only [diffVec]
      by_cases hk0 : k = i0
      · subst hk0; simp [hi01]
      · by_cases hk1 : k = i1
        · subst hk1; simp [hk0, hw_i1]
        · simp [hk0, hk1, hw_other k hk0 hk1]
    rcases hL_d01 with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    -- By equivariance and transitivity, L (diffVec a b) = c • diffVec a b for all a, b
    have hL_all : ∀ a b : Fin nI, L (diffVec a b) = c • diffVec a b := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have : diffVec a a = 0 := by funext k; simp [diffVec]
        rw [this, map_zero, smul_zero]
      · let σ1 := Equiv.swap i0 a
        let b' := σ1 i1
        have hb'_ne_a : b' ≠ a := by
          intro h
          have : σ1 i1 = σ1 i0 := by simp [b', h, σ1]
          exact hi01 (σ1.injective this).symm
        let σ := Equiv.swap b' b * σ1
        have hσ0 : σ i0 = a := by
          simp only [σ, Equiv.Perm.mul_apply, σ1, Equiv.swap_apply_left]
          exact Equiv.swap_apply_of_ne_of_ne hb'_ne_a.symm hab
        have hσ1 : σ i1 = b := by
          simp only [σ, Equiv.Perm.mul_apply, b', Equiv.swap_apply_left]
        have heq := hL_eq σ (diffVec i0 i1) (diffVec_mem_zeroSum i0 i1)
        rw [permAct_diffVec, hσ0, hσ1, hc] at heq
        rw [heq]
        have hsmul : permAct σ (c • diffVec i0 i1) = c • permAct σ (diffVec i0 i1) := by
          funext k; rfl
        rw [hsmul, permAct_diffVec, hσ0, hσ1]
    intro u hu
    rw [zeroSum_eq_sum_diffVec (by omega : 0 < nI) u hu, map_sum]
    simp_rw [map_smul, hL_all, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  · -- (3b) Transversality d(lambdaI)/dg > 0
    intro p hbI g
    constructor
    · unfold lambdaI
      have h1 : HasDerivAt (fun x : ℝ => x * p.α * p.μE / Real.sqrt (p.N : ℝ) * (1 - p.bI))
          (p.α * p.μE / Real.sqrt (p.N : ℝ) * (1 - p.bI)) g := by
        have h := (((hasDerivAt_id g).mul_const p.α).mul_const p.μE).div_const (Real.sqrt (p.N : ℝ))
        have h' := h.mul_const (1 - p.bI)
        exact h'.congr_deriv (by ring)
      have h2 := (hasDerivAt_const g (-1 : ℝ)).add h1
      exact h2.congr_deriv (by ring)
    · have h1mbI : 0 < 1 - p.bI := by linarith
      exact mul_pos (div_pos (mul_pos p.α_pos p.μE_pos) (network_sqrtN_pos p)) h1mbI
  · -- (4) Eq. (15) exact 1D fixed-point subspace & isotropy subgroup
    intro nI1 nI2 hnI1 hnI2
    have hnI1_pos : (0 : ℝ) < (nI1 : ℝ) := Nat.cast_pos.mpr hnI1
    have hnI2_pos : (0 : ℝ) < (nI2 : ℝ) := Nat.cast_pos.mpr hnI2
    have hnI2_ne : (nI2 : ℝ) ≠ 0 := ne_of_gt hnI2_pos
    have hgen_ne : eq15Generator nI1 nI2 ≠ 0 := by
      intro h0
      have hv := congrFun h0 ⟨0, by omega⟩
      simp [eq15Generator, hnI1] at hv
    -- Auxiliary: eq15Generator lies in fixInZeroSum (twoClusterSubgroup nI1 nI2)
    have hgen_mem : eq15Generator nI1 nI2 ∈ fixInZeroSum (twoClusterSubgroup nI1 nI2) := by
      constructor
      · change ∑ j : Fin (nI1 + nI2), (if j.val < nI1 then (1 : ℝ) else -((nI1 : ℝ) / (nI2 : ℝ))) = 0
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : (Finset.univ.filter (fun j : Fin (nI1 + nI2) => j.val < nI1)).card = nI1 :=
          card_filter_lt_add nI1 nI2
        have hc2 : (Finset.univ.filter (fun j : Fin (nI1 + nI2) => ¬ j.val < nI1)).card = nI2 :=
          card_filter_not_lt_add nI1 nI2
        rw [hc1, hc2]
        field_simp [hnI2_ne]
        ring
      · intro σ hσ
        funext i
        simp only [permAct, eq15Generator]
        have hinv : σ⁻¹ ∈ twoClusterSubgroup nI1 nI2 := (twoClusterSubgroup nI1 nI2).inv_mem hσ
        have hiff : (σ.symm i).val < nI1 ↔ i.val < nI1 := hinv i
        by_cases hi : i.val < nI1
        · simp [hi, hiff.mpr hi]
        · simp [hi, mt hiff.mp hi]
    refine ⟨hgen_ne, ?_, ?_⟩
    · apply le_antisymm
      · intro u ⟨hu_sum, hu_fix⟩
        rw [Submodule.mem_span_singleton]
        let i0 : Fin (nI1 + nI2) := ⟨0, by omega⟩
        let i1 : Fin (nI1 + nI2) := ⟨nI1, by omega⟩
        -- u is constant on {j < nI1} (equals u i0) and on {j >= nI1} (equals u i1)
        have hconst1 : ∀ j : Fin (nI1 + nI2), j.val < nI1 → u j = u i0 := by
          intro j hj
          have hsw : Equiv.swap j i0 ∈ twoClusterSubgroup nI1 nI2 := by
            intro k
            by_cases hkj : k = j
            · subst hkj; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hj, fun _ => hnI1⟩
            · by_cases hki0 : k = i0
              · subst hki0; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hnI1, fun _ => hj⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hkj hki0]
          have h := congrFun (hu_fix _ hsw) j
          simpa [permAct, Equiv.symm_swap, Equiv.swap_apply_left] using h.symm
        have hconst2 : ∀ j : Fin (nI1 + nI2), ¬ j.val < nI1 → u j = u i1 := by
          intro j hj
          have hsw : Equiv.swap j i1 ∈ twoClusterSubgroup nI1 nI2 := by
            intro k
            by_cases hkj : k = j
            · subst hkj; rw [Equiv.swap_apply_left]; exact ⟨fun h => absurd h (by simp [i1]), fun h => absurd h hj⟩
            · by_cases hki1 : k = i1
              · subst hki1; rw [Equiv.swap_apply_right]; exact ⟨fun h => absurd h hj, fun h => absurd h (by simp [i1])⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hkj hki1]
          have h := congrFun (hu_fix _ hsw) j
          simpa [permAct, Equiv.symm_swap, Equiv.swap_apply_left] using h.symm
        -- Sum condition gives nI1 * u i0 + nI2 * u i1 = 0 => u i1 = -(nI1/nI2) * u i0
        have hu_split : ∑ j : Fin (nI1 + nI2), u j = (nI1 : ℝ) * u i0 + (nI2 : ℝ) * u i1 := by
          have hrew : ∀ j : Fin (nI1 + nI2), u j = if j.val < nI1 then u i0 else u i1 := by
            intro j; by_cases hj : j.val < nI1
            · simp [hj, hconst1 j hj]
            · simp [hj, hconst2 j hj]
          rw [Finset.sum_congr rfl (fun j _ => hrew j), Finset.sum_ite, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          rw [card_filter_lt_add nI1 nI2, card_filter_not_lt_add nI1 nI2]
        have hui1 : u i1 = -((nI1 : ℝ) / (nI2 : ℝ)) * u i0 := by
          have h0 : (nI1 : ℝ) * u i0 + (nI2 : ℝ) * u i1 = 0 := by linarith
          field_simp [hnI2_ne]; linarith
        refine ⟨u i0, ?_⟩
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, eq15Generator]
        by_cases hj : j.val < nI1
        · simp [hj, hconst1 j hj]
        · simp [hj, hconst2 j hj, hui1]; ring
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hgen_mem
    · -- Exact isotropy subgroup property
      intro σ
      constructor
      · intro hfix i
        have hi := congrFun hfix (σ i)
        simp only [permAct, Equiv.symm_apply_apply, eq15Generator] at hi
        have hneq : (1 : ℝ) ≠ -((nI1 : ℝ) / (nI2 : ℝ)) := by
          have hpos : (0 : ℝ) < (nI1 : ℝ) / (nI2 : ℝ) := div_pos hnI1_pos hnI2_pos
          linarith
        by_cases h1 : (σ i).val < nI1 <;> by_cases h2 : i.val < nI1
        · simp [h1, h2]
        · simp [h1, h2] at hi; exact absurd hi.symm hneq
        · simp [h1, h2] at hi; exact absurd hi hneq
        · simp [h1, h2]
      · intro hσ
        exact hgen_mem.2 σ hσ
  · -- (5) General k-cluster fixed-point subspace ≃ₗ zeroSumSubspace k
    intro nI k P
    have hsz_pos : ∀ r : Fin k, (0 : ℝ) < (P.clusterSize r : ℝ) := fun r =>
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨P.rep r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.cls_rep r⟩⟩)
    have hsz_ne : ∀ r : Fin k, (P.clusterSize r : ℝ) ≠ 0 := fun r => ne_of_gt (hsz_pos r)
    -- Any u in fixInZeroSum (kClusterSubgroup P.cls) is constant on each cluster: u i = u (P.rep (P.cls i))
    have hconst : ∀ u ∈ fixInZeroSum (kClusterSubgroup P.cls),
        ∀ i : Fin nI, u i = u (P.rep (P.cls i)) := by
      intro u hu i
      let r := P.cls i
      have hsw : Equiv.swap i (P.rep r) ∈ kClusterSubgroup P.cls := by
        intro j
        by_cases h1 : j = i
        · subst h1; simp [Equiv.swap_apply_left, P.cls_rep, r]
        · by_cases h2 : j = P.rep r
          · subst h2; simp [Equiv.swap_apply_right, P.cls_rep, r]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h := congrFun (hu.2 _ hsw) i
      simpa [permAct, Equiv.symm_swap, Equiv.swap_apply_left] using h.symm
    -- Forward linear map: u ↦ (r ↦ clusterSize r * u (rep r))
    -- Inverse linear map: v ↦ (i ↦ v (cls i) / clusterSize (cls i))
    refine ⟨{
      toFun := fun u =>
        ⟨fun r => (P.clusterSize r : ℝ) * u.1 (P.rep r), by
          change ∑ r : Fin k, (P.clusterSize r : ℝ) * u.1 (P.rep r) = 0
          have hfib : ∑ i : Fin nI, u.1 i = ∑ r : Fin k, (P.clusterSize r : ℝ) * u.1 (P.rep r) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := P.cls) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin nI => P.cls i = r),
                u.1 i = u.1 (P.rep r) := by
              intro i hi
              rw [hconst u.1 u.2 i, (Finset.mem_filter.mp hi).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
            rfl
          rw [← hfib]
          exact u.2.1⟩
      map_add' := by intro u v; ext r; simp [mul_add]
      map_smul' := by intro c u; ext r; simp; ring
      invFun := fun v =>
        ⟨fun i => v.1 (P.cls i) / (P.clusterSize (P.cls i) : ℝ), by
          refine ⟨?_, ?_⟩
          · rw [← Finset.sum_fiberwise_of_maps_to (g := P.cls) (fun _ _ => Finset.mem_univ _)]
            have hfib : ∀ r : Fin k,
                ∑ i ∈ Finset.univ.filter (fun i : Fin nI => P.cls i = r),
                  v.1 (P.cls i) / (P.clusterSize (P.cls i) : ℝ) = v.1 r := by
              intro r
              have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin nI => P.cls i = r),
                  v.1 (P.cls i) / (P.clusterSize (P.cls i) : ℝ) =
                    v.1 r / (P.clusterSize r : ℝ) := by
                intro i hi; rw [(Finset.mem_filter.mp hi).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              change (P.clusterSize r : ℝ) * (v.1 r / (P.clusterSize r : ℝ)) = v.1 r
              field_simp [hsz_ne r]
            simp_rw [hfib]
            exact v.2
          · intro σ hσ
            funext i
            have hinv : σ⁻¹ ∈ kClusterSubgroup P.cls := (kClusterSubgroup P.cls).inv_mem hσ
            have hcls : P.cls (σ.symm i) = P.cls i := hinv i
            simp only [permAct, hcls]⟩
      left_inv := by
        intro u
        ext i
        dsimp
        rw [mul_div_cancel_left₀ _ (hsz_ne (P.cls i)), ← hconst u.1 u.2 i]
      right_inv := by
        intro v
        ext r
        dsimp
        rw [P.cls_rep r, mul_div_cancel₀ _ (hsz_ne r)] }⟩

/-! ### Theorem Suite 5: Excitatory Synchronization (Lemma 3), Reduced Models & Errata 4 & 6a-b -/

/-- Exact pairwise excitatory difference of the vector field `networkRHS` (Eqs. 17-18). -/
private lemma exc_pair_rhs_diff (p : EINetworkParams) (g : ℝ) (x : Fin p.N → ℝ)
    {i j : Fin p.N} (hi : p.isExc i) (hj : p.isExc j) :
    networkRHS p g x i - networkRHS p g x j =
      -(x i - x j) -
        ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
          Real.tanh (g * (x i - x j)) * (1 - Real.tanh (g * x i) * Real.tanh (g * x j)) := by
  unfold networkRHS
  have hsum_diff :
      (∑ k : Fin p.N, HMat p i k * Real.tanh (g * x k)) -
        (∑ k : Fin p.N, HMat p j k * Real.tanh (g * x k)) =
      -(1 - p.bE) * p.μE * (Real.tanh (g * x i) - Real.tanh (g * x j)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin p.N,
        HMat p i k * Real.tanh (g * x k) - HMat p j k * Real.tanh (g * x k) =
          (if k = i then (p.bE - 1) * p.μE * Real.tanh (g * x i) else 0) +
          (if k = j then -(p.bE - 1) * p.μE * Real.tanh (g * x j) else 0) := by
      intro k
      simp only [HMat, Matrix.of_apply]
      by_cases hki : k = i
      · subst hki
        by_cases hij : k = j
        · subst hij; simp [hi]; ring
        · have hji : j ≠ k := Ne.symm hij
          simp [hi, hij, hji]; ring
      · by_cases hkj : k = j
        · subst hkj
          have hik : i ≠ k := Ne.symm hki
          simp [hj, hki, hik]; ring
        · have hik : i ≠ k := Ne.symm hki
          have hjk : j ≠ k := Ne.symm hkj
          by_cases hk : p.isExc k <;> simp [hk, hki, hkj, hik, hjk]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have h1 :
      (-x i + 1 / Real.sqrt (p.N : ℝ) * ∑ k : Fin p.N, HMat p i k * Real.tanh (g * x k)) -
      (-x j + 1 / Real.sqrt (p.N : ℝ) * ∑ k : Fin p.N, HMat p j k * Real.tanh (g * x k)) =
      -(x i - x j) + 1 / Real.sqrt (p.N : ℝ) *
        ((∑ k : Fin p.N, HMat p i k * Real.tanh (g * x k)) -
          (∑ k : Fin p.N, HMat p j k * Real.tanh (g * x k))) := by ring
  rw [h1, hsum_diff, tanh_sub_identity (g * x i) (g * x j)]
  have hgx : g * x i - g * x j = g * (x i - x j) := by ring
  rw [hgx]
  ring

/-- **Theorem Suite 5 (Lemma 3, Eqs. 17-20, 23-25, `Equs`, `Equt` & Verbatim Errata 4 & 6a-b)**:
    1. **Exact pairwise excitatory ODE & Repaired Lyapunov Contraction (Eqs. 17-18, `Equs`)**:
       for any `g >= 0`, `excLyapunovDerivExact p g x1 x2 <= -2 * (x1 - x2)^2`.
       Along ANY differentiable solution `x : R -> R^N` of `x' = networkRHS p g x`, every pair
       of excitatory cells `i, j < nE` satisfies global exponential contraction
       `(x t i - x t j)^2 <= exp(-2 * t) * (x 0 i - x 0 j)^2` for all `t >= 0`, hence:
       - **Repaired Lemma 3 (Fixed points)**: every fixed point (`networkRHS p g x = 0`, `g >= 0`)
         has `x i = x j` for all `i, j < nE` (even at `bE = 1`!).
       - **Repaired Lemma 3 (`T`-periodic solutions)**: every `T`-periodic solution (`T > 0`,
         `g >= 0`) has `x t i = x t j` for all `t` and all `i, j < nE` (even at `bE = 1`!).
    2. **Verbatim Erratum 4 (`Equs` XML L3170-3188 & Lemma 3 / Example 1 implicit `g >= 0`)**:
       - **Part 4a**: the printed second line of `Equs` drops the factor of `2` on the coupling
         term, differing from the exact derivative by a strictly positive error whenever
         `bE < 1, g > 0, x1 != x2`.
       - **Part 4b**: equality in `excLyapunovDerivExact p g x1 x2 <= -2 * (x1 - x2)^2` holds
         **iff** `x1 = x2 ∨ bE = 1 ∨ g = 0` — explicitly refuting XML L3179-3188's claim
         *"with equality if and only if `x_1 = x_2`"* at `bE = 1` (and at `g = 0`)!
       - **Part 4c**: for negative coupling `g < -sqrt(N) / ((1 - bE) * muE)` with `bE < 1` and
         even `nE = 2 * m >= 2`, `0 < lambdaE p g` AND there exists an **asynchronous excitatory
         fixed point** `x` (`networkRHS p g x = 0`) with `x 0 != x m`, proving `g >= 0` is
         essential for both Lemma 3 and Example 1!
    3. **Exact Lifting Theorems for Reduced Models (Eqs. 19-20, 23-25) & Verbatim Errata 6a-b**:
       - Exact equivalence between `networkRHS p g` on E-synchronized states and Eqs. (19)-(20)
         when `bE = bI = 0` and balanced; when `bI != 0`, the inhibitory equation differs by
         `(bI * muI / sqrt N) * tanh(g * xI_i)` (Erratum 6b, XML L3251 omits `bI = 0`).
       - Exact equivalence between `networkRHS p g` on 3-cluster states `(xE, xI1, xI2)` and
         Eqs. (23)-(25) when `bE = bI = 0`, balanced, `nI = nI1 + nI2`, `beta = nI1 / nI2`, plus
         the exact integer lifting theorem (Sec. 4.2 line 568).
       - Exact discrepancy of printed `Equt` (Erratum 6a, XML L3711) when missing subscripts `x_I`
         take any value `xI_amb` distinct from `xI1` or `xI2`. -/
theorem solution_excitatory_synchronization_reduced_models_and_errata4_6 :
    -- (1) Repaired Lemma 3: exact Lyapunov inequality, Grönwall contraction, fixed points & T-periodic orbits
    (∀ (p : EINetworkParams) (g : ℝ), 0 ≤ g →
      (∀ x1 x2 : ℝ, excLyapunovDerivExact p g x1 x2 ≤ -2 * (x1 - x2) ^ 2) ∧
      (∀ x : Fin p.N → ℝ, networkRHS p g x = 0 →
        ∀ i j : Fin p.N, p.isExc i → p.isExc j → x i = x j) ∧
      (∀ (x : ℝ → Fin p.N → ℝ),
        (∀ t k, HasDerivAt (fun s => x s k) (networkRHS p g (x t) k) t) →
        ∀ i j : Fin p.N, p.isExc i → p.isExc j →
          (∀ t : ℝ, 0 ≤ t → (x t i - x t j) ^ 2 ≤ Real.exp (-2 * t) * (x 0 i - x 0 j) ^ 2) ∧
          (∀ T : ℝ, 0 < T → (∀ t, x (t + T) = x t) → ∀ t : ℝ, x t i = x t j))) ∧
    -- (2) Verbatim Erratum 4a, 4b, 4c
    ((∀ (p : EINetworkParams) (g x1 x2 : ℝ),
        excLyapunovDerivPrintedErr p g x1 x2 - excLyapunovDerivExact p g x1 x2 =
          ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
            (x1 - x2) * Real.tanh (g * (x1 - x2)) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) ∧
        (p.bE < 1 → 0 < g → x1 ≠ x2 →
          excLyapunovDerivExact p g x1 x2 < excLyapunovDerivPrintedErr p g x1 x2) ∧
        (0 ≤ g → (excLyapunovDerivExact p g x1 x2 = -2 * (x1 - x2) ^ 2 ↔
          x1 = x2 ∨ p.bE = 1 ∨ g = 0))) ∧
     (∀ (p : EINetworkParams) (m : ℕ) (g : ℝ),
        0 < m → p.nE = 2 * m → p.bE < 1 →
        g < -(Real.sqrt (p.N : ℝ)) / ((1 - p.bE) * p.μE) →
        0 < lambdaE p g ∧
        ∃ x : Fin p.N → ℝ, networkRHS p g x = 0 ∧
          ∃ i j : Fin p.N, p.isExc i ∧ p.isExc j ∧ x i ≠ x j)) ∧
    -- (3) Exact lifting of Eqs. (19)-(20) and Erratum 6b (bI != 0 gap)
    (∀ (p : EINetworkParams) (g xE : ℝ) (xI : Fin p.nI → ℝ),
      p.IsBalanced →
      let xFull : Fin p.N → ℝ := fun i =>
        if h : i.val < p.nE then xE
        else xI ⟨i.val - p.nE, by have := i.isLt; unfold EINetworkParams.N at this; omega⟩
      let red := reducedNPlus1RHS p.nI p.α p.μE g xE xI
      (p.bE = 0 → ∀ i : Fin p.N, p.isExc i → networkRHS p g xFull i = red.1) ∧
      (∀ j : Fin p.nI,
        networkRHS p g xFull ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩ =
          red.2 j + (p.bI * p.μI / Real.sqrt (p.N : ℝ)) * Real.tanh (g * xI j))) ∧
    -- (4) Exact lifting of Eqs. (23)-(25), integer lifting condition & Erratum 6a (`Equt`)
    ((∀ (p : EINetworkParams) (nI1 nI2 : ℕ) (g xE xI1 xI2 : ℝ),
        0 < nI1 → 0 < nI2 → p.nI = nI1 + nI2 → p.IsBalanced → p.bE = 0 → p.bI = 0 →
        let β : ℝ := (nI1 : ℝ) / (nI2 : ℝ)
        let xFull : Fin p.N → ℝ := fun i =>
          if i.val < p.nE then xE else if i.val < p.nE + nI1 then xI1 else xI2
        let red := reduced3ClusterRHS (p.N : ℝ) p.α β p.μE g xE xI1 xI2
        ∀ i : Fin p.N,
          networkRHS p g xFull i =
            if i.val < p.nE then red.1
            else if i.val < p.nE + nI1 then red.2.1
            else red.2.2) ∧
     (∀ (N nI nI2 : ℕ) (α β : ℝ),
        0 < N → 0 < nI → 0 < nI2 → 0 < α → 0 < β →
        (N : ℝ) / (α + 1) = (nI : ℝ) →
        (N : ℝ) / ((β + 1) * (α + 1)) = (nI2 : ℝ) →
        ∃ nE nI1 : ℕ, 0 < nE ∧ 0 < nI1 ∧ nE + nI1 + nI2 = N ∧
          (nE : ℝ) = (N : ℝ) * α / (α + 1) ∧
          (nI1 : ℝ) = (N : ℝ) * β / ((β + 1) * (α + 1))) ∧
     (∀ (nE nI1 nI2 N μE μI g xE xI1 xI2 xI_amb : ℝ),
        let exact3 := equtPrintedErr nE nI1 nI2 N μE μI g xE xI1 xI2 xI1
        let printed := equtPrintedErr nE nI1 nI2 N μE μI g xE xI1 xI2 xI_amb
        printed.2.1 - exact3.2.1 =
          (nI1 - 1) * (μI / Real.sqrt N) * (Real.tanh (g * xI_amb) - Real.tanh (g * xI1)) ∧
        printed.2.2 - (equtPrintedErr nE nI1 nI2 N μE μI g xE xI1 xI2 xI2).2.2 =
          -(xI_amb - xI2))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · -- (1) Repaired Lemma 3
    intro p g hg
    have hlyap : ∀ x1 x2 : ℝ, excLyapunovDerivExact p g x1 x2 ≤ -2 * (x1 - x2) ^ 2 := by
      intro x1 x2
      unfold excLyapunovDerivExact
      have hcoef : 0 ≤ 2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ) := by
        have h1 : 0 ≤ 1 - p.bE := by linarith [p.bE_le_one]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (le_of_lt p.μE_pos))
          (le_of_lt (network_sqrtN_pos p))
      have hmt : 0 ≤ (x1 - x2) * Real.tanh (g * (x1 - x2)) := mul_tanh_nonneg hg
      have h1mt : 0 < 1 - Real.tanh (g * x1) * Real.tanh (g * x2) := one_sub_tanh_mul_pos _ _
      have hterm : 0 ≤ 2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ) *
          (x1 - x2) * Real.tanh (g * (x1 - x2)) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) := by
        have h2 : 0 ≤ (2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
            ((x1 - x2) * Real.tanh (g * (x1 - x2))) := mul_nonneg hcoef hmt
        have h3 : 0 ≤ (2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
            ((x1 - x2) * Real.tanh (g * (x1 - x2))) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) :=
          mul_nonneg h2 (le_of_lt h1mt)
        linarith
      linarith
    refine ⟨hlyap, ?_, ?_⟩
    · -- Fixed points
      intro x hx i j hi hj
      have hdiff := exc_pair_rhs_diff p g x hi hj
      have hxi : networkRHS p g x i = 0 := congrFun hx i
      have hxj : networkRHS p g x j = 0 := congrFun hx j
      rw [hxi, hxj, sub_zero] at hdiff
      have hzero : excLyapunovDerivExact p g (x i) (x j) = 0 := by
        have : excLyapunovDerivExact p g (x i) (x j) =
            2 * (x i - x j) * (-(x i - x j) -
              ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
                Real.tanh (g * (x i - x j)) * (1 - Real.tanh (g * x i) * Real.tanh (g * x j))) := by
          unfold excLyapunovDerivExact; ring
        rw [this, ← hdiff, mul_zero]
      have hle := hlyap (x i) (x j)
      rw [hzero] at hle
      have hsq0 : (x i - x j) ^ 2 = 0 := by nlinarith [sq_nonneg (x i - x j)]
      linarith [sq_eq_zero_iff.mp hsq0]
    · -- Grönwall exponential contraction & T-periodic solutions
      intro x hode i j hi hj
      let φ : ℝ → ℝ := fun t => Real.exp (2 * t) * (x t i - x t j) ^ 2
      have hφ_deriv : ∀ t : ℝ,
          HasDerivAt φ (Real.exp (2 * t) *
            (2 * (x t i - x t j) ^ 2 + excLyapunovDerivExact p g (x t i) (x t j))) t := by
        intro t
        have he : HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
          have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
          exact h.congr_deriv (by simp [id]; ring)
        have hd : HasDerivAt (fun s => x s i - x s j)
            (networkRHS p g (x t) i - networkRHS p g (x t) j) t :=
          (hode t i).sub (hode t j)
        have hsq : HasDerivAt (fun s => (x s i - x s j) ^ 2)
            (2 * (x t i - x t j) * (networkRHS p g (x t) i - networkRHS p g (x t) j)) t := by
          have h := hd.pow 2
          exact h.congr_deriv (by ring)
        have hmul := he.mul hsq
        have hpair := exc_pair_rhs_diff p g (x t) hi hj
        exact hmul.congr_deriv (by
          rw [hpair]; unfold excLyapunovDerivExact; ring)
      have hφ_anti : Antitone φ := by
        apply antitone_of_deriv_nonpos
        · exact fun t => (hφ_deriv t).differentiableAt
        · intro t
          rw [(hφ_deriv t).deriv]
          have hle := hlyap (x t i) (x t j)
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
      have hdecay : ∀ t0 t : ℝ, t0 ≤ t →
          (x t i - x t j) ^ 2 ≤ Real.exp (-2 * (t - t0)) * (x t0 i - x t0 j) ^ 2 := by
        intro t0 t hle
        have h1 : φ t ≤ φ t0 := hφ_anti hle
        dsimp [φ] at h1
        have he_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
        have hdiv : (x t i - x t j) ^ 2 ≤
            Real.exp (2 * t0) / Real.exp (2 * t) * (x t0 i - x t0 j) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]
          linarith
        have hexp : Real.exp (2 * t0) / Real.exp (2 * t) = Real.exp (-2 * (t - t0)) := by
          rw [← Real.exp_sub]; congr 1; ring
        rwa [hexp] at hdiv
      constructor
      · intro t ht
        simpa using hdecay 0 t ht
      · intro T hT hper t
        have h1 := hdecay t (t + T) (by linarith)
        have hxt : x (t + T) i = x t i := congrFun (hper t) i
        have hxj : x (t + T) j = x t j := congrFun (hper t) j
        rw [hxt, hxj, add_sub_cancel_left] at h1
        have hexp_lt : Real.exp (-2 * T) < 1 := by
          rw [Real.exp_lt_one_iff]; linarith
        have hsq_nonneg : 0 ≤ (x t i - x t j) ^ 2 := sq_nonneg _
        have hsq0 : (x t i - x t j) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp hsq0]
  · -- (2a & 2b) Verbatim Erratum 4a & 4b
    intro p g x1 x2
    have hgap : excLyapunovDerivPrintedErr p g x1 x2 - excLyapunovDerivExact p g x1 x2 =
        ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
          (x1 - x2) * Real.tanh (g * (x1 - x2)) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) := by
      unfold excLyapunovDerivPrintedErr excLyapunovDerivExact; ring
    refine ⟨hgap, ?_, ?_⟩
    · intro hbE hg hne
      have hpos1 : 0 < (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ) :=
        div_pos (mul_pos (by linarith) p.μE_pos) (network_sqrtN_pos p)
      have hpos2 : 0 < (x1 - x2) * Real.tanh (g * (x1 - x2)) :=
        mul_tanh_pos hg (sub_ne_zero.mpr hne)
      have hpos3 : 0 < 1 - Real.tanh (g * x1) * Real.tanh (g * x2) := one_sub_tanh_mul_pos _ _
      have hprod : 0 < ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
          ((x1 - x2) * Real.tanh (g * (x1 - x2))) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) :=
        mul_pos (mul_pos hpos1 hpos2) hpos3
      linarith
    · intro hg
      unfold excLyapunovDerivExact
      constructor
      · intro heq
        have hprod0 :
            (2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
              ((x1 - x2) * Real.tanh (g * (x1 - x2))) *
              (1 - Real.tanh (g * x1) * Real.tanh (g * x2)) = 0 := by linarith
        have h3ne : 1 - Real.tanh (g * x1) * Real.tanh (g * x2) ≠ 0 :=
          ne_of_gt (one_sub_tanh_mul_pos _ _)
        have h12 := (mul_eq_zero.mp hprod0).resolve_right h3ne
        rcases mul_eq_zero.mp h12 with hc0 | hmt0
        · right; left
          have hμne : p.μE ≠ 0 := ne_of_gt p.μE_pos
          have hsqne : Real.sqrt (p.N : ℝ) ≠ 0 := ne_of_gt (network_sqrtN_pos p)
          have hnum : 2 * (1 - p.bE) * p.μE = 0 := (div_eq_zero_iff.mp hc0).resolve_right hsqne
          have h1mb : 1 - p.bE = 0 := by
            have := (mul_eq_zero.mp hnum).resolve_right hμne
            linarith
          linarith
        · rcases eq_or_ne x1 x2 with hxx | hne
          · left; exact hxx
          · rcases eq_or_lt_of_le hg with rfl | hgpos
            · right; right; rfl
            · exact absurd hmt0 (ne_of_gt (mul_tanh_pos hgpos (sub_ne_zero.mpr hne)))
      · rintro (rfl | hbE | rfl)
        · simp
        · rw [hbE]; ring
        · simp
  · -- (2c) Verbatim Erratum 4c: negative-g asynchronous excitatory fixed-point counterexample
    intro p m g hm hnE hbE hg
    have h1mbE : 0 < 1 - p.bE := by linarith
    have hsqN : 0 < Real.sqrt (p.N : ℝ) := network_sqrtN_pos p
    have hc_pos : 0 < (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ) :=
      div_pos (mul_pos h1mbE p.μE_pos) hsqN
    have hden_pos : 0 < (1 - p.bE) * p.μE := mul_pos h1mbE p.μE_pos
    have hng_gt : 1 < (-g) * ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) := by
      have hg' : Real.sqrt (p.N : ℝ) / ((1 - p.bE) * p.μE) < -g := by
        have := neg_lt_neg hg
        rw [neg_div, neg_neg] at this
        exact this
      have hmul := (div_lt_iff₀ hden_pos).mp hg'
      rw [mul_div_assoc', one_lt_div hsqN]
      linarith
    have hg_neg : g < 0 := by
      have hpos : 0 < Real.sqrt (p.N : ℝ) / ((1 - p.bE) * p.μE) := div_pos hsqN hden_pos
      have : -(Real.sqrt (p.N : ℝ)) / ((1 - p.bE) * p.μE) =
          -(Real.sqrt (p.N : ℝ) / ((1 - p.bE) * p.μE)) := neg_div _ _
      linarith
    have hlamE : 0 < lambdaE p g := by
      unfold lambdaE
      have heq : -1 - g * p.μE / Real.sqrt (p.N : ℝ) * (1 - p.bE) =
          (-g) * ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) - 1 := by ring
      linarith
    -- Construct asynchronous fixed point via IVT on f(s) = -s + K * tanh((-g) * s)
    let K : ℝ := (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)
    let f : ℝ → ℝ := fun s => -s + K * Real.tanh ((-g) * s)
    have hf_cont : Continuous f := by
      refine continuous_id.neg.add (continuous_const.mul ?_)
      have hteq : (fun s : ℝ => Real.tanh ((-g) * s)) =
          fun s => Real.sinh ((-g) * s) / Real.cosh ((-g) * s) := by
        funext s; exact Real.tanh_eq_sinh_div_cosh _
      rw [hteq]
      exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        (fun s => ne_of_gt (Real.cosh_pos _))
    -- Near 0+, f'(0) = -1 + K * (-g) > 0, so there exists s1 > 0 with f(s1) > 0
    have hf_deriv0 : HasDerivAt f (-1 + K * (-g)) 0 := by
      have ht : HasDerivAt (fun s : ℝ => Real.tanh ((-g) * s)) (-g) 0 := by
        have hteq : (fun s : ℝ => Real.tanh ((-g) * s)) =
            fun s => Real.sinh ((-g) * s) / Real.cosh ((-g) * s) := by
          funext s; exact Real.tanh_eq_sinh_div_cosh _
        rw [hteq]
        have hs : HasDerivAt (fun s : ℝ => Real.sinh ((-g) * s)) (Real.cosh ((-g) * 0) * (-g)) 0 := by
          have h := (Real.hasDerivAt_sinh ((-g) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-g))
          exact h.congr_deriv (by ring)
        have hc : HasDerivAt (fun s : ℝ => Real.cosh ((-g) * s)) (Real.sinh ((-g) * 0) * (-g)) 0 := by
          have h := (Real.hasDerivAt_cosh ((-g) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-g))
          exact h.congr_deriv (by ring)
        have hd := hs.div hc (ne_of_gt (Real.cosh_pos _))
        exact hd.congr_deriv (by simp)
      have hcomb := (hasDerivAt_id 0).neg.add (ht.const_mul K)
      exact hcomb.congr_deriv (by ring)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv_pos : 0 < -1 + K * (-g) := by dsimp [K]; linarith
    -- From slope -> -1 + K*(-g) > 0, pick small s1 > 0 with f(s1) > 0
    have hs1_ex : ∃ s1 : ℝ, 0 < s1 ∧ s1 < K + 1 ∧ 0 < f s1 := by
      have hlim := hf_deriv0.tendsto_slope_zero_right
      rw [Metric.tendsto_nhds] at hlim
      specialize hlim ((-1 + K * (-g)) / 2) (by linarith)
      rw [Filter.eventually_iff_exists_mem] at hlim
      rcases hlim with ⟨U, hU, hprop⟩
      rw [mem_nhdsGT_iff_exists_Ioo_subset] at hU
      rcases hU with ⟨δ, hδ, hsub⟩
      have hδ0 : 0 < δ := hδ
      let s1 := min (δ / 2) ((K + 1) / 2)
      have hs1_pos : 0 < s1 := lt_min (by linarith) (by positivity)
      have hs1_ltδ : s1 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs1_ltK : s1 < K + 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hdist := hprop s1 (hsub ⟨hs1_pos, hs1_ltδ⟩)
      rw [Real.dist_eq, smul_eq_mul, zero_add, hf0, sub_zero] at hdist
      have hslope_pos : 0 < s1⁻¹ * f s1 := by
        have := (abs_lt.mp hdist).1
        linarith
      have hfs1_pos : 0 < f s1 := by
        have hinv : 0 < s1⁻¹ := inv_pos.mpr hs1_pos
        nlinarith
      exact ⟨s1, hs1_pos, hs1_ltK, hfs1_pos⟩
    rcases hs1_ex with ⟨s1, hs1_pos, hs1_ltK, hfs1⟩
    -- At s2 = K + 1, f(s2) < 0 because tanh < 1
    have hfs2 : f (K + 1) < 0 := by
      dsimp [f]
      have ht : Real.tanh ((-g) * (K + 1)) < 1 := (abs_lt.mp (abs_tanh_lt_one _)).2
      nlinarith
    -- IVT gives xStar ∈ (s1, K + 1) with f(xStar) = 0
    have hivt : (0 : ℝ) ∈ Set.Ioo (f (K + 1)) (f s1) := ⟨hfs2, hfs1⟩
    obtain ⟨xStar, ⟨hxStar_gt, _⟩, hfx⟩ :=
      intermediate_value_Ioo' (le_of_lt hs1_ltK) hf_cont.continuousOn hivt
    have hxStar_pos : 0 < xStar := lt_trans hs1_pos hxStar_gt
    -- Define asynchronous state: +xStar on [0, m), -xStar on [m, 2m), 0 on I
    let x : Fin p.N → ℝ := fun i =>
      if i.val < m then xStar else if i.val < 2 * m then -xStar else 0
    have hE_sum : ∑ j : Fin p.N, (if p.isExc j then p.μE else p.μI) * Real.tanh (g * x j) = 0 := by
      have hterm : ∀ j : Fin p.N,
          (if p.isExc j then p.μE else p.μI) * Real.tanh (g * x j) =
            (if j.val < m then p.μE * Real.tanh (g * xStar) else 0) +
            (if m ≤ j.val ∧ j.val < 2 * m then -p.μE * Real.tanh (g * xStar) else 0) := by
        intro j
        by_cases h1 : j.val < m
        · have he : p.isExc j := by unfold EINetworkParams.isExc; omega
          have hnot : ¬ (m ≤ j.val ∧ j.val < 2 * m) := by omega
          simp [x, h1, he, hnot]
        · by_cases h2 : j.val < 2 * m
          · have he : p.isExc j := by unfold EINetworkParams.isExc; omega
            have hmid : m ≤ j.val ∧ j.val < 2 * m := by omega
            simp [x, h1, h2, he, hmid, mul_neg]
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter (fun j : Fin p.N => j.val < m)).card = m := by
        have hbij : (Finset.univ.filter (fun j : Fin p.N => j.val < m)).card =
            (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k _
            refine ⟨⟨k.val, by unfold EINetworkParams.N; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, by ext; rfl⟩
        simpa using hbij
      have hc2 : (Finset.univ.filter (fun j : Fin p.N => m ≤ j.val ∧ j.val < 2 * m)).card = m := by
        have hbij : (Finset.univ.filter (fun j : Fin p.N => m ≤ j.val ∧ j.val < 2 * m)).card =
            (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro j1 hj1 j2 hj2 h
            have h1 := (Finset.mem_filter.mp hj1).2
            have h2 := (Finset.mem_filter.mp hj2).2
            have hv : j1.val - m = j2.val - m := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨m + k.val, by unfold EINetworkParams.N; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
        simpa using hbij
      rw [hc1, hc2]; ring
    have hxeq : networkRHS p g x = 0 := by
      funext i
      simp only [networkRHS, Pi.zero_apply]
      have hrow : ∑ j : Fin p.N, HMat p i j * Real.tanh (g * x j) =
          (if p.isExc i then (p.bE - 1) * p.μE else (p.bI - 1) * p.μI) * Real.tanh (g * x i) := by
        have hsplit : ∀ j : Fin p.N,
            HMat p i j * Real.tanh (g * x j) =
              (if p.isExc j then p.μE else p.μI) * Real.tanh (g * x j) +
              (if j = i then
                (if p.isExc i then (p.bE - 1) * p.μE else (p.bI - 1) * p.μI) * Real.tanh (g * x i)
               else 0) := by
          intro j
          simp only [HMat, Matrix.of_apply]
          by_cases hji : j = i
          · subst hji; by_cases he : p.isExc j <;> simp [he] <;> ring
          · have hij : i ≠ j := Ne.symm hji
            by_cases he : p.isExc j <;> simp [hij, hji, he]
        simp_rw [hsplit, Finset.sum_add_distrib, hE_sum, zero_add, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hrow]
      have hfx' : -xStar + K * Real.tanh ((-g) * xStar) = 0 := hfx
      have hneg_t : Real.tanh (g * xStar) = -Real.tanh ((-g) * xStar) := by
        rw [← tanh_neg_eq]; congr 1; ring
      by_cases h1 : i.val < m
      · have he : p.isExc i := by unfold EINetworkParams.isExc; omega
        simp only [x, h1, he, ↓reduceIte, hneg_t]
        have hterm : 1 / Real.sqrt (p.N : ℝ) * ((p.bE - 1) * p.μE * -Real.tanh ((-g) * xStar)) =
            K * Real.tanh ((-g) * xStar) := by dsimp [K]; ring
        linarith
      · by_cases h2 : i.val < 2 * m
        · have he : p.isExc i := by unfold EINetworkParams.isExc; omega
          have hgx : g * (-xStar) = (-g) * xStar := by ring
          simp only [x, h1, h2, he, ↓reduceIte, hgx]
          have hterm : 1 / Real.sqrt (p.N : ℝ) * ((p.bE - 1) * p.μE * Real.tanh ((-g) * xStar)) =
              -(K * Real.tanh ((-g) * xStar)) := by dsimp [K]; ring
          linarith
        · simp [x, h1, h2]
    refine ⟨hlamE, x, hxeq,
      ⟨0, by unfold EINetworkParams.N; omega⟩,
      ⟨m, by unfold EINetworkParams.N; omega⟩,
      by unfold EINetworkParams.isExc; dsimp; omega,
      by unfold EINetworkParams.isExc; dsimp; omega, ?_⟩
    simp only [x, hm, lt_irrefl, ↓reduceIte, (by omega : m < 2 * m)]
    linarith
  · -- (3) Exact lifting of Eqs. (19)-(20) & Erratum 6b
    intro p g xE xI hbal xFull red
    unfold EINetworkParams.IsBalanced at hbal
    have hαp1_pos : 0 < p.α + 1 := by linarith [p.α_pos]
    have hαp1_ne : p.α + 1 ≠ 0 := ne_of_gt hαp1_pos
    have hN_eq : (p.N : ℝ) = (p.α + 1) * (p.nI : ℝ) := by
      unfold EINetworkParams.N; push_cast; linarith
    have hnE_eq : (p.N : ℝ) * p.α / (p.α + 1) = (p.nE : ℝ) := by
      rw [hN_eq]; field_simp [hαp1_ne]; linarith
    -- Helper: split full sum into E-sum and I-sum
    have hsum_split : ∀ (f : Fin p.N → ℝ),
        ∑ k : Fin p.N, f k =
          (∑ k ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE), f k) +
          (∑ j : Fin p.nI, f ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩) := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p.N => k.val < p.nE) f]
      congr 1
      refine Finset.sum_bij
        (fun k hk => ⟨k.val - p.nE, by
          have := (Finset.mem_filter.mp hk).2
          have hklt := k.isLt
          unfold EINetworkParams.N at hklt; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k1 hk1 k2 hk2 h
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        have hv : k1.val - p.nE = k2.val - p.nE := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; dsimp; omega⟩
      · intro k hk
        have h1 := (Finset.mem_filter.mp hk).2
        congr 1; ext; dsimp; omega
    constructor
    · -- E equation (Eq. 19)
      intro hbE i hi
      dsimp only [networkRHS, red, reducedNPlus1RHS]
      rw [← hN_eq, hnE_eq]
      have hxi : xFull i = xE := by simp [xFull, show i.val < p.nE from hi]
      rw [hxi, hsum_split]
      have hEpart :
          ∑ k ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE),
            HMat p i k * Real.tanh (g * xFull k) =
          ((p.nE : ℝ) - 1) * p.μE * Real.tanh (g * xE) := by
        have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE),
            HMat p i k * Real.tanh (g * xFull k) =
              p.μE * Real.tanh (g * xE) - (if k = i then p.μE * Real.tanh (g * xE) else 0) := by
          intro k hk
          have hke : k.val < p.nE := (Finset.mem_filter.mp hk).2
          simp only [HMat, Matrix.of_apply, EINetworkParams.isExc, hke, ↓reduceIte, xFull, hbE,
            zero_mul]
          by_cases hki : k = i
          · subst hki; simp
          · have hik : i ≠ k := Ne.symm hki; simp [hki, hik]
        have hcardE : (Finset.univ.filter (fun k : Fin p.N => k.val < p.nE)).card = p.nE :=
          card_filter_isExc p
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
          hcardE, nsmul_eq_mul, Finset.sum_ite_eq']
        have hmem : i ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        simp [hmem]; ring
      have hIpart :
          ∑ j : Fin p.nI,
            HMat p i ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩ *
              Real.tanh (g * xFull ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩) =
          -(∑ j : Fin p.nI, p.α * p.μE * Real.tanh (g * xI j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (p.nE + j.val < p.nE) := by omega
        have hne : i ≠ ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; unfold EINetworkParams.isExc at hi; omega
        simp only [HMat, Matrix.of_apply, EINetworkParams.isExc, hnot, hne, ↓reduceIte, ↓reduceDIte,
          xFull, EINetworkParams.μI]
        have hidx : (⟨p.nE + j.val - p.nE, by omega⟩ : Fin p.nI) = j := by ext; dsimp; omega
        rw [hidx]; ring
      rw [hEpart, hIpart]
      have hmul_sum :
          ∑ j : Fin p.nI, p.α * p.μE / Real.sqrt (p.N : ℝ) * Real.tanh (g * xI j) =
          1 / Real.sqrt (p.N : ℝ) * ∑ j : Fin p.nI, p.α * p.μE * Real.tanh (g * xI j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_sum]; ring
    · -- I equation (Eq. 20 + bI gap = Erratum 6b)
      intro j
      let idx : Fin p.N := ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩
      dsimp only [networkRHS, red, reducedNPlus1RHS]
      rw [← hN_eq, hnE_eq]
      have hnot_idx : ¬ (idx.val < p.nE) := by dsimp [idx]; omega
      have hxidx : xFull idx = xI j := by
        simp only [xFull, hnot_idx, ↓reduceDIte]
        congr 1; ext; dsimp [idx]; omega
      rw [hxidx, hsum_split]
      have hEpart :
          ∑ k ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE),
            HMat p idx k * Real.tanh (g * xFull k) =
          (p.nE : ℝ) * p.μE * Real.tanh (g * xE) := by
        have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin p.N => k.val < p.nE),
            HMat p idx k * Real.tanh (g * xFull k) = p.μE * Real.tanh (g * xE) := by
          intro k hk
          have hke : k.val < p.nE := (Finset.mem_filter.mp hk).2
          have hne : idx ≠ k := by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
          simp [HMat, Matrix.of_apply, EINetworkParams.isExc, hke, hne, xFull]
        have hcardE : (Finset.univ.filter (fun k : Fin p.N => k.val < p.nE)).card = p.nE :=
          card_filter_isExc p
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardE, nsmul_eq_mul]; ring
      have hIpart :
          ∑ k : Fin p.nI,
            HMat p idx ⟨p.nE + k.val, by unfold EINetworkParams.N; omega⟩ *
              Real.tanh (g * xFull ⟨p.nE + k.val, by unfold EINetworkParams.N; omega⟩) =
          p.bI * p.μI * Real.tanh (g * xI j) -
            ∑ k ∈ Finset.univ.erase j, p.α * p.μE * Real.tanh (g * xI k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hdiag :
            HMat p idx ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩ *
              Real.tanh (g * xFull ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩) =
            p.bI * p.μI * Real.tanh (g * xI j) := by
          have heq_idx : idx = ⟨p.nE + j.val, by unfold EINetworkParams.N; omega⟩ := rfl
          rw [← heq_idx, hxidx]
          simp [HMat, Matrix.of_apply, EINetworkParams.isExc, hnot_idx]
        rw [hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hnotk : ¬ (p.nE + k.val < p.nE) := by omega
        have hne : idx ≠ ⟨p.nE + k.val, by unfold EINetworkParams.N; omega⟩ := by
          intro h; apply hkj; ext; have := congrArg Fin.val h; dsimp [idx] at this; omega
        simp only [HMat, Matrix.of_apply, EINetworkParams.isExc, hnotk, hne, ↓reduceIte, ↓reduceDIte,
          xFull, EINetworkParams.μI]
        have hidx : (⟨p.nE + k.val - p.nE, by omega⟩ : Fin p.nI) = k := by ext; dsimp; omega
        rw [hidx]; ring
      rw [hEpart, hIpart]
      have hmul_sum :
          ∑ k ∈ Finset.univ.erase j, p.α * p.μE / Real.sqrt (p.N : ℝ) * Real.tanh (g * xI k) =
          1 / Real.sqrt (p.N : ℝ) * ∑ k ∈ Finset.univ.erase j, p.α * p.μE * Real.tanh (g * xI k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul_sum]; ring
  · -- (4a) Exact lifting of 3-cluster Eqs. (23)-(25)
    intro p nI1 nI2 g xE xI1 xI2 hnI1 hnI2 hnI hbal hbE hbI β xFull red i
    unfold EINetworkParams.IsBalanced at hbal
    have hαp1_ne : p.α + 1 ≠ 0 := ne_of_gt (by linarith [p.α_pos])
    have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hnI1) (Nat.cast_pos.mpr hnI2)
    have hβp1_ne : β + 1 ≠ 0 := ne_of_gt (by linarith)
    have hnI2_ne : (nI2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hnI2)
    have hN_eq : (p.N : ℝ) = (p.α + 1) * (p.nI : ℝ) := by
      unfold EINetworkParams.N; push_cast; linarith
    have hnI_eq : (p.nI : ℝ) = (nI1 : ℝ) + (nI2 : ℝ) := by exact_mod_cast hnI
    have hnE_f : (p.N : ℝ) * p.α / (p.α + 1) = (p.nE : ℝ) := by
      rw [hN_eq]; field_simp [hαp1_ne]; linarith
    have hnI1_f : (p.N : ℝ) * β / ((β + 1) * (p.α + 1)) = (nI1 : ℝ) := by
      rw [hN_eq]; dsimp [β]; field_simp [hαp1_ne, hβp1_ne, hnI2_ne]; linarith
    have hnI2_f : (p.N : ℝ) / ((β + 1) * (p.α + 1)) = (nI2 : ℝ) := by
      rw [hN_eq]; dsimp [β]; field_simp [hαp1_ne, hβp1_ne, hnI2_ne]; linarith
    -- Compute full sum of H_{i,j} * tanh(g * xFull j)
    have hcard_E : (Finset.univ.filter (fun j : Fin p.N => j.val < p.nE)).card = p.nE :=
      card_filter_lt_add p.nE p.nI
    have hcard_I1 : (Finset.univ.filter (fun j : Fin p.N => p.nE ≤ j.val ∧ j.val < p.nE + nI1)).card = nI1 := by
      have hbij : (Finset.univ.filter (fun j : Fin p.N => p.nE ≤ j.val ∧ j.val < p.nE + nI1)).card =
          (Finset.univ : Finset (Fin nI1)).card := by
        refine Finset.card_bij
          (fun j hj => ⟨j.val - p.nE, by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro j1 hj1 j2 hj2 h
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hv : j1.val - p.nE = j2.val - p.nE := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨p.nE + k.val, by unfold EINetworkParams.N; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
      simpa using hbij
    have hcard_I2 : (Finset.univ.filter (fun j : Fin p.N => p.nE + nI1 ≤ j.val)).card = nI2 := by
      have hbij : (Finset.univ.filter (fun j : Fin p.N => p.nE + nI1 ≤ j.val)).card =
          (Finset.univ : Finset (Fin nI2)).card := by
        refine Finset.card_bij
          (fun j hj => ⟨j.val - (p.nE + nI1), by
            have := (Finset.mem_filter.mp hj).2
            have hjlt := j.isLt
            unfold EINetworkParams.N at hjlt; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro j1 hj1 j2 hj2 h
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hv : j1.val - (p.nE + nI1) = j2.val - (p.nE + nI1) := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨p.nE + nI1 + k.val, by unfold EINetworkParams.N; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
      simpa using hbij
    have hsum_all :
        ∑ j : Fin p.N, (if p.isExc j then p.μE else p.μI) * Real.tanh (g * xFull j) =
          (p.nE : ℝ) * p.μE * Real.tanh (g * xE) -
          (nI1 : ℝ) * p.α * p.μE * Real.tanh (g * xI1) -
          (nI2 : ℝ) * p.α * p.μE * Real.tanh (g * xI2) := by
      have hterm : ∀ j : Fin p.N,
          (if p.isExc j then p.μE else p.μI) * Real.tanh (g * xFull j) =
            (if j.val < p.nE then p.μE * Real.tanh (g * xE) else 0) +
            (if p.nE ≤ j.val ∧ j.val < p.nE + nI1 then -(p.α * p.μE * Real.tanh (g * xI1)) else 0) +
            (if p.nE + nI1 ≤ j.val then -(p.α * p.μE * Real.tanh (g * xI2)) else 0) := by
        intro j
        by_cases h1 : j.val < p.nE
        · have h2 : ¬ (p.nE ≤ j.val ∧ j.val < p.nE + nI1) := by omega
          have h3 : ¬ (p.nE + nI1 ≤ j.val) := by omega
          simp [EINetworkParams.isExc, xFull, h1, h2, h3]
        · by_cases h2 : j.val < p.nE + nI1
          · have hmid : p.nE ≤ j.val ∧ j.val < p.nE + nI1 := by omega
            have h3 : ¬ (p.nE + nI1 ≤ j.val) := by omega
            simp [EINetworkParams.isExc, EINetworkParams.μI, xFull, h1, h2, hmid, h3]
          · have h3 : p.nE + nI1 ≤ j.val := by omega
            simp [EINetworkParams.isExc, EINetworkParams.μI, xFull, h1, h2, h3]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hcard_E, hcard_I1, hcard_I2]
      ring
    have hrow : ∑ j : Fin p.N, HMat p i j * Real.tanh (g * xFull j) =
        ((p.nE : ℝ) * p.μE * Real.tanh (g * xE) -
          (nI1 : ℝ) * p.α * p.μE * Real.tanh (g * xI1) -
          (nI2 : ℝ) * p.α * p.μE * Real.tanh (g * xI2)) -
        (if p.isExc i then p.μE else p.μI) * Real.tanh (g * xFull i) := by
      have hsplit : ∀ j : Fin p.N,
          HMat p i j * Real.tanh (g * xFull j) =
            (if p.isExc j then p.μE else p.μI) * Real.tanh (g * xFull j) -
            (if j = i then (if p.isExc i then p.μE else p.μI) * Real.tanh (g * xFull i) else 0) := by
        intro j
        simp only [HMat, Matrix.of_apply, hbE, hbI, zero_mul]
        by_cases hji : j = i
        · subst hji; by_cases he : p.isExc j <;> simp [he]
        · have hij : i ≠ j := Ne.symm hji
          by_cases he : p.isExc j <;> simp [hij, hji, he]
      simp_rw [hsplit, Finset.sum_sub_distrib, hsum_all, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [networkRHS, red, reduced3ClusterRHS]
    rw [hrow, hnE_f, hnI1_f, hnI2_f]
    by_cases h1 : i.val < p.nE
    · simp only [xFull, EINetworkParams.isExc, h1, ↓reduceIte]; ring
    · by_cases h2 : i.val < p.nE + nI1
      · simp only [xFull, EINetworkParams.isExc, EINetworkParams.μI, h1, h2, ↓reduceIte]; ring
      · simp only [xFull, EINetworkParams.isExc, EINetworkParams.μI, h1, h2, ↓reduceIte]; ring
  · -- (4b) Exact integer lifting condition (Sec. 4.2 line 568)
    intro N nI nI2 α β hN hnI hnI2 hα hβ h1 h2
    have hαp1 : 0 < α + 1 := by linarith
    have hβp1 : 0 < β + 1 := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hnI_lt_N : nI < N := by
      have hreal : (nI : ℝ) < (N : ℝ) := by
        rw [← h1]
        exact (div_lt_iff₀ hαp1).mpr (by nlinarith)
      exact_mod_cast hreal
    have hnI2_lt_nI : nI2 < nI := by
      have hreal : (nI2 : ℝ) < (nI : ℝ) := by
        rw [← h2, ← h1]
        rw [div_lt_div_iff₀ (mul_pos hβp1 hαp1) hαp1]
        have hmul : (N : ℝ) * (α + 1) < (N : ℝ) * ((β + 1) * (α + 1)) := by
          have : 0 < (N : ℝ) * (α + 1) := mul_pos hNpos hαp1
          nlinarith
        linarith
      exact_mod_cast hreal
    refine ⟨N - nI, nI - nI2, by omega, by omega, by omega, ?_, ?_⟩
    · have hsub : ((N - nI : ℕ) : ℝ) = (N : ℝ) - (nI : ℝ) := Nat.cast_sub (le_of_lt hnI_lt_N)
      rw [hsub, ← h1]
      field_simp [ne_of_gt hαp1]; ring
    · have hsub : ((nI - nI2 : ℕ) : ℝ) = (nI : ℝ) - (nI2 : ℝ) := Nat.cast_sub (le_of_lt hnI2_lt_nI)
      rw [hsub, ← h1, ← h2]
      field_simp [ne_of_gt hαp1, ne_of_gt hβp1]; ring
  · -- (4c) Verbatim Erratum 6a (`Equt` subscript error)
    intro nE nI1 nI2 N μE μI g xE xI1 xI2 xI_amb
    dsimp only [equtPrintedErr]
    constructor <;> ring

/-! ### Theorem Suite 6: Equal-Size `I_1/I_2` Branch Hopf, Secondary BP2 & `sqrt(N)` Scaling -/

private lemma exp_068_bounds :
    ((367 : ℝ) / 350) ^ 14 ≤ Real.exp ((17 : ℝ) / 25) ∧
    Real.exp ((17 : ℝ) / 25) ≤ ((350 : ℝ) / 333) ^ 14 := by
  have hpow : Real.exp ((17 : ℝ) / 25) = (Real.exp ((17 : ℝ) / 350)) ^ 14 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  constructor
  · rw [hpow]
    have h1 : (367 : ℝ) / 350 ≤ Real.exp ((17 : ℝ) / 350) := by
      have h := Real.add_one_le_exp ((17 : ℝ) / 350)
      linarith
    exact pow_le_pow_left₀ (by norm_num) h1 14
  · rw [hpow]
    have h1 : (333 : ℝ) / 350 ≤ Real.exp (-((17 : ℝ) / 350)) := by
      have h := Real.add_one_le_exp (-((17 : ℝ) / 350))
      linarith
    have h2 : Real.exp ((17 : ℝ) / 350) ≤ (350 : ℝ) / 333 := by
      have hmul : ((333 : ℝ) / 350) * Real.exp ((17 : ℝ) / 350) ≤ 1 := by
        calc
          ((333 : ℝ) / 350) * Real.exp ((17 : ℝ) / 350)
              ≤ Real.exp (-((17 : ℝ) / 350)) * Real.exp ((17 : ℝ) / 350) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-((17 : ℝ) / 350) + (17 : ℝ) / 350) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      linarith
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 14

private lemma exp_2_bounds :
    ((5 : ℝ) / 4) ^ 8 ≤ Real.exp 2 ∧ Real.exp 2 ≤ ((4 : ℝ) / 3) ^ 8 := by
  have hpow : Real.exp (2 : ℝ) = (Real.exp ((1 : ℝ) / 4)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  constructor
  · rw [hpow]
    have h1 : (5 : ℝ) / 4 ≤ Real.exp ((1 : ℝ) / 4) := by
      have h := Real.add_one_le_exp ((1 : ℝ) / 4); linarith
    exact pow_le_pow_left₀ (by norm_num) h1 8
  · rw [hpow]
    have h1 : (3 : ℝ) / 4 ≤ Real.exp (-((1 : ℝ) / 4)) := by
      have h := Real.add_one_le_exp (-((1 : ℝ) / 4)); linarith
    have h2 : Real.exp ((1 : ℝ) / 4) ≤ (4 : ℝ) / 3 := by
      have hmul : ((3 : ℝ) / 4) * Real.exp ((1 : ℝ) / 4) ≤ 1 := by
        calc
          ((3 : ℝ) / 4) * Real.exp ((1 : ℝ) / 4)
              ≤ Real.exp (-((1 : ℝ) / 4)) * Real.exp ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 8

private lemma exp_2_5_lower : ((21 : ℝ) / 16) ^ 8 ≤ Real.exp ((5 : ℝ) / 2) := by
  have hpow : Real.exp ((5 : ℝ) / 2) = (Real.exp ((5 : ℝ) / 16)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 : (21 : ℝ) / 16 ≤ Real.exp ((5 : ℝ) / 16) := by
    have h := Real.add_one_le_exp ((5 : ℝ) / 16); linarith
  exact pow_le_pow_left₀ (by norm_num) h1 8

private lemma cosh_068_cubed_lt_two : Real.cosh ((17 : ℝ) / 25) ^ 3 < 2 := by
  have ⟨_, hhi⟩ := exp_068_bounds
  have hexp_ge1 : 1 ≤ Real.exp ((17 : ℝ) / 25) := Real.one_le_exp (by norm_num)
  have hB_pos : (0 : ℝ) < ((350 : ℝ) / 333) ^ 14 := by positivity
  have hcosh_le : Real.cosh ((17 : ℝ) / 25) ≤ (((350 : ℝ) / 333) ^ 14 + (((350 : ℝ) / 333) ^ 14)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hdiff : 0 ≤ (((350 : ℝ) / 333) ^ 14 - Real.exp ((17 : ℝ) / 25)) *
        (1 - (Real.exp ((17 : ℝ) / 25) * ((350 : ℝ) / 333) ^ 14)⁻¹) := by
      apply mul_nonneg (by linarith)
      have hprod : 1 ≤ Real.exp ((17 : ℝ) / 25) * ((350 : ℝ) / 333) ^ 14 := by nlinarith
      have hinv : (Real.exp ((17 : ℝ) / 25) * ((350 : ℝ) / 333) ^ 14)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hprod
      linarith
    have hid : (((350 : ℝ) / 333) ^ 14 + (((350 : ℝ) / 333) ^ 14)⁻¹) -
        (Real.exp ((17 : ℝ) / 25) + (Real.exp ((17 : ℝ) / 25))⁻¹) =
        (((350 : ℝ) / 333) ^ 14 - Real.exp ((17 : ℝ) / 25)) *
          (1 - (Real.exp ((17 : ℝ) / 25) * ((350 : ℝ) / 333) ^ 14)⁻¹) := by
      have hene : Real.exp ((17 : ℝ) / 25) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hBne : ((350 : ℝ) / 333) ^ 14 ≠ 0 := ne_of_gt hB_pos
      field_simp [hene, hBne]; ring
    linarith
  have hnum : ((((350 : ℝ) / 333) ^ 14 + (((350 : ℝ) / 333) ^ 14)⁻¹) / 2) ^ 3 < 2 := by norm_num
  have hpow3 : Real.cosh ((17 : ℝ) / 25) ^ 3 ≤
      ((((350 : ℝ) / 333) ^ 14 + (((350 : ℝ) / 333) ^ 14)⁻¹) / 2) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) hcosh_le 3
  linarith

private lemma equalBranchTr_at_068_pos {nI : ℝ} (hnI : 4 ≤ nI) :
    0 < equalBranchTr nI 4 ((17 : ℝ) / 25) := by
  have ⟨hlo, hhi⟩ := exp_068_bounds
  have hexp_pos : 0 < Real.exp ((17 : ℝ) / 25) := Real.exp_pos _
  -- tanh(u) = (e^{2u} - 1)/(e^{2u} + 1) = 1 - 2/(e^{2u} + 1) is increasing in e^u
  have htanh_ge : (((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1) ≤
      Real.tanh ((17 : ℝ) / 25) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hene : Real.exp ((17 : ℝ) / 25) ≠ 0 := ne_of_gt hexp_pos
    have hsq : ((367 : ℝ) / 350) ^ 28 ≤ Real.exp ((17 : ℝ) / 25) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlo 2
      simpa [← pow_mul] using this
    have hrew : ((Real.exp ((17 : ℝ) / 25) - (Real.exp ((17 : ℝ) / 25))⁻¹) / 2) /
        ((Real.exp ((17 : ℝ) / 25) + (Real.exp ((17 : ℝ) / 25))⁻¹) / 2) =
        (Real.exp ((17 : ℝ) / 25) ^ 2 - 1) / (Real.exp ((17 : ℝ) / 25) ^ 2 + 1) := by
      field_simp [hene]
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htanh_lo_pos : (0 : ℝ) < (((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1) := by
    norm_num
  have htanh_pos : 0 < Real.tanh ((17 : ℝ) / 25) := lt_of_lt_of_le htanh_lo_pos htanh_ge
  -- sinh(2u) = (e^{2u} - e^{-2u})/2 <= (hi^2 - hi^{-2})/2
  have hsinh2_le : Real.sinh (2 * ((17 : ℝ) / 25)) ≤
      (((350 : ℝ) / 333) ^ 28 - (((350 : ℝ) / 333) ^ 28)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
    have h2 : Real.exp (2 * ((17 : ℝ) / 25)) = Real.exp ((17 : ℝ) / 25) ^ 2 := by
      have : 2 * ((17 : ℝ) / 25) = (2 : ℕ) * ((17 : ℝ) / 25) := by norm_num
      rw [this, Real.exp_nat_mul]
    rw [h2]
    have hsq : Real.exp ((17 : ℝ) / 25) ^ 2 ≤ ((350 : ℝ) / 333) ^ 28 := by
      have := pow_le_pow_left₀ (le_of_lt hexp_pos) hhi 2
      simpa [← pow_mul] using this
    have hinv : (((350 : ℝ) / 333) ^ 28)⁻¹ ≤ (Real.exp ((17 : ℝ) / 25) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hexp_pos) hsq
    linarith
  have hsinh2_pos : 0 < Real.sinh (2 * ((17 : ℝ) / 25)) := Real.sinh_pos_iff.mpr (by norm_num)
  have hr_ge : (2 * ((17 : ℝ) / 25)) / ((((350 : ℝ) / 333) ^ 28 - (((350 : ℝ) / 333) ^ 28)⁻¹) / 2) ≤
      (2 * ((17 : ℝ) / 25)) / Real.sinh (2 * ((17 : ℝ) / 25)) :=
    div_le_div_of_nonneg_left (by norm_num) hsinh2_pos hsinh2_le
  have hq_le : ((17 : ℝ) / 25) / (4 * Real.tanh ((17 : ℝ) / 25)) ≤
      ((17 : ℝ) / 25) / (4 * ((((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hfirst : 4 * ((17 : ℝ) / 25) * ((((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1)) ≤
      nI * ((17 : ℝ) / 25) * Real.tanh ((17 : ℝ) / 25) := by
    nlinarith
  have hnum : (0 : ℝ) <
      4 * ((17 : ℝ) / 25) * ((((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1)) +
      (2 * ((17 : ℝ) / 25)) / ((((350 : ℝ) / 333) ^ 28 - (((350 : ℝ) / 333) ^ 28)⁻¹) / 2) -
      ((17 : ℝ) / 25) / (4 * ((((367 : ℝ) / 350) ^ 28 - 1) / (((367 : ℝ) / 350) ^ 28 + 1))) - 2 := by
    norm_num
  unfold equalBranchTr
  linarith

private lemma equalBranchDet_at_2_neg {nI : ℝ} (hnI : 4 ≤ nI) :
    equalBranchDet nI 4 2 < 0 := by
  have ⟨hlo, hhi⟩ := exp_2_bounds
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos _
  have hsq_lo : ((5 : ℝ) / 4) ^ 16 ≤ Real.exp 2 ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hlo 2
    simpa [← pow_mul] using this
  have hsq_hi : Real.exp 2 ^ 2 ≤ ((4 : ℝ) / 3) ^ 16 := by
    have := pow_le_pow_left₀ (le_of_lt hexp_pos) hhi 2
    simpa [← pow_mul] using this
  have htanh_eq : Real.tanh 2 = (Real.exp 2 ^ 2 - 1) / (Real.exp 2 ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [ne_of_gt hexp_pos]
  have ht_lo : (((5 : ℝ) / 4) ^ 16 - 1) / (((5 : ℝ) / 4) ^ 16 + 1) ≤ Real.tanh 2 := by
    rw [htanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ht_hi : Real.tanh 2 ≤ (((4 : ℝ) / 3) ^ 16 - 1) / (((4 : ℝ) / 3) ^ 16 + 1) := by
    rw [htanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcosh_lo : (((5 : ℝ) / 4) ^ 8 + (((4 : ℝ) / 3) ^ 8)⁻¹) / 2 ≤ Real.cosh 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv : (((4 : ℝ) / 3) ^ 8)⁻¹ ≤ (Real.exp 2)⁻¹ := inv_anti₀ hexp_pos hhi
    linarith
  set c := (2 : ℝ) / (4 * Real.tanh 2)
  set s := (1 : ℝ) / Real.cosh 2 ^ 2
  have ht_pos : 0 < Real.tanh 2 := lt_of_lt_of_le (by norm_num) ht_lo
  have hc_hi : c ≤ (2 : ℝ) / (4 * ((((5 : ℝ) / 4) ^ 16 - 1) / (((5 : ℝ) / 4) ^ 16 + 1))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hc_lo : (2 : ℝ) / (4 * ((((4 : ℝ) / 3) ^ 16 - 1) / (((4 : ℝ) / 3) ^ 16 + 1))) ≤ c :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hs_hi : s ≤ 1 / ((((5 : ℝ) / 4) ^ 8 + (((4 : ℝ) / 3) ^ 8)⁻¹) / 2) ^ 2 := by
    dsimp [s]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) hcosh_lo 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  -- Linear form: equalBranchDet nI 4 2 = 4 * nI * (5 * c^2 * s + c * (s - 1)) + (1 + c - 4*c*s - 4*c^2*s)
  have hlin : equalBranchDet nI 4 2 =
      (4 * nI) * (5 * c ^ 2 * s + c * (s - 1)) + (1 + c - 4 * c * s - 4 * c ^ 2 * s) := by
    unfold equalBranchDet; dsimp [c, s]; ring
  rw [hlin]
  set cHi := (2 : ℝ) / (4 * ((((5 : ℝ) / 4) ^ 16 - 1) / (((5 : ℝ) / 4) ^ 16 + 1)))
  set cLo := (2 : ℝ) / (4 * ((((4 : ℝ) / 3) ^ 16 - 1) / (((4 : ℝ) / 3) ^ 16 + 1)))
  set sHi := (1 : ℝ) / ((((5 : ℝ) / 4) ^ 8 + (((4 : ℝ) / 3) ^ 8)⁻¹) / 2) ^ 2
  have hslope_bound : 5 * c ^ 2 * s + c * (s - 1) ≤ 5 * cHi ^ 2 * sHi + cLo * (sHi - 1) := by
    have h1 : c ^ 2 ≤ cHi ^ 2 := pow_le_pow_left₀ (le_of_lt hc_pos) hc_hi 2
    have h2 : 5 * c ^ 2 * s ≤ 5 * cHi ^ 2 * sHi := by
      have : 5 * c ^ 2 * s ≤ 5 * cHi ^ 2 * s := by nlinarith
      have : 5 * cHi ^ 2 * s ≤ 5 * cHi ^ 2 * sHi := by nlinarith
      linarith
    have hsHi_lt1 : sHi < 1 := by dsimp [sHi]; norm_num
    have h3 : c * (s - 1) ≤ cLo * (sHi - 1) := by nlinarith
    linarith
  have hslope_neg : 5 * cHi ^ 2 * sHi + cLo * (sHi - 1) < -((1 : ℝ) / 4) := by
    dsimp [cHi, cLo, sHi]; norm_num
  have hconst_le : 1 + c - 4 * c * s - 4 * c ^ 2 * s ≤ 1 + cHi := by nlinarith
  have hcHi_lt : cHi < 1 := by dsimp [cHi]; norm_num
  have hmul_le : (4 * nI) * (5 * c ^ 2 * s + c * (s - 1)) ≤ 16 * (-((1 : ℝ) / 4)) := by
    have h16 : (16 : ℝ) ≤ 4 * nI := by linarith
    have hsl : 5 * c ^ 2 * s + c * (s - 1) ≤ -((1 : ℝ) / 4) := le_of_lt (lt_of_le_of_lt hslope_bound hslope_neg)
    nlinarith
  linarith

/-- Helper: strict positivity of `equalBranchDet` whenever `equalBranchTr nI α u = 0` and
    `u ∈ (0, 17/25]` (via `cosh(u)^3 < 2`). -/
private lemma equalBranchDet_pos_of_tr_zero {nI α u : ℝ} (hnI : 0 < nI) (hα : 0 < α)
    (hu_pos : 0 < u) (hu_le : u ≤ (17 : ℝ) / 25) (htr : equalBranchTr nI α u = 0) :
    0 < equalBranchDet nI α u := by
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have ht_pos : 0 < Real.tanh u := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos hch_pos
  have hsh2_eq : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
    rw [two_mul, Real.sinh_add]; ring
  -- Exact identity when tr = 0:
  -- equalBranchDet nI α u = (u / sinh u)^2 * nI^2 - (1 + (nI - 1) * u / (sinh u * cosh u))^2
  have hdet_id : equalBranchDet nI α u =
      (u / Real.sinh u) ^ 2 * nI ^ 2 -
        (1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u))) ^ 2 := by
    unfold equalBranchTr at htr
    unfold equalBranchDet
    set c := u / (α * Real.tanh u)
    set s := 1 / Real.cosh u ^ 2
    have htr_AD : (c * (α * nI - 1) - 1) + (α * c * s - c * (α * nI) * s - 1) = 0 := by
      have h1 : c * (α * nI - 1) - 1 + (α * c * s - c * (α * nI) * s - 1) =
          nI * u * Real.tanh u + (2 * u) / Real.sinh (2 * u) - u / (α * Real.tanh u) - 2 := by
        dsimp [c, s]
        rw [hsh2_eq, Real.tanh_eq_sinh_div_cosh]
        have hch2 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
        field_simp [ne_of_gt hα, ne_of_gt hsh_pos, ne_of_gt hch_pos]
        have hcs : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by linarith [hch2]
        rw [hcs]; ring
      rw [h1]; exact htr
    have hA_eq : c * (α * nI - 1) - 1 = -(α * c * s - c * (α * nI) * s - 1) := by linarith
    change (c * (α * nI - 1) - 1) * (α * c * s - c * (α * nI) * s - 1) + (c * (α * nI)) ^ 2 * s = _
    rw [hA_eq]
    have hcs_eq : α * c * s = u / (Real.sinh u * Real.cosh u) := by
      dsimp [c, s]; rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [ne_of_gt hα, ne_of_gt hsh_pos, ne_of_gt hch_pos]
    have hc2s_eq : (c * (α * nI)) ^ 2 * s = (u / Real.sinh u) ^ 2 * nI ^ 2 := by
      dsimp [c, s]; rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [ne_of_gt hα, ne_of_gt hsh_pos, ne_of_gt hch_pos]
    have hD_eq : -(α * c * s - c * (α * nI) * s - 1) =
        1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u)) := by
      have : -(α * c * s - c * (α * nI) * s - 1) = 1 + (nI - 1) * (α * c * s) := by ring
      rw [this, hcs_eq]
    have hsqD : -(α * c * s - c * (α * nI) * s - 1) * (α * c * s - c * (α * nI) * s - 1) =
        -(1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u))) ^ 2 := by
      rw [← hD_eq]; ring
    rw [hsqD, hc2s_eq]; ring
  rw [hdet_id]
  -- Reduce to (u / sinh u) * nI > 1 + (nI - 1) * u / (sinh u * cosh u)
  -- <-> nI * u * (cosh u - 1) > sinh u * cosh u - u
  have h1_lt : 1 < nI * u * Real.tanh u := by
    unfold equalBranchTr at htr
    have hr_lt : (2 * u) / Real.sinh (2 * u) < 1 := two_mul_div_sinh_two_lt_one hu_pos
    have hq_pos : 0 < u / (α * Real.tanh u) := div_pos hu_pos (mul_pos hα ht_pos)
    linarith
  have hcosh_le_068 : Real.cosh u ≤ Real.cosh ((17 : ℝ) / 25) := by
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
        (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(Real.hasDerivAt_cosh x).deriv]
          exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa using hx)))
    exact hmono (le_of_lt hu_pos) (by norm_num) hu_le
  have hcosh3_lt2 : Real.cosh u ^ 3 < 2 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (le_of_lt hch_pos) hcosh_le_068 3) cosh_068_cubed_lt_two
  -- Prove u * sinh u > cosh^2 u * (cosh u - 1)
  have hkey : Real.cosh u ^ 2 * (Real.cosh u - 1) < u * Real.sinh u := by
    have hsh_ge : u < Real.sinh u := sinh_gt_self hu_pos
    have hch_sub : Real.cosh u - 1 ≤ (u ^ 2 / 2) * Real.cosh u :=
      cosh_sub_one_le_half_sq_cosh (le_of_lt hu_pos)
    have h1 : Real.cosh u ^ 2 * (Real.cosh u - 1) ≤ (u ^ 2 / 2) * Real.cosh u ^ 3 := by
      nlinarith [sq_nonneg (Real.cosh u)]
    have h2 : (u ^ 2 / 2) * Real.cosh u ^ 3 < u ^ 2 := by nlinarith [sq_pos_of_pos hu_pos]
    have h3 : u ^ 2 < u * Real.sinh u := by nlinarith
    linarith
  -- From hkey + cosh^2 - sinh^2 = 1: (sinh u * cosh u - u) * sinh u < cosh u * (cosh u - 1)
  have hkey2 : (Real.sinh u * Real.cosh u - u) * Real.sinh u < Real.cosh u * (Real.cosh u - 1) := by
    have hcsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    nlinarith [hkey, hcsq]
  -- Multiply h1_lt: nI * u * (sinh u / cosh u) > 1 => nI * u * sinh u > cosh u
  have h1_lt' : Real.cosh u < nI * u * Real.sinh u := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc] at h1_lt
    exact (one_lt_div hch_pos).mp h1_lt
  have hch_gt1 : 1 < Real.cosh u := by
    have hcsq := Real.cosh_sq_sub_sinh_sq u
    nlinarith [sq_pos_of_pos hsh_pos]
  have hcore : Real.sinh u * Real.cosh u - u < nI * u * (Real.cosh u - 1) := by
    have hmul1 : Real.cosh u * (Real.cosh u - 1) < (nI * u * Real.sinh u) * (Real.cosh u - 1) :=
      mul_lt_mul_of_pos_right h1_lt' (by linarith)
    have hmul2 : (Real.sinh u * Real.cosh u - u) * Real.sinh u <
        (nI * u * (Real.cosh u - 1)) * Real.sinh u := by linarith
    exact lt_of_mul_lt_mul_right hmul2 (le_of_lt hsh_pos)
  -- Convert hcore into (1 + (nI - 1)*u/(sinh u * cosh u)) < (u / sinh u) * nI
  have hsc_pos : 0 < Real.sinh u * Real.cosh u := mul_pos hsh_pos hch_pos
  have hrad_lt : 1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u)) < (u / Real.sinh u) * nI := by
    have h1 : (1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u))) * (Real.sinh u * Real.cosh u) =
        Real.sinh u * Real.cosh u + (nI - 1) * u := by
      field_simp [ne_of_gt hsh_pos, ne_of_gt hch_pos]
    have h2 : ((u / Real.sinh u) * nI) * (Real.sinh u * Real.cosh u) = nI * u * Real.cosh u := by
      field_simp [ne_of_gt hsh_pos]
    have hlt_prod :
        (1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u))) * (Real.sinh u * Real.cosh u) <
        ((u / Real.sinh u) * nI) * (Real.sinh u * Real.cosh u) := by
      rw [h1, h2]; linarith
    exact lt_of_mul_lt_mul_right hlt_prod (le_of_lt hsc_pos)
  have hrad_nonneg : 0 < 1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u)) := by
    have hr_lt1 : u / (Real.sinh u * Real.cosh u) < 1 := by
      have h := two_mul_div_sinh_two_lt_one hu_pos
      rw [hsh2_eq] at h
      have heq : (2 * u) / (2 * Real.sinh u * Real.cosh u) = u / (Real.sinh u * Real.cosh u) := by
        field_simp [ne_of_gt hsh_pos, ne_of_gt hch_pos]
      rwa [heq] at h
    have hr_pos : 0 < u / (Real.sinh u * Real.cosh u) := div_pos hu_pos hsc_pos
    nlinarith
  have hsq_lt : (1 + (nI - 1) * (u / (Real.sinh u * Real.cosh u))) ^ 2 < ((u / Real.sinh u) * nI) ^ 2 := by
    nlinarith
  rw [mul_pow] at hsq_lt
  linarith

private lemma equalBranchCouplingRatio_strictMono :
    StrictMonoOn equalBranchCouplingRatio (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · have hrew : Set.EqOn equalBranchCouplingRatio (fun u => u * Real.cosh u / Real.sinh u) (Set.Ioi 0) := by
      intro u _
      unfold equalBranchCouplingRatio
      rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
    refine ContinuousOn.congr ?_ hrew
    exact (continuous_id.mul Real.continuous_cosh).continuousOn.div
      Real.continuous_sinh.continuousOn
      (fun u hu => ne_of_gt (Real.sinh_pos_iff.mpr hu))
  · intro u hu
    have hu_pos : 0 < u := by simpa [interior_Ioi] using hu
    have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
    have hd : HasDerivAt equalBranchCouplingRatio
        ((Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2) u := by
      have hloc : equalBranchCouplingRatio =ᶠ[nhds u] fun x => x * Real.cosh x / Real.sinh x := by
        filter_upwards with x
        unfold equalBranchCouplingRatio
        rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
      have hnum : HasDerivAt (fun x => x * Real.cosh x) (Real.cosh u + u * Real.sinh u) u := by
        have h := (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
        exact h.congr_deriv (by simp [id])
      have hdiv := hnum.div (Real.hasDerivAt_sinh u) (ne_of_gt hsh_pos)
      have hcsq := Real.cosh_sq_sub_sinh_sq u
      exact (hdiv.congr_deriv (by
        field_simp [ne_of_gt hsh_pos]
        nlinarith [hcsq])).congr_of_eventuallyEq hloc
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hsh_pos)
    have h2 := sinh_gt_self (by linarith : 0 < 2 * u)
    have hsh2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
      rw [two_mul, Real.sinh_add]; ring
    linarith

/-- **Theorem Suite 6 (Sec. 3.1 Eq. 16, Sec. 3.3, Sec. 4.3 Figs. 6-7 — Closed-Form Analysis of the
    Equal-Size `I_1/I_2` Branch)**:
    1. **Odd-symmetric invariant manifold & Eq. (16) fixed-point branch**:
       for `beta = 1` (`n_{I_1} = n_{I_2}`) and `N, alpha, muE > 0`:
       - The subspace `{xE = 0, xI2 = -xI1}` is dynamically invariant under `reduced3ClusterRHS`.
       - Any fixed point with `xI2 = -xI1` and `g > 0` forces `xE = 0`.
       - Every `u > 0` yields an exact fixed point `(0, x_{I_1}(u), -x_{I_1}(u))` at coupling
         `g(u) = (sqrt N / (alpha * muE)) * (u / tanh u) > g^*`, with `g(u) * x_{I_1}(u) = u` and
         `u ↦ u / tanh u` strictly increasing on `(0, ∞)`.
    2. **Exact `3x3 -> 2x2 (+) 1x1` block diagonalization & Global Transverse Stability**:
       on `(0, x_{I_1}, -x_{I_1})`, the `3x3` reduced Jacobian `equalBranchJ3` block-diagonalizes
       via `P3 = !![1,0,0; 0,1,1; 0,1,-1]` into `equalBranchB2 (+) !![-1 + alpha * c * s]`,
       and the antisymmetric / intra-cluster inhibitory eigenvalue
       `equalBranchAntiEig u = -1 + 2u / sinh(2u) < 0` is STRICTLY NEGATIVE for ALL `u > 0` —
       proving global transverse stability of all `N - 2` modes outside `B_2` and ruling out
       direct 2-1-1 splitting off `(0, x_{I_1}, -x_{I_1})`!
    3. **Universal lower bound on Hopf parameter**: for all `nI, alpha, u > 0`,
       `equalBranchTr nI alpha u < nI * u^2 - (1 + 1 / alpha)`, forcing any trace zero `u_H` to
       satisfy `u_H > sqrt((1 + 1 / alpha) / nI)`.
    4. **Exact Hopf Bifurcation, Secondary BP2 & `sqrt(N)` Scaling for EVERY Cortex-Like Balanced
       Network (`alpha = 4, nI >= 4`, covering all `N = 20, 30, 40, ..., 1000, ...` in Fig. 6)**:
       there exist `u_H ∈ (sqrt(5 / (4 * nI)), 17/25)` and `u_BP ∈ (u_H, 2)` such that:
       - `equalBranchTr nI 4 u_H = 0` AND `0 < equalBranchDet nI 4 u_H` (genuine Hopf bifurcation
         with strictly positive frequency `omega_H = sqrt(det B_2) > 0`!),
       - `equalBranchDet nI 4 u_BP = 0` (secondary odd-symmetry-breaking branch point `g^{BP2} > g^H`),
       - `g^* < g(u_H) < (13/10) * g^*` (explicit `Theta(sqrt N)` scaling of `g^H`!).
    5. **Neutral Saddle Counterexample (`nE = nI = 2, alpha = 1`)**: there exists `u_0 ∈ (2, 5/2)`
       with `equalBranchTr 2 1 u_0 = 0` AND `equalBranchDet 2 1 u_0 < 0`, proving the trace-zero
       point is a neutral saddle (NOT a Hopf bifurcation) when `alpha = 1, nI = 2`. -/
theorem solution_equal_cluster_branch_hopf_bp2_and_sqrtN_scaling :
    -- (1) Odd-symmetric manifold invariance, xE = 0 uniqueness & Eq. (16) branch
    (∀ (N α μE : ℝ), 0 < N → 0 < α → 0 < μE →
      (∀ (g xI1 : ℝ),
        let r := reduced3ClusterRHS N α 1 μE g 0 xI1 (-xI1)
        r.1 = 0 ∧ r.2.2 = -r.2.1) ∧
      (∀ (g xE xI1 : ℝ), 0 < g →
        reduced3ClusterRHS N α 1 μE g xE xI1 (-xI1) = (0, 0, 0) → xE = 0) ∧
      (∀ u : ℝ, 0 < u →
        let g := equalBranchG N α μE u
        let xI1 := equalBranchXI1 N α μE u
        Real.sqrt N / (α * μE) < g ∧
        0 < xI1 ∧
        g * xI1 = u ∧
        reduced3ClusterRHS N α 1 μE g 0 xI1 (-xI1) = (0, 0, 0))) ∧
    StrictMonoOn equalBranchCouplingRatio (Set.Ioi 0) ∧
    -- (2) Exact 3x3 -> 2x2 (+) 1x1 block splitting & global transverse stability
    ((∀ nE α c s : ℝ, α ≠ 0 →
        let P3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 1; 0, 1, -1]
        let Q3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, -(1 / 2)]
        Q3 * P3 = 1 ∧
        Q3 * equalBranchJ3 nE α c s * P3 =
          !![c * (nE - 1) - 1, -c * nE * s, 0;
             c * nE, α * c * s - c * nE * s - 1, 0;
             0, 0, -1 + α * c * s]) ∧
     (∀ u : ℝ, 0 < u → equalBranchAntiEig u < 0)) ∧
    -- (3) Universal trace upper bound & Hopf parameter lower bound
    (∀ (nI α u : ℝ), 0 < nI → 0 < α → 0 < u →
      equalBranchTr nI α u < nI * u ^ 2 - (1 + 1 / α) ∧
      (equalBranchTr nI α u = 0 → Real.sqrt ((1 + 1 / α) / nI) < u)) ∧
    -- (4) Exact Hopf bifurcation, secondary BP2 & sqrt(N) scaling for all alpha = 4, nI >= 4
    (∀ (nI μE : ℝ), 4 ≤ nI → 0 < μE →
      ∃ uH ∈ Set.Ioo (Real.sqrt ((5 : ℝ) / (4 * nI))) ((17 : ℝ) / 25),
        equalBranchTr nI 4 uH = 0 ∧
        0 < equalBranchDet nI 4 uH ∧
        (Real.sqrt (5 * nI) / (4 * μE) < equalBranchG (5 * nI) 4 μE uH ∧
         equalBranchG (5 * nI) 4 μE uH < ((13 : ℝ) / 10) * (Real.sqrt (5 * nI) / (4 * μE))) ∧
        ∃ uBP ∈ Set.Ioo uH 2, equalBranchDet nI 4 uBP = 0) ∧
    -- (5) Neutral saddle counterexample at nE = nI = 2, alpha = 1
    (∃ u0 ∈ Set.Ioo (2 : ℝ) ((5 : ℝ) / 2),
      equalBranchTr 2 1 u0 = 0 ∧ equalBranchDet 2 1 u0 < 0) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- (1) Odd-symmetric manifold & Eq. (16)
    intro N α μE hN hα hμE
    have hαp1 : α + 1 ≠ 0 := ne_of_gt (by linarith)
    have hsqN : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    refine ⟨?_, ?_, ?_⟩
    · intro g xI1
      dsimp only [reduced3ClusterRHS]
      simp only [mul_zero, tanh_zero_eq, mul_neg, tanh_neg_eq]
      constructor <;> ring
    · intro g xE xI1 hg heq
      have h2 := congrArg (fun t => t.2.1 + t.2.2) heq
      dsimp only [reduced3ClusterRHS] at h2
      simp only [mul_neg, tanh_neg_eq, add_zero] at h2
      have hC : 2 * (N * α / (α + 1) * (μE / Real.sqrt N) * Real.tanh (g * xE)) = 0 := by
        ring_nf at h2 ⊢; linarith
      have hcoef : 2 * (N * α / (α + 1) * (μE / Real.sqrt N)) ≠ 0 := by positivity
      have ht0 : Real.tanh (g * xE) = 0 := by
        have : (2 * (N * α / (α + 1) * (μE / Real.sqrt N))) * Real.tanh (g * xE) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hcoef
      rw [Real.tanh_eq_sinh_div_cosh] at ht0
      have hsh0 : Real.sinh (g * xE) = 0 := (div_eq_zero_iff.mp ht0).resolve_right (ne_of_gt (Real.cosh_pos _))
      have hgx0 : g * xE = 0 := Real.sinh_eq_zero.mp hsh0
      exact (mul_eq_zero.mp hgx0).resolve_left (ne_of_gt hg)
    · intro u hu g xI1
      have ht_pos : 0 < Real.tanh u := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
      have hratio : 1 < equalBranchCouplingRatio u := u_div_tanh_gt_one hu
      have hgx : g * xI1 = u := by
        dsimp [g, xI1, equalBranchG, equalBranchXI1, equalBranchCouplingRatio]
        field_simp [hsqN, ne_of_gt hα, ne_of_gt hμE, ne_of_gt ht_pos]
      refine ⟨?_, ?_, hgx, ?_⟩
      · dsimp [g, equalBranchG]
        have hgstar : 0 < Real.sqrt N / (α * μE) := div_pos (Real.sqrt_pos.mpr hN) (mul_pos hα hμE)
        nlinarith
      · dsimp [xI1, equalBranchXI1]
        exact mul_pos (div_pos (mul_pos hα hμE) (Real.sqrt_pos.mpr hN)) ht_pos
      · dsimp only [reduced3ClusterRHS]
        rw [mul_zero, tanh_zero_eq, mul_neg, tanh_neg_eq, hgx]
        have hcomp2 : -xI1 + α * μE / Real.sqrt N * Real.tanh u = 0 := by
          dsimp [xI1, equalBranchXI1]; ring
        refine Prod.ext (by ring) (Prod.ext ?_ ?_)
        · have : -xI1 + N * α / (α + 1) * (μE / Real.sqrt N) * 0 -
              (N * 1 / ((1 + 1) * (α + 1)) - 1) * (α * μE / Real.sqrt N) * Real.tanh u -
              N / ((1 + 1) * (α + 1)) * (α * μE / Real.sqrt N) * -Real.tanh u =
              -xI1 + α * μE / Real.sqrt N * Real.tanh u := by ring
          linarith
        · have : - -xI1 + N * α / (α + 1) * (μE / Real.sqrt N) * 0 -
              N * 1 / ((1 + 1) * (α + 1)) * (α * μE / Real.sqrt N) * Real.tanh u -
              (N / ((1 + 1) * (α + 1)) - 1) * (α * μE / Real.sqrt N) * -Real.tanh u =
              -(-xI1 + α * μE / Real.sqrt N * Real.tanh u) := by ring
          linarith
  · -- StrictMonoOn equalBranchCouplingRatio (Ioi 0)
    exact equalBranchCouplingRatio_strictMono
  · -- (2a) Exact 3x3 -> 2x2 (+) 1x1 block diagonalization
    intro nE α c s hα P3 Q3
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P3, Q3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P3, Q3, equalBranchJ3, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hα] <;> ring
  · -- (2b) Global transverse stability equalBranchAntiEig u < 0
    intro u hu
    unfold equalBranchAntiEig
    linarith [two_mul_div_sinh_two_lt_one hu]
  · -- (3) Universal trace upper bound & Hopf parameter lower bound
    intro nI α u hnI hα hu
    have hupper : equalBranchTr nI α u < nI * u ^ 2 - (1 + 1 / α) := by
      unfold equalBranchTr
      have h1 : Real.tanh u < u := tanh_lt_self hu
      have h2 : (2 * u) / Real.sinh (2 * u) < 1 := two_mul_div_sinh_two_lt_one hu
      have h3 : 1 / α < u / (α * Real.tanh u) := by
        have hgt := u_div_tanh_gt_one hu
        have heq : u / (α * Real.tanh u) = (u / Real.tanh u) / α := by ring
        rw [heq]
        exact div_lt_div_of_pos_right hgt hα
      have hmul : nI * u * Real.tanh u < nI * u ^ 2 := by
        have : 0 < nI * u := mul_pos hnI hu
        nlinarith
      linarith
    refine ⟨hupper, ?_⟩
    intro htr0
    have hsq : (1 + 1 / α) / nI < u ^ 2 := by
      rw [div_lt_iff₀ hnI]; linarith
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (le_of_lt hu)] at h1
  · -- (4) Exact Hopf bifurcation, secondary BP2 & sqrt(N) scaling for all alpha = 4, nI >= 4
    intro nI μE hnI hμE
    have hnI_pos : 0 < nI := by linarith
    let u0 : ℝ := Real.sqrt ((5 : ℝ) / (4 * nI))
    have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (by positivity)
    have hu0_sq : u0 ^ 2 = (5 : ℝ) / (4 * nI) := Real.sq_sqrt (by positivity)
    have hu0_lt : u0 < (17 : ℝ) / 25 := by
      have hsq : (5 : ℝ) / (4 * nI) < ((17 : ℝ) / 25) ^ 2 := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have h := Real.sqrt_lt_sqrt (by positivity) hsq
      simpa [u0, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 25)] using h
    -- tr(u0) < nI * u0^2 - 5/4 = 0
    have htr_u0_neg : equalBranchTr nI 4 u0 < 0 := by
      have h1 : equalBranchTr nI 4 u0 < nI * u0 ^ 2 - (1 + 1 / 4) := by
        have h_t := tanh_lt_self hu0_pos
        have h_r := two_mul_div_sinh_two_lt_one hu0_pos
        have h_q := u_div_tanh_gt_one hu0_pos
        have hq4 : (1 : ℝ) / 4 < u0 / (4 * Real.tanh u0) := by
          have heq : u0 / (4 * Real.tanh u0) = (u0 / Real.tanh u0) / 4 := by ring
          rw [heq]; linarith
        unfold equalBranchTr; nlinarith [mul_pos hnI_pos hu0_pos]
      have hcalc : nI * u0 ^ 2 - (1 + (1 : ℝ) / 4) = 0 := by
        rw [hu0_sq]; field_simp [ne_of_gt hnI_pos]; ring
      linarith
    have htr_068_pos : 0 < equalBranchTr nI 4 ((17 : ℝ) / 25) := equalBranchTr_at_068_pos hnI
    -- Continuity of equalBranchTr on [u0, 17/25]
    have htr_cont : ContinuousOn (equalBranchTr nI 4) (Set.Icc u0 ((17 : ℝ) / 25)) := by
      have hrew : Set.EqOn (equalBranchTr nI 4)
          (fun u => nI * u * (Real.sinh u / Real.cosh u) + (2 * u) / Real.sinh (2 * u) -
            u * Real.cosh u / (4 * Real.sinh u) - 2) (Set.Icc u0 ((17 : ℝ) / 25)) := by
        intro u hu
        have hup : 0 < u := lt_of_lt_of_le hu0_pos hu.1
        unfold equalBranchTr
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [ne_of_gt (Real.cosh_pos u), ne_of_gt (Real.sinh_pos_iff.mpr hup)]
      refine ContinuousOn.congr ?_ hrew
      have h1 : ContinuousOn (fun u => nI * u * (Real.sinh u / Real.cosh u)) (Set.Icc u0 (17 / 25)) :=
        (continuous_const.mul continuous_id).continuousOn.mul
          (Real.continuous_sinh.continuousOn.div Real.continuous_cosh.continuousOn
            (fun u _ => ne_of_gt (Real.cosh_pos u)))
      have h2 : ContinuousOn (fun u => (2 * u) / Real.sinh (2 * u)) (Set.Icc u0 (17 / 25)) :=
        (continuous_const.mul continuous_id).continuousOn.div
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
          (fun u hu => ne_of_gt (Real.sinh_pos_iff.mpr (by linarith [lt_of_lt_of_le hu0_pos hu.1])))
      have h3 : ContinuousOn (fun u => u * Real.cosh u / (4 * Real.sinh u)) (Set.Icc u0 (17 / 25)) :=
        (continuous_id.mul Real.continuous_cosh).continuousOn.div
          (continuous_const.mul Real.continuous_sinh).continuousOn
          (fun u hu => ne_of_gt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hu0_pos hu.1))))
      exact ((h1.add h2).sub h3).sub continuousOn_const
    obtain ⟨uH, ⟨huH_gt, huH_lt⟩, htrH⟩ :=
      intermediate_value_Ioo (le_of_lt hu0_lt) htr_cont ⟨htr_u0_neg, htr_068_pos⟩
    have huH_pos : 0 < uH := lt_trans hu0_pos huH_gt
    have hdetH : 0 < equalBranchDet nI 4 uH :=
      equalBranchDet_pos_of_tr_zero hnI_pos (by norm_num) huH_pos (le_of_lt huH_lt) htrH
    -- g^* < g(uH) < (13/10) * g^*
    have hg_bounds :
        Real.sqrt (5 * nI) / (4 * μE) < equalBranchG (5 * nI) 4 μE uH ∧
        equalBranchG (5 * nI) 4 μE uH < ((13 : ℝ) / 10) * (Real.sqrt (5 * nI) / (4 * μE)) := by
      have hgstar_pos : 0 < Real.sqrt (5 * nI) / (4 * μE) := by positivity
      have hgt1 : 1 < equalBranchCouplingRatio uH := u_div_tanh_gt_one huH_pos
      have hlt13 : equalBranchCouplingRatio uH < (13 : ℝ) / 10 := by
        unfold equalBranchCouplingRatio
        rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
        have hsh_ge : uH < Real.sinh uH := sinh_gt_self huH_pos
        have hdiv_le : uH * Real.cosh uH / Real.sinh uH < Real.cosh uH := by
          rw [div_lt_iff₀ (Real.sinh_pos_iff.mpr huH_pos)]
          have hm := mul_lt_mul_of_pos_right hsh_ge (Real.cosh_pos uH)
          linarith
        have hch_le : Real.cosh uH ≤ Real.cosh ((17 : ℝ) / 25) := by
          have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
              (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [(Real.hasDerivAt_cosh x).deriv]
                exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa using hx)))
          exact hmono (le_of_lt huH_pos) (by norm_num) (le_of_lt huH_lt)
        have hch_lt13 : Real.cosh ((17 : ℝ) / 25) < (13 : ℝ) / 10 := by
          have h3 := cosh_068_cubed_lt_two
          have h13 : (2 : ℝ) < ((13 : ℝ) / 10) ^ 3 := by norm_num
          by_contra hge
          push Not at hge
          have hpow := pow_le_pow_left₀ (by norm_num) hge 3
          linarith
        linarith
      unfold equalBranchG
      exact ⟨by nlinarith, by nlinarith⟩
    -- Secondary branch point uBP ∈ (uH, 2) with equalBranchDet nI 4 uBP = 0
    have huH_lt2 : uH < 2 := by linarith
    have hdet2_neg : equalBranchDet nI 4 2 < 0 := equalBranchDet_at_2_neg hnI
    have hdet_cont : ContinuousOn (equalBranchDet nI 4) (Set.Icc uH 2) := by
      have hrew : Set.EqOn (equalBranchDet nI 4)
          (fun u =>
            let c := u * Real.cosh u / (4 * Real.sinh u)
            let s := 1 / Real.cosh u ^ 2
            (c * (4 * nI - 1) - 1) * (4 * c * s - c * (4 * nI) * s - 1) + (c * (4 * nI)) ^ 2 * s)
          (Set.Icc uH 2) := by
        intro u hu
        have hup : 0 < u := lt_of_lt_of_le huH_pos hu.1
        unfold equalBranchDet
        have hc_eq : u / (4 * Real.tanh u) = u * Real.cosh u / (4 * Real.sinh u) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          field_simp [ne_of_gt (Real.cosh_pos u), ne_of_gt (Real.sinh_pos_iff.mpr hup)]
        simp only [hc_eq]
      refine ContinuousOn.congr ?_ hrew
      have hc_cont : ContinuousOn (fun u => u * Real.cosh u / (4 * Real.sinh u)) (Set.Icc uH 2) :=
        (continuous_id.mul Real.continuous_cosh).continuousOn.div
          (continuous_const.mul Real.continuous_sinh).continuousOn
          (fun u hu => ne_of_gt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (lt_of_lt_of_le huH_pos hu.1))))
      have hs_cont : ContinuousOn (fun u => (1 : ℝ) / Real.cosh u ^ 2) (Set.Icc uH 2) :=
        continuousOn_const.div (Real.continuous_cosh.pow 2).continuousOn
          (fun u _ => ne_of_gt (sq_pos_of_pos (Real.cosh_pos u)))
      exact (((hc_cont.mul continuousOn_const).sub continuousOn_const).mul
        ((((continuousOn_const.mul hc_cont).mul hs_cont).sub
          ((hc_cont.mul continuousOn_const).mul hs_cont)).sub continuousOn_const)).add
        (((hc_cont.mul continuousOn_const).pow 2).mul hs_cont)
    obtain ⟨uBP, ⟨huBP_gt, huBP_lt⟩, hdetBP⟩ :=
      intermediate_value_Ioo' (le_of_lt huH_lt2) hdet_cont ⟨hdet2_neg, hdetH⟩
    exact ⟨uH, ⟨huH_gt, huH_lt⟩, htrH, hdetH, hg_bounds, uBP, ⟨huBP_gt, huBP_lt⟩, hdetBP⟩
  · -- (5) Neutral saddle counterexample at nE = nI = 2, alpha = 1
    have he1_lo : (106 : ℝ) / 39 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have he1_hi : Real.exp 1 < (87 : ℝ) / 32 := by
      have := Real.exp_one_lt_d9; linarith
    have hexp2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
      have : (2 : ℝ) = (2 : ℕ) * (1 : ℝ) := by norm_num
      rw [this, Real.exp_nat_mul]
    have hlo2 : ((106 : ℝ) / 39) ^ 2 ≤ Real.exp 2 := by
      rw [hexp2_eq]; exact le_of_lt (pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num))
    have hhi2 : Real.exp 2 ≤ ((87 : ℝ) / 32) ^ 2 := by
      rw [hexp2_eq]; exact le_of_lt (pow_lt_pow_left₀ he1_hi (le_of_lt (Real.exp_pos 1)) (by norm_num))
    have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos _
    have hsq2_lo : ((106 : ℝ) / 39) ^ 4 ≤ Real.exp 2 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlo2 2; simpa [← pow_mul] using this
    have hsq2_hi : Real.exp 2 ^ 2 ≤ ((87 : ℝ) / 32) ^ 4 := by
      have := pow_le_pow_left₀ (le_of_lt hexp2_pos) hhi2 2; simpa [← pow_mul] using this
    have ht2_eq : Real.tanh 2 = (Real.exp 2 ^ 2 - 1) / (Real.exp 2 ^ 2 + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      field_simp [ne_of_gt hexp2_pos]
    have ht2_lo : (((106 : ℝ) / 39) ^ 4 - 1) / (((106 : ℝ) / 39) ^ 4 + 1) ≤ Real.tanh 2 := by
      rw [ht2_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ht2_hi : Real.tanh 2 ≤ (((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1) := by
      rw [ht2_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have htr2_neg : equalBranchTr 2 1 2 < 0 := by
      unfold equalBranchTr
      have hsh4_ge : (((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2 ≤ Real.sinh (2 * 2) := by
        rw [Real.sinh_eq, Real.exp_neg]
        have h4 : Real.exp (2 * (2 : ℝ)) = Real.exp 2 ^ 2 := by
          have : 2 * (2 : ℝ) = (2 : ℕ) * (2 : ℝ) := by norm_num
          rw [this, Real.exp_nat_mul]
        rw [h4]
        have hinv : (Real.exp 2 ^ 2)⁻¹ ≤ (((106 : ℝ) / 39) ^ 4)⁻¹ :=
          inv_anti₀ (by positivity) hsq2_lo
        linarith
      have hr_le : (2 * (2 : ℝ)) / Real.sinh (2 * 2) ≤
          (2 * (2 : ℝ)) / ((((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsh4_ge
      have hq_ge : (2 : ℝ) / (1 * ((((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1))) ≤
          2 / (1 * Real.tanh 2) :=
        div_le_div_of_nonneg_left (by norm_num)
          (by linarith [show (0 : ℝ) < (((106 : ℝ) / 39) ^ 4 - 1) / (((106 : ℝ) / 39) ^ 4 + 1) by norm_num])
          (by linarith)
      have hnum : (2 : ℝ) * 2 * ((((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1)) +
          (2 * (2 : ℝ)) / ((((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2) -
          2 / (1 * ((((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1))) - 2 < 0 := by
        norm_num
      linarith
    have htr25_pos : 0 < equalBranchTr 2 1 ((5 : ℝ) / 2) := by
      unfold equalBranchTr
      have hlo25 := exp_2_5_lower
      have hsq25 : ((21 : ℝ) / 16) ^ 16 ≤ Real.exp ((5 : ℝ) / 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hlo25 2; simpa [← pow_mul] using this
      have ht25_eq : Real.tanh ((5 : ℝ) / 2) =
          (Real.exp ((5 : ℝ) / 2) ^ 2 - 1) / (Real.exp ((5 : ℝ) / 2) ^ 2 + 1) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        field_simp [ne_of_gt (Real.exp_pos _)]
      have ht25_lo : (((21 : ℝ) / 16) ^ 16 - 1) / (((21 : ℝ) / 16) ^ 16 + 1) ≤ Real.tanh ((5 : ℝ) / 2) := by
        rw [ht25_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hr_pos : 0 < (2 * ((5 : ℝ) / 2)) / Real.sinh (2 * ((5 : ℝ) / 2)) :=
        div_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num))
      have hq_le : ((5 : ℝ) / 2) / (1 * Real.tanh ((5 : ℝ) / 2)) ≤
          ((5 : ℝ) / 2) / (1 * ((((21 : ℝ) / 16) ^ 16 - 1) / (((21 : ℝ) / 16) ^ 16 + 1))) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hnum : (0 : ℝ) < 2 * ((5 : ℝ) / 2) * ((((21 : ℝ) / 16) ^ 16 - 1) / (((21 : ℝ) / 16) ^ 16 + 1)) -
          ((5 : ℝ) / 2) / (1 * ((((21 : ℝ) / 16) ^ 16 - 1) / (((21 : ℝ) / 16) ^ 16 + 1))) - 2 := by
        norm_num
      linarith
    have htr_cont : ContinuousOn (equalBranchTr 2 1) (Set.Icc 2 ((5 : ℝ) / 2)) := by
      have hrew : Set.EqOn (equalBranchTr 2 1)
          (fun u => 2 * u * (Real.sinh u / Real.cosh u) + (2 * u) / Real.sinh (2 * u) -
            u * Real.cosh u / Real.sinh u - 2) (Set.Icc 2 ((5 : ℝ) / 2)) := by
        intro u hu
        have hup : 0 < u := by linarith [hu.1]
        unfold equalBranchTr
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [ne_of_gt (Real.cosh_pos u), ne_of_gt (Real.sinh_pos_iff.mpr hup)]
      refine ContinuousOn.congr ?_ hrew
      have h1 : ContinuousOn (fun u => 2 * u * (Real.sinh u / Real.cosh u)) (Set.Icc 2 (5 / 2)) :=
        (continuous_const.mul continuous_id).continuousOn.mul
          (Real.continuous_sinh.continuousOn.div Real.continuous_cosh.continuousOn
            (fun u _ => ne_of_gt (Real.cosh_pos u)))
      have h2 : ContinuousOn (fun u => (2 * u) / Real.sinh (2 * u)) (Set.Icc 2 (5 / 2)) :=
        (continuous_const.mul continuous_id).continuousOn.div
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
          (fun u hu => ne_of_gt (Real.sinh_pos_iff.mpr (by linarith [hu.1])))
      have h3 : ContinuousOn (fun u => u * Real.cosh u / Real.sinh u) (Set.Icc 2 (5 / 2)) :=
        (continuous_id.mul Real.continuous_cosh).continuousOn.div Real.continuous_sinh.continuousOn
          (fun u hu => ne_of_gt (Real.sinh_pos_iff.mpr (by linarith [hu.1])))
      exact ((h1.add h2).sub h3).sub continuousOn_const
    obtain ⟨u0, ⟨hu0_gt, hu0_lt⟩, htr0⟩ :=
      intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 5 / 2) htr_cont ⟨htr2_neg, htr25_pos⟩
    have hdet0_neg : equalBranchDet 2 1 u0 < 0 := by
      have hup : 0 < u0 := by linarith
      have hsh_pos : 0 < Real.sinh u0 := Real.sinh_pos_iff.mpr hup
      have hch_pos : 0 < Real.cosh u0 := Real.cosh_pos u0
      have hsh2_eq : Real.sinh (2 * u0) = 2 * Real.sinh u0 * Real.cosh u0 := by
        rw [two_mul, Real.sinh_add]; ring
      have hid : equalBranchDet 2 1 u0 =
          1 - u0 / Real.tanh u0 + (2 * u0) / Real.sinh (2 * u0) + 3 * (u0 / Real.sinh u0) ^ 2 := by
        unfold equalBranchDet
        rw [hsh2_eq, Real.tanh_eq_sinh_div_cosh]
        field_simp [ne_of_gt hsh_pos, ne_of_gt hch_pos]
        ring
      rw [hid]
      have hanti_div : AntitoneOn (fun x => x / Real.sinh x) (Set.Ioi 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        · exact continuous_id.continuousOn.div Real.continuous_sinh.continuousOn
            (fun x hx => ne_of_gt (Real.sinh_pos_iff.mpr hx))
        · intro x hx
          have hxp : 0 < x := by simpa [interior_Ioi] using hx
          exact ((hasDerivAt_id x).div (Real.hasDerivAt_sinh x)
            (ne_of_gt (Real.sinh_pos_iff.mpr hxp))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxp : 0 < x := by simpa [interior_Ioi] using hx
          have hd : HasDerivAt (fun t => t / Real.sinh t)
              ((1 * Real.sinh x - x * Real.cosh x) / Real.sinh x ^ 2) x :=
            (hasDerivAt_id x).div (Real.hasDerivAt_sinh x)
              (ne_of_gt (Real.sinh_pos_iff.mpr hxp))
          rw [hd.deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          have hlt := tanh_lt_self hxp
          rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)] at hlt
          linarith
      have h1 : u0 / Real.sinh u0 ≤ 2 / Real.sinh 2 :=
        hanti_div (by norm_num : (0 : ℝ) < 2) hup (le_of_lt hu0_gt)
      have h2 : (2 * u0) / Real.sinh (2 * u0) ≤ 4 / Real.sinh 4 := by
        simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
          hanti_div (by norm_num : (0 : ℝ) < 4) (by linarith : 0 < 2 * u0) (by linarith)
      have h3 : 2 / Real.tanh 2 < u0 / Real.tanh u0 :=
        equalBranchCouplingRatio_strictMono (by norm_num : (0 : ℝ) < 2) hup hu0_gt
      have h3_lo : (2 : ℝ) / ((((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1)) ≤
          2 / Real.tanh 2 :=
        div_le_div_of_nonneg_left (by norm_num)
          (by linarith [show (0 : ℝ) < (((106 : ℝ) / 39) ^ 4 - 1) / (((106 : ℝ) / 39) ^ 4 + 1) by norm_num])
          ht2_hi
      have hsh2_lo : (((106 : ℝ) / 39) ^ 2 - (((106 : ℝ) / 39) ^ 2)⁻¹) / 2 ≤ Real.sinh 2 := by
        rw [Real.sinh_eq, Real.exp_neg]
        have hinv : (Real.exp 2)⁻¹ ≤ (((106 : ℝ) / 39) ^ 2)⁻¹ := inv_anti₀ (by positivity) hlo2
        linarith
      have hsh4_lo : (((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2 ≤ Real.sinh 4 := by
        rw [Real.sinh_eq, Real.exp_neg]
        have h4 : Real.exp (4 : ℝ) = Real.exp 2 ^ 2 := by
          have : (4 : ℝ) = (2 : ℕ) * (2 : ℝ) := by norm_num
          rw [this, Real.exp_nat_mul]
        rw [h4]
        have hinv : (Real.exp 2 ^ 2)⁻¹ ≤ (((106 : ℝ) / 39) ^ 4)⁻¹ := inv_anti₀ (by positivity) hsq2_lo
        linarith
      have hb1 : u0 / Real.sinh u0 ≤ 2 / ((((106 : ℝ) / 39) ^ 2 - (((106 : ℝ) / 39) ^ 2)⁻¹) / 2) :=
        le_trans h1 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsh2_lo)
      have hb2 : (2 * u0) / Real.sinh (2 * u0) ≤
          4 / ((((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2) :=
        le_trans h2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsh4_lo)
      have hb1_sq : (u0 / Real.sinh u0) ^ 2 ≤
          (2 / ((((106 : ℝ) / 39) ^ 2 - (((106 : ℝ) / 39) ^ 2)⁻¹) / 2)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (div_pos hup hsh_pos)) hb1 2
      have hnum : 1 - (2 : ℝ) / ((((87 : ℝ) / 32) ^ 4 - 1) / (((87 : ℝ) / 32) ^ 4 + 1)) +
          4 / ((((106 : ℝ) / 39) ^ 4 - (((106 : ℝ) / 39) ^ 4)⁻¹) / 2) +
          3 * (2 / ((((106 : ℝ) / 39) ^ 2 - (((106 : ℝ) / 39) ^ 2)⁻¹) / 2)) ^ 2 < 0 := by
        norm_num
      linarith
    exact ⟨u0, ⟨hu0_gt, hu0_lt⟩, htr0, hdet0_neg⟩

/-! ### Theorem Suite 7: Published Cortical Witnesses, Girko Radius & Erratum 6c -/

/-- **Theorem Suite 7 (Figs. 1-8, Secs. 4.1-4.4 & Verbatim Erratum 6c)**:
    1. **Cortical variance balance & Girko circular-law threshold (Sec. 2 & Sec. 4.4)**:
       with `f = 4/5`, `sigma_E^2 = 5/8 = 0.625`, `sigma_I^2 = 5/2 = 2.5`, excitatory and
       inhibitory input variances are equal (`f * sigma_E^2 = (1 - f) * sigma_I^2 = 1/2`),
       total normalized Girko squared radius is `R^2 = 1`, and at `g = 6` linear stability of
       the zero-mean random matrix holds iff `eps^2 < 1/36` (matching Sec. 4.4 line 596).
    2. **Exact bifurcation threshold brackets across all published cortical sizes (`N = 20, 50, 200, 1000`)**:
       - `N = 20` (Figs. 1-3, 8A-B): `g^* ∈ (1.59, 1.60)`, `g^H ∈ (4.25, 4.26)`, and `g = 3 ∈ (g^*, g^H)`.
       - `N = 50` (Figs. 4-5): `g^* ∈ (2.52, 2.53)`, `g^H ∈ (6.73, 6.74)`.
       - `N = 200` (Fig. 8C-F): `g^* ∈ (5.05, 5.06)`, `g^H ∈ (13.46, 13.47)`, and `g = 6 ∈ (g^*, g^H)`.
       - `N = 1000` (Figs. 6-7): `g^* ∈ (11.29, 11.30)`, `g^H ∈ (30.11, 30.12)`.
    3. **Exact `N = 200, g = 6` origin spectrum (Fig. 8E)**:
       `lambdaE < -1`, `0 < lambdaI` (unstable inhibitory modes!), `originComplexRe < 0`
       (complex E/I pair still stable!), and `8 < originComplexIm`.
    4. **Verbatim Erratum 6c (Fig. 8E-F three-way spectral radius scaling discrepancy, XML L4538-4574)**:
       at `eps = 1, g = 6, N = 200`, the three matrices cited across Fig. 8E-F text and caption
       (`A/sqrt(N)` vs `g*A/sqrt(N)` vs `A`) have strictly distinct Girko spectral radii
       `1 < 6 < sqrt(200)` (`14 < sqrt(200)`). -/
theorem solution_published_network_witnesses_and_girko_scaling_erratum6c :
    -- (1) Cortical variance balance & Girko threshold eps^2 < 1/36 at g = 6
    (((4 : ℝ) / 5) * ((5 : ℝ) / 8) = (1 - (4 : ℝ) / 5) * ((5 : ℝ) / 2) ∧
     girkoRadiusSq ((4 : ℝ) / 5) ((5 : ℝ) / 8) ((5 : ℝ) / 2) = 1 ∧
     ∀ ε : ℝ, 0 ≤ ε → (6 * ε * Real.sqrt (girkoRadiusSq ((4 : ℝ) / 5) ((5 : ℝ) / 8) ((5 : ℝ) / 2)) < 1 ↔
       ε ^ 2 < (1 : ℝ) / 36)) ∧
    -- (2) Exact bifurcation threshold brackets for N = 20, 50, 200, 1000
    (((159 : ℝ) / 100 < gStar witnessN20 ∧ gStar witnessN20 < (160 : ℝ) / 100 ∧
      (425 : ℝ) / 100 < gHopf witnessN20 ∧ gHopf witnessN20 < (426 : ℝ) / 100 ∧
      gStar witnessN20 < 3 ∧ (3 : ℝ) < gHopf witnessN20) ∧
     ((252 : ℝ) / 100 < gStar witnessN50 ∧ gStar witnessN50 < (253 : ℝ) / 100 ∧
      (673 : ℝ) / 100 < gHopf witnessN50 ∧ gHopf witnessN50 < (674 : ℝ) / 100) ∧
     ((505 : ℝ) / 100 < gStar witnessN200 ∧ gStar witnessN200 < (506 : ℝ) / 100 ∧
      (1346 : ℝ) / 100 < gHopf witnessN200 ∧ gHopf witnessN200 < (1347 : ℝ) / 100 ∧
      gStar witnessN200 < 6 ∧ (6 : ℝ) < gHopf witnessN200) ∧
     ((1129 : ℝ) / 100 < gStar witnessN1000 ∧ gStar witnessN1000 < (1130 : ℝ) / 100 ∧
      (3011 : ℝ) / 100 < gHopf witnessN1000 ∧ gHopf witnessN1000 < (3012 : ℝ) / 100)) ∧
    -- (3) Exact N = 200, g = 6 origin spectrum
    (lambdaE witnessN200 6 < -1 ∧
     0 < lambdaI witnessN200 6 ∧
     originComplexRe witnessN200 6 < 0 ∧
     8 < originComplexIm witnessN200 6) ∧
    -- (4) Verbatim Erratum 6c: three-way spectral radius scaling discrepancy (1 < 6 < sqrt 200)
    (let R := Real.sqrt (girkoRadiusSq ((4 : ℝ) / 5) ((5 : ℝ) / 8) ((5 : ℝ) / 2))
     R = 1 ∧ 6 * R = 6 ∧ (14 : ℝ) < Real.sqrt (witnessN200.N : ℝ) * R ∧
     R < 6 * R ∧ 6 * R < Real.sqrt (witnessN200.N : ℝ) * R) := by
  have hsq20_lo : (4472 : ℝ) / 1000 < Real.sqrt 20 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq20_hi : Real.sqrt 20 < (44722 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq50_lo : (7071 : ℝ) / 1000 < Real.sqrt 50 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq50_hi : Real.sqrt 50 < (70711 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq200_lo : (14142 : ℝ) / 1000 < Real.sqrt 200 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq200_hi : Real.sqrt 200 < (141422 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq1000_lo : (31622 : ℝ) / 1000 < Real.sqrt 1000 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq1000_hi : Real.sqrt 1000 < (316228 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR1 : girkoRadiusSq ((4 : ℝ) / 5) ((5 : ℝ) / 8) ((5 : ℝ) / 2) = 1 := by
    unfold girkoRadiusSq; norm_num
  refine ⟨⟨by norm_num, hR1, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- (1c) 6 * eps < 1 <-> eps^2 < 1/36
    intro ε hε
    rw [hR1, Real.sqrt_one, mul_one]
    constructor <;> intro h <;> nlinarith
  · -- (2a) N = 20
    unfold gStar gHopf witnessN20 EINetworkParams.N
    dsimp only
    have h20 : ((16 + 4 : ℕ) : ℝ) = 20 := by norm_num
    rw [h20]
    refine ⟨by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith,
      by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith⟩
  · -- (2b) N = 50
    unfold gStar gHopf witnessN50 EINetworkParams.N
    dsimp only
    have h50 : ((40 + 10 : ℕ) : ℝ) = 50 := by norm_num
    rw [h50]
    refine ⟨by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith⟩
  · -- (2c) N = 200
    unfold gStar gHopf witnessN200 EINetworkParams.N
    dsimp only
    have h200 : ((160 + 40 : ℕ) : ℝ) = 200 := by norm_num
    rw [h200]
    refine ⟨by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith,
      by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith⟩
  · -- (2d) N = 1000
    unfold gStar gHopf witnessN1000 EINetworkParams.N
    dsimp only
    have h1000 : ((800 + 200 : ℕ) : ℝ) = 1000 := by norm_num
    rw [h1000]
    refine ⟨by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith, by ring_nf; linarith⟩
  · -- (3) N = 200, g = 6 origin spectrum
    unfold lambdaE lambdaI originComplexRe originComplexIm witnessN200 EINetworkParams.N
    dsimp only
    have h200 : ((160 + 40 : ℕ) : ℝ) = 200 := by norm_num
    have h160 : ((160 : ℕ) : ℝ) = 160 := by norm_num
    rw [h200, h160]
    have hsq200_pos : (0 : ℝ) < Real.sqrt 200 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpos : 0 < 6 * ((7 : ℝ) / 10) / Real.sqrt 200 * (1 - 0) := by positivity
      linarith
    · have h1 : (1 : ℝ) < (84 : ℝ) / 5 / Real.sqrt 200 := by
        rw [lt_div_iff₀ hsq200_pos]; linarith
      have heq : 6 * 4 * ((7 : ℝ) / 10) / Real.sqrt 200 * (1 - 0) = (84 : ℝ) / 5 / Real.sqrt 200 := by ring
      linarith
    · have h1 : (63 : ℝ) / 10 / Real.sqrt 200 < 1 := by
        rw [div_lt_iff₀ hsq200_pos]; linarith
      have heq : 6 * ((7 : ℝ) / 10) / Real.sqrt 200 * ((4 * (1 - 0) - (1 - 0)) / 2) =
          (63 : ℝ) / 10 / Real.sqrt 200 := by ring
      linarith
    · have h5 : (223 : ℝ) / 100 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h158 : (125 : ℝ) / 10 < Real.sqrt (160 - (4 * (1 - 0) + (1 - 0)) / 4) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h5eq : 4 * (1 - (0 : ℝ)) + (1 - 0) = 5 := by norm_num
      rw [h5eq]
      have hc : (42 : ℝ) / 10 / ((1415 : ℝ) / 100) < 6 * ((7 : ℝ) / 10) / Real.sqrt 200 := by
        rw [div_lt_div_iff₀ (by norm_num) hsq200_pos]; linarith
      have hmul : ((42 : ℝ) / 10 / ((1415 : ℝ) / 100)) * ((223 : ℝ) / 100) * ((125 : ℝ) / 10) <
          (6 * ((7 : ℝ) / 10) / Real.sqrt 200) * Real.sqrt 5 *
            Real.sqrt (160 - (4 * (1 - 0) + (1 - 0)) / 4) := by
        have h1 : ((42 : ℝ) / 10 / ((1415 : ℝ) / 100)) * ((223 : ℝ) / 100) <
            (6 * ((7 : ℝ) / 10) / Real.sqrt 200) * Real.sqrt 5 := by nlinarith
        nlinarith
      have hnum : (8 : ℝ) < ((42 : ℝ) / 10 / ((1415 : ℝ) / 100)) * ((223 : ℝ) / 100) * ((125 : ℝ) / 10) := by
        norm_num
      linarith
  · -- (4) Verbatim Erratum 6c: 1 < 6 < sqrt(200)
    intro R
    have hR : R = 1 := by dsimp [R]; rw [hR1, Real.sqrt_one]
    have h200 : (witnessN200.N : ℝ) = 200 := by unfold witnessN200 EINetworkParams.N; norm_num
    rw [hR, h200]
    refine ⟨rfl, by norm_num, by linarith, by norm_num, by linarith⟩

end

end BioProblems.BalancedNeuralNetworkSymmetries
