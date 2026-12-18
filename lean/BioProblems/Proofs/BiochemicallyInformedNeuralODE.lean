import BioProblems.Statements.BiochemicallyInformedNeuralODE

/-!
# Formal Proofs for Biochemically Informed Neural Ordinary Differential Equations

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites for:
L. L. Fonseca, R. C. Laubenbacher & L. Bottcher (2026),
*Learning dynamical systems with biochemically informed neural ordinary differential equations*,
arXiv:2605.24170 (math.DS, cs.LG).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.BiochemicallyInformedNeuralODE

noncomputable section

open Finset Filter Topology

/-! ### Auxiliary Analytical Helpers -/

private lemma exp_lower_pow {x : ℝ} {m : ℕ} (hx : 0 ≤ x) :
    (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow : (1 + x) ^ m ≤ (Real.exp x) ^ m :=
    pow_le_pow_left₀ (by linarith) h1 m
  rwa [← Real.exp_nat_mul] at hpow

private lemma exp_upper_pow {x : ℝ} {m : ℕ} (hx1 : x < 1) :
    Real.exp ((m : ℝ) * x) ≤ (1 / (1 - x)) ^ m := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hpos_den : 0 < 1 - x := by linarith
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc
        (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
        _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
        _ = 1 := by simp
    rw [le_div_iff₀ hpos_den]
    linarith
  have hpow : (Real.exp x) ^ m ≤ (1 / (1 - x)) ^ m :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hexp_le m
  rwa [← Real.exp_nat_mul] at hpow

private lemma log_le_sub_one_strict {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u - 1 ∧ (Real.log u = u - 1 ↔ u = 1) := by
  refine ⟨Real.log_le_sub_one_of_pos hu, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hlt : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu hne
    linarith
  · intro h1
    subst h1
    simp

private lemma softplus_pos (z : ℝ) : 0 < softplus z := by
  unfold softplus
  exact Real.log_pos (by linarith [Real.exp_pos z])

private lemma finite_time_negative_escape {X : ℝ → ℝ} {t0 d : ℝ}
    (h0 : X t0 = 0) (hd : HasDerivAt X d t0) (hd_neg : d < 0) :
    ∃ δ > 0, ∀ t, t0 < t → t < t0 + δ → X t < 0 := by
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (X (t0 + h) - X t0) < 0 :=
    hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun t ht1 ht2 => ?_⟩
  have hpos : 0 < t - t0 := sub_pos.mpr ht1
  have hdist : dist (t - t0) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith
  have hneg : (t - t0)⁻¹ * (X (t0 + (t - t0)) - X t0) < 0 := by
    simpa [smul_eq_mul] using hprop hdist hpos
  have heq : t0 + (t - t0) = t := by ring
  rw [heq, h0, sub_zero] at hneg
  have hinv_pos : 0 < (t - t0)⁻¹ := inv_pos.mpr hpos
  nlinarith

private lemma hasDerivAt_linearMoiety {n : ℕ} (c : Fin n → ℝ) (X : ℝ → Fin n → ℝ)
    (dX : Fin n → ℝ) (t : ℝ) (hX : ∀ i, HasDerivAt (fun s => X s i) (dX i) t) :
    HasDerivAt (fun s => linearMoiety c (X s)) (linearMoiety c dX) t := by
  unfold linearMoiety
  have hsum :
      HasDerivAt (fun s => ∑ i : Fin n, c i * X s i) (∑ i : Fin n, c i * dX i) t := by
    have hfun : (fun s => ∑ i : Fin n, c i * X s i) = ∑ i : Fin n, (fun s => c i * X s i) := by
      ext s; simp
    rw [hfun]
    exact HasDerivAt.sum fun i _ => (hX i).const_mul (c i)
  exact hsum

private lemma linearMoiety_matVecMul {n k : ℕ} (c : Fin n → ℝ) (W : Fin n → Fin k → ℝ)
    (v : Fin k → ℝ) :
    linearMoiety c (matVecMul W v) = ∑ j : Fin k, (∑ i : Fin n, c i * W i j) * v j := by
  unfold linearMoiety matVecMul
  calc
    ∑ i : Fin n, c i * ∑ j : Fin k, W i j * v j
        = ∑ i : Fin n, ∑ j : Fin k, c i * (W i j * v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ j : Fin k, ∑ i : Fin n, c i * (W i j * v j) := Finset.sum_comm
    _ = ∑ j : Fin k, (∑ i : Fin n, c i * W i j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring

private lemma prod_rpow_pos {n : ℕ} (x g : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    0 < ∏ j : Fin n, (x j) ^ (g j) :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) (g j)

private lemma log_prod_rpow {n : ℕ} (x g : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    Real.log (∏ j : Fin n, (x j) ^ (g j)) = ∑ j : Fin n, g j * Real.log (x j) := by
  rw [Real.log_prod (fun j _ => ne_of_gt (Real.rpow_pos_of_pos (hx j) (g j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Real.log_rpow (hx j) (g j)

private lemma sSystem_steady_iff_log {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ)
    (hx : ∀ j, 0 < x j) (i : Fin n) :
    sSystemRHS p x i = 0 ↔
      (∑ j : Fin n, (p.g i j - p.h i j) * Real.log (x j)) = Real.log (p.β i / p.α i) := by
  unfold sSystemRHS sSystemProd sSystemDeg
  have hp1 : 0 < p.α i * ∏ j : Fin n, (x j) ^ (p.g i j) :=
    mul_pos (p.α_pos i) (prod_rpow_pos x (p.g i) hx)
  have hp2 : 0 < p.β i * ∏ j : Fin n, (x j) ^ (p.h i j) :=
    mul_pos (p.β_pos i) (prod_rpow_pos x (p.h i) hx)
  rw [sub_eq_zero]
  constructor
  · intro heq
    have hlog := congrArg Real.log heq
    rw [Real.log_mul (ne_of_gt (p.α_pos i)) (ne_of_gt (prod_rpow_pos x (p.g i) hx)),
        Real.log_mul (ne_of_gt (p.β_pos i)) (ne_of_gt (prod_rpow_pos x (p.h i) hx)),
        log_prod_rpow x (p.g i) hx, log_prod_rpow x (p.h i) hx] at hlog
    rw [Real.log_div (ne_of_gt (p.β_pos i)) (ne_of_gt (p.α_pos i))]
    have hsub :
        (∑ j : Fin n, (p.g i j - p.h i j) * Real.log (x j)) =
          (∑ j : Fin n, p.g i j * Real.log (x j)) - ∑ j : Fin n, p.h i j * Real.log (x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  · intro hlin
    apply Real.log_injOn_pos hp1 hp2
    rw [Real.log_mul (ne_of_gt (p.α_pos i)) (ne_of_gt (prod_rpow_pos x (p.g i) hx)),
        Real.log_mul (ne_of_gt (p.β_pos i)) (ne_of_gt (prod_rpow_pos x (p.h i) hx)),
        log_prod_rpow x (p.g i) hx, log_prod_rpow x (p.h i) hx]
    rw [Real.log_div (ne_of_gt (p.β_pos i)) (ne_of_gt (p.α_pos i))] at hlin
    have hsub :
        (∑ j : Fin n, (p.g i j - p.h i j) * Real.log (x j)) =
          (∑ j : Fin n, p.g i j * Real.log (x j)) - ∑ j : Fin n, p.h i j * Real.log (x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith

private lemma pkBatemanX1_hasDeriv (p : PKParams) (t : ℝ) :
    HasDerivAt (pkBatemanX1 p) (p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t) t := by
  have hd1 : HasDerivAt (fun s => Real.exp (-p.k1 * s)) (-p.k1 * Real.exp (-p.k1 * t)) t := by
    have hlin : HasDerivAt (fun s => -p.k1 * s) (-p.k1) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.k1)
    simpa [mul_comm] using hlin.exp
  have hd2 : HasDerivAt (fun s => Real.exp (-p.k2 * s)) (-p.k2 * Real.exp (-p.k2 * t)) t := by
    have hlin : HasDerivAt (fun s => -p.k2 * s) (-p.k2) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.k2)
    simpa [mul_comm] using hlin.exp
  have hcomb :
      HasDerivAt (pkBatemanX1 p)
        (p.D * (p.k2 / (p.k2 - p.k1)) *
          (-p.k1 * Real.exp (-p.k1 * t) - (-p.k2 * Real.exp (-p.k2 * t)))) t := by
    unfold pkBatemanX1
    exact (hd1.sub hd2).const_mul (p.D * (p.k2 / (p.k2 - p.k1)))
  have hne : p.k2 - p.k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.k_ne)
  exact hcomb.congr_deriv (by unfold pkBatemanX1 pkBatemanX2; field_simp [hne]; ring)

private lemma pkBatemanX2_hasDeriv (p : PKParams) (t : ℝ) :
    HasDerivAt (pkBatemanX2 p) (-p.k2 * pkBatemanX2 p t) t := by
  have hd : HasDerivAt (fun s => Real.exp (-p.k2 * s)) (-p.k2 * Real.exp (-p.k2 * t)) t := by
    have hlin : HasDerivAt (fun s => -p.k2 * s) (-p.k2) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.k2)
    simpa [mul_comm] using hlin.exp
  unfold pkBatemanX2
  exact (hd.const_mul p.D).congr_deriv (by ring)

private lemma pkBatemanX3_hasDeriv (p : PKParams) (t : ℝ) :
    HasDerivAt (pkBatemanX3 p) (p.k1 * pkBatemanX1 p t) t := by
  have hd1 : HasDerivAt (fun s => Real.exp (-p.k1 * s)) (-p.k1 * Real.exp (-p.k1 * t)) t := by
    have hlin : HasDerivAt (fun s => -p.k1 * s) (-p.k1) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.k1)
    simpa [mul_comm] using hlin.exp
  have hd2 : HasDerivAt (fun s => Real.exp (-p.k2 * s)) (-p.k2 * Real.exp (-p.k2 * t)) t := by
    have hlin : HasDerivAt (fun s => -p.k2 * s) (-p.k2) t := by
      simpa using (hasDerivAt_id t).const_mul (-p.k2)
    simpa [mul_comm] using hlin.exp
  have hnum :
      HasDerivAt (fun s => p.k2 * Real.exp (-p.k1 * s) - p.k1 * Real.exp (-p.k2 * s))
        (p.k2 * (-p.k1 * Real.exp (-p.k1 * t)) - p.k1 * (-p.k2 * Real.exp (-p.k2 * t))) t :=
    (hd1.const_mul p.k2).sub (hd2.const_mul p.k1)
  have hcomb :
      HasDerivAt (pkBatemanX3 p)
        (p.D * (0 - (p.k2 * (-p.k1 * Real.exp (-p.k1 * t)) -
          p.k1 * (-p.k2 * Real.exp (-p.k2 * t))) / (p.k2 - p.k1))) t := by
    unfold pkBatemanX3
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hnum.div_const (p.k2 - p.k1))).const_mul p.D
  have hne : p.k2 - p.k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.k_ne)
  exact hcomb.congr_deriv (by unfold pkBatemanX1; field_simp [hne]; ring)

private lemma pkBateman_mass_sum (p : PKParams) (t : ℝ) :
    pkBatemanX1 p t + pkBatemanX2 p t + pkBatemanX3 p t = p.D := by
  have hne : p.k2 - p.k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.k_ne)
  unfold pkBatemanX1 pkBatemanX2 pkBatemanX3
  field_simp [hne]
  ring

/-! ### Suite 1: Stoichiometric BINODE Core Structure, Conservation, Gauge Symmetries & Softplus Failure -/

/-- **Suite 1 (`solution_binode_conservation_and_gauge`)**:
    Establishes the fundamental structural, invariance, and boundary-positivity theorems for
    BINODEs `dXhat/dt = W V(Xhat; Theta)` (Eqs. 1-5, 7; Secs. 2.1, 3, 4.1-4.2):
    1. Exact left-kernel conservation: `W^T c = 0` implies `d(c^T X)/dt = 0` and
       `c^T X(t) = c^T X(0)` for every trajectory and arbitrary NNP weights `Theta`.
    2. Converse necessity: invariance of `c^T X` for all nonnegative rate vectors `v >= 0`
       forces `W^T c = 0`.
    3. Diagonal positive scaling gauge `(W D^{-1}, D V)` preserves vector field, rate
       nonnegativity/positivity, stoichiometric sparsity, and nonnegativity of the rollout
       MSE loss `L(Theta, W)`.
    4. Process permutation gauge `(W P_sigma, P_sigma^{-1} V)` and general invertible `GL_k`
       gauge `(W G^{-1}, G V)` leave the ODE vector field identically unchanged.
    5. **Verbatim Erratum 3 (Softplus Positive-Orthant Invariance Failure)**: Because
       `softplus(z) = ln(1 + exp z) > 0` for all `z : R`, any species `i_0` with
       `W_{i_0, j} <= 0` and at least one `W_{i_0, j_0} < 0` has strictly negative derivative
       at `x_{i_0} = 0` for EVERY network parameter vector, driving trajectories strictly into
       unphysical negative concentrations in finite time.
    6. **Exact Repaired Nagumo BINODE**: Boundary-factorized rates `nagumoRates W Vraw x`
       satisfy the inward-pointing Nagumo condition `dx_{i_0}/dt >= 0` at every boundary face
       `x_{i_0} = 0` of `R_{>=0}^n`. -/
theorem solution_binode_conservation_and_gauge :
    -- (1) Exact left-kernel conservation along any BINODE trajectory
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (V : (Fin n → ℝ) → Fin k → ℝ)
      (c : Fin n → ℝ) (X : ℝ → Fin n → ℝ),
      IsLeftKernel W c →
      (∀ t i, HasDerivAt (fun s => X s i) (matVecMul W (V (X t)) i) t) →
      (∀ t, HasDerivAt (fun s => linearMoiety c (X s)) 0 t) ∧
      (∀ t, linearMoiety c (X t) = linearMoiety c (X 0))) ∧
    -- (2) Converse necessity of left-kernel condition on nonnegative fluxes
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (c : Fin n → ℝ),
      (∀ v : Fin k → ℝ, (∀ j, 0 ≤ v j) → linearMoiety c (matVecMul W v) = 0) →
      IsLeftKernel W c) ∧
    -- (3) Diagonal positive scaling gauge invariance + loss nonnegativity
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (V : (Fin n → ℝ) → Fin k → ℝ) (d : Fin k → ℝ),
      (∀ j, 0 < d j) →
      (∀ x, matVecMul (scaleWeights W d) (scaleRates V d x) = matVecMul W (V x)) ∧
      (∀ x, (∀ j, 0 < V x j) → ∀ j, 0 < scaleRates V d x j) ∧
      (∀ i j, scaleWeights W d i j = 0 ↔ W i j = 0)) ∧
    (∀ {n B H : ℕ} (pred obs : Fin B → Fin H → Fin n → ℝ),
      0 ≤ rolloutMSELoss pred obs) ∧
    -- (4) Permutation & general GL_k mixing gauge invariance
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (V : (Fin n → ℝ) → Fin k → ℝ)
      (σ : Equiv.Perm (Fin k)) (x : Fin n → ℝ),
      matVecMul (permuteWeights W σ) (permuteRates V σ x) = matVecMul W (V x)) ∧
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (G Ginv : Fin k → Fin k → ℝ) (v : Fin k → ℝ),
      (∀ j l, matMatMul Ginv G j l = if j = l then 1 else 0) →
      matVecMul (matMatMul W Ginv) (matVecMul G v) = matVecMul W v) ∧
    -- (5) Verbatim Erratum 3: Softplus positivity violation & finite-time negative escape
    (∀ z : ℝ, 0 < softplus z) ∧
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (z : Fin k → ℝ) (i0 : Fin n),
      (∀ j, W i0 j ≤ 0) → (∃ j0, W i0 j0 < 0) →
      matVecMul W (fun j => softplus (z j)) i0 < 0) ∧
    (∀ (X : ℝ → ℝ) (t0 d : ℝ),
      X t0 = 0 → HasDerivAt X d t0 → d < 0 →
      ∃ δ > 0, ∀ t, t0 < t → t < t0 + δ → X t < 0) ∧
    -- (6) Repaired boundary-factorized Nagumo BINODE preserves inward-pointing boundary tangency
    (∀ {n k : ℕ} (W : Fin n → Fin k → ℝ) (Vraw : (Fin n → ℝ) → Fin k → ℝ)
      (x : Fin n → ℝ) (i0 : Fin n),
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ Vraw x j) → x i0 = 0 →
      0 ≤ matVecMul W (nagumoRates W Vraw x) i0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Left-kernel conservation
    intro n k W V c X hker hODE
    have hderiv : ∀ t, HasDerivAt (fun s => linearMoiety c (X s)) 0 t := by
      intro t
      have hd := hasDerivAt_linearMoiety c X (matVecMul W (V (X t))) t (hODE t)
      have hzero : linearMoiety c (matVecMul W (V (X t))) = 0 := by
        rw [linearMoiety_matVecMul]
        exact Finset.sum_eq_zero fun j _ => by rw [hker j, zero_mul]
      rwa [hzero] at hd
    refine ⟨hderiv, fun t => ?_⟩
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  · -- (2) Converse necessity
    intro n k W c hall j
    let e : Fin k → ℝ := fun l => if l = j then 1 else 0
    have he_nn : ∀ l, 0 ≤ e l := fun l => by
      dsimp [e]; split_ifs <;> norm_num
    have h0 := hall e he_nn
    rw [linearMoiety_matVecMul] at h0
    have hsum : (∑ l : Fin k, (∑ i : Fin n, c i * W i l) * e l) = ∑ i : Fin n, c i * W i j := by
      dsimp [e]
      simp [Finset.sum_ite_eq']
    linarith
  · -- (3) Diagonal positive scaling gauge
    intro n k W V d hd
    refine ⟨?_, ?_, ?_⟩
    · intro x
      ext i
      unfold matVecMul scaleWeights scaleRates
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : d j ≠ 0 := ne_of_gt (hd j)
      field_simp [hne]
    · intro x hV j
      exact mul_pos (hd j) (hV j)
    · intro i j
      unfold scaleWeights
      have hne : d j ≠ 0 := ne_of_gt (hd j)
      simp [div_eq_zero_iff, hne]
  · -- Loss nonnegativity
    intro n B H pred obs
    unfold rolloutMSELoss
    have h1 : 0 ≤ (1 : ℝ) / ((B : ℝ) * (H : ℝ)) := by positivity
    have h2 : 0 ≤ ∑ b : Fin B, ∑ h : Fin H, ∑ i : Fin n, (pred b h i - obs b h i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg h1 h2
  · -- (4a) Permutation gauge
    intro n k W V σ x
    ext i
    unfold matVecMul permuteWeights permuteRates
    exact Equiv.sum_comp σ (fun j => W i j * V x j)
  · -- (4b) GL_k mixing gauge
    intro n k W G Ginv v hinv
    ext i
    unfold matVecMul matMatMul
    calc
      ∑ j : Fin k, (∑ l : Fin k, W i l * Ginv l j) * ∑ m : Fin k, G j m * v m
          = ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k, (W i l * Ginv l j) * (G j m * v m) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ l : Fin k, ∑ j : Fin k, ∑ m : Fin k, (W i l * Ginv l j) * (G j m * v m) :=
            Finset.sum_comm
      _ = ∑ l : Fin k, ∑ m : Fin k, ∑ j : Fin k, W i l * ((Ginv l j * G j m) * v m) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ l : Fin k, ∑ m : Fin k, W i l * ((∑ j : Fin k, Ginv l j * G j m) * v m) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ l : Fin k, ∑ m : Fin k, W i l * ((if l = m then (1 : ℝ) else 0) * v m) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            have hlm := hinv l m
            unfold matMatMul at hlm
            rw [hlm]
      _ = ∑ l : Fin k, W i l * v l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp
  · -- (5a) Softplus strictly positive
    exact softplus_pos
  · -- (5b) Softplus negative boundary drift
    intro n k W z i0 hle ⟨j0, hlt⟩
    unfold matVecMul
    have hlt_sum : (∑ j : Fin k, W i0 j * softplus (z j)) < ∑ _j : Fin k, (0 : ℝ) :=
      Finset.sum_lt_sum
        (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hle j) (le_of_lt (softplus_pos (z j))))
        ⟨j0, Finset.mem_univ j0, mul_neg_of_neg_of_pos hlt (softplus_pos (z j0))⟩
    simpa using hlt_sum
  · -- (5c) Finite-time escape to negative state
    intro X t0 d h0 hd hd_neg
    exact finite_time_negative_escape h0 hd hd_neg
  · -- (6) Repaired Nagumo boundary-factorized BINODE
    intro n k W Vraw x i0 hx hV hx0
    unfold matVecMul nagumoRates
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hneg : W i0 j < 0
    · have hprod0 : (∏ i : Fin n, if W i j < 0 then x i else 1) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        simp [hneg, hx0]
      rw [hprod0, zero_mul, mul_zero]
    · have hWnn : 0 ≤ W i0 j := le_of_not_gt hneg
      have hprodnn : 0 ≤ ∏ i : Fin n, if W i j < 0 then x i else 1 :=
        Finset.prod_nonneg fun i _ => by
          split_ifs
          · exact hx i
          · norm_num
      exact mul_nonneg hWnn (mul_nonneg hprodnn (hV j))

/-! ### Suite 2: S-System Log-Linearization, Standard Rate Laws & Tables 1/3 Verbatim Errata -/

/-- **Suite 2 (`solution_ssystem_and_ratelaw_errata`)**:
    Establishes S-system BINODE properties, standard biochemical rate-law properties, and
    **Verbatim Errata 1 & 2** in Tables 1 and 3:
    1. S-system BINODE embedding `W = [I_n | -I_n]` recovers Eq. (6) identically and has trivial
       left kernel `W^T c = 0 -> c = 0` (no stoichiometry-enforced conservation laws).
    2. Exact S-system log-linear steady-state equivalence `(G - H) ln x = ln(beta / alpha)`
       and unique positive steady state in 2D when `det(G - H) != 0`.
    3. Standard rate-law calculus: Michaelis-Menten half-maximality, Haldane strict unimodal
       maximum at `S* = sqrt(K_m K_i)` with `v(S*) < V_max` (proving non-monotonicity), Lin-Log
       negative-flux counterexample, and exact separable factorization & footnote-1 permutation
       symmetry of Fig. 3(a)'s 2D bisubstrate Michaelis-Menten benchmark.
    4. **Verbatim Erratum 1 (Table 1 Convenience Kinetics missing `-1`, lines 186-190)**:
       True Liebermeister-Klipp reduces to exact Michaelis-Menten at `P = 0`, whereas Table 1's
       printed formula yields `V_max S / (2 K_m^S + S)`, strictly smaller for all `S > 0`,
       doubling apparent `K_m^S`, and giving `V_max / 3` (ratio `2/3`) at `S = K_m^S`.
    5. **Verbatim Erratum 2 (Table 3 Reversible Hill, Competitive Inhibition, Holling Type I)**:
       (2a) Table 3 line 807's "Reversible Hill" is strictly positive for all `S > 0, P >= 0`
       and `0` at `S = 0, P > 0` (never reverses) and product-activated at `h = 2`, whereas
       repaired Hofmeyr-Cornish-Bowden satisfies exact thermodynamic sign trichotomy around
       `P = K_eq S`; (2b) Table 3 line 794 misdefines `K_m^P` since `v(S, K_m^P)/v(S, 0) > 1/2`
       for all `S > 0` (true `IC50 = K_m^P (1 + S/K_m)`); (2c) Holling Type I `a T_s X P` is
       identically symmetric in `(X, P)`, refuting Table 3 line 823's `Symmetric: no`. -/
theorem solution_ssystem_and_ratelaw_errata :
    -- (1) S-system BINODE embedding & trivial left kernel
    (∀ {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ),
      matVecMul (sSystemWeight n) (sSystemRates p x) = sSystemRHS p x) ∧
    (∀ {n : ℕ} (c : Fin n → ℝ), IsLeftKernel (sSystemWeight n) c → c = 0) ∧
    -- (2) Exact S-system log-linear steady-state equivalence & 2D unique positive steady state
    (∀ {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ),
      (∀ j, 0 < x j) →
      ∀ i, sSystemRHS p x i = 0 ↔
        (∑ j : Fin n, (p.g i j - p.h i j) * Real.log (x j)) = Real.log (p.β i / p.α i)) ∧
    (∀ (p : SSystemParams 2),
      (p.g 0 0 - p.h 0 0) * (p.g 1 1 - p.h 1 1) -
        (p.g 0 1 - p.h 0 1) * (p.g 1 0 - p.h 1 0) ≠ 0 →
      ∃! x : Fin 2 → ℝ, (∀ j, 0 < x j) ∧ (∀ i, sSystemRHS p x i = 0)) ∧
    -- (3) Michaelis-Menten, Haldane unimodal maximum, Lin-Log negativity, Fig. 3a factorization
    (∀ Vmax Km : ℝ, 0 < Vmax → 0 < Km → michaelisMenten Vmax Km Km = Vmax / 2) ∧
    (∀ Vmax Km Ki : ℝ, 0 < Vmax → 0 < Km → 0 < Ki →
      let Sstar := Real.sqrt (Km * Ki)
      0 < Sstar ∧
      haldaneRate Vmax Km Ki Sstar = Vmax / (1 + 2 * Real.sqrt (Km / Ki)) ∧
      haldaneRate Vmax Km Ki Sstar < Vmax ∧
      (∀ S, 0 < S → haldaneRate Vmax Km Ki S ≤ haldaneRate Vmax Km Ki Sstar) ∧
      (∀ S, 0 < S → S ≠ Sstar → haldaneRate Vmax Km Ki S < haldaneRate Vmax Km Ki Sstar)) ∧
    (∀ J0 e e0 eps x0 : ℝ, 0 < J0 → 0 < e → 0 < e0 → 0 < eps → 0 < x0 →
      let xNeg := x0 * Real.exp (-2 / eps)
      0 < xNeg ∧ linLogRate J0 e e0 eps xNeg x0 = -(J0 * (e / e0)) ∧
      linLogRate J0 e e0 eps xNeg x0 < 0) ∧
    (∀ x1 x2 : ℝ, 0 ≤ x1 → 0 ≤ x2 →
      fig3aBisubstrate x1 x2 = separableBisubstrate ((3 : ℝ) / 2) ((9 : ℝ) / 10) x1 x2) ∧
    (∀ K1 K2 x1 x2 : ℝ, separableBisubstrate K1 K2 x1 x2 = separableBisubstrate K2 K1 x2 x1) ∧
    -- (4) Verbatim Erratum 1: Convenience Kinetics missing `-1` (Table 1 lines 186-190)
    (∀ Vmax KmS KmP S : ℝ, 0 < Vmax → 0 < KmS → 0 < KmP → 0 < S →
      convenienceTrue Vmax KmS KmP S 0 = michaelisMenten Vmax KmS S ∧
      conveniencePrinted Vmax KmS KmP S 0 = michaelisMenten Vmax (2 * KmS) S ∧
      conveniencePrinted Vmax KmS KmP S 0 < convenienceTrue Vmax KmS KmP S 0 ∧
      conveniencePrinted Vmax KmS KmP KmS 0 = Vmax / 3 ∧
      conveniencePrinted Vmax KmS KmP KmS 0 / convenienceTrue Vmax KmS KmP KmS 0 = (2 : ℝ) / 3) ∧
    -- (5) Verbatim Erratum 2a: Reversible Hill unidirectionality vs Hofmeyr-Cornish-Bowden repair
    (∀ Vmax KmS KmP Keq h : ℝ, 0 < Vmax → 0 < KmS → 0 < KmP → 0 < Keq → 0 < h →
      (∀ S P, 0 < S → 0 ≤ P → 0 < revHillPrinted Vmax KmS KmP h S P) ∧
      (∀ P, 0 < P → revHillPrinted Vmax KmS KmP h 0 P = 0) ∧
      (∀ S P, 0 ≤ S → 0 ≤ P → 0 < S + P →
        (0 < revHillRepaired Vmax KmS KmP Keq h S P ↔ P < Keq * S) ∧
        (revHillRepaired Vmax KmS KmP Keq h S P = 0 ↔ P = Keq * S) ∧
        (revHillRepaired Vmax KmS KmP Keq h S P < 0 ↔ Keq * S < P)) ∧
      revHillPrinted Vmax KmS KmP 2 (KmS / 4) 0 <
        revHillPrinted Vmax KmS KmP 2 (KmS / 4) (KmP / 2)) ∧
    -- (6) Verbatim Erratum 2b & 2c: Competitive inhibition K_m^P & Holling Type I symmetry
    (∀ Vmax Km KmP S : ℝ, 0 < Vmax → 0 < Km → 0 < KmP → 0 < S →
      compProductInhib Vmax Km KmP S KmP / compProductInhib Vmax Km KmP S 0 =
        (S + Km) / (S + 2 * Km) ∧
      (1 : ℝ) / 2 < compProductInhib Vmax Km KmP S KmP / compProductInhib Vmax Km KmP S 0 ∧
      compProductInhib Vmax Km KmP S (KmP * (1 + S / Km)) =
        compProductInhib Vmax Km KmP S 0 / 2) ∧
    (∀ a Ts X P : ℝ, hollingTypeI a Ts X P = hollingTypeI a Ts P X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) S-system BINODE embedding
    intro n p x
    ext i
    unfold matVecMul sSystemWeight sSystemRates sSystemRHS
    let j1 : Fin (2 * n) := ⟨i.val, by omega⟩
    let j2 : Fin (2 * n) := ⟨i.val + n, by omega⟩
    have hne12 : j1 ≠ j2 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [j1, j2] at hv
      omega
    have hsum :
        (∑ j : Fin (2 * n),
          (if (j : ℕ) = (i : ℕ) then (1 : ℝ)
            else if (j : ℕ) = (i : ℕ) + n then -1 else 0) *
          (if hj : (j : ℕ) < n then sSystemProd p x ⟨j, hj⟩
            else sSystemDeg p x ⟨(j : ℕ) - n, by omega⟩)) =
        sSystemProd p x i - sSystemDeg p x i := by
      rw [Finset.sum_eq_add j1 j2 hne12]
      · have hlti : (i : ℕ) < n := i.isLt
        have hni : ¬ ((i : ℕ) + n < n) := by omega
        have hneq : (i : ℕ) + n ≠ (i : ℕ) := by omega
        change (if (i : ℕ) = (i : ℕ) then (1 : ℝ)
            else if (i : ℕ) = (i : ℕ) + n then -1 else 0) *
            (if hj : (i : ℕ) < n then sSystemProd p x ⟨i, hj⟩
              else sSystemDeg p x ⟨(i : ℕ) - n, by omega⟩) +
          (if (i : ℕ) + n = (i : ℕ) then (1 : ℝ)
            else if (i : ℕ) + n = (i : ℕ) + n then -1 else 0) *
            (if hj : (i : ℕ) + n < n then sSystemProd p x ⟨(i : ℕ) + n, hj⟩
              else sSystemDeg p x ⟨(i : ℕ) + n - n, by omega⟩) =
          sSystemProd p x i - sSystemDeg p x i
        rw [if_pos rfl, dif_pos hlti, if_neg hneq, if_pos rfl, dif_neg hni]
        have hi1 : (⟨i.val, hlti⟩ : Fin n) = i := Fin.eta i hlti
        have hi2 : (⟨i.val + n - n, by omega⟩ : Fin n) = i := by ext; simp
        rw [hi1, hi2]
        ring
      · intro j _ hj
        have hne1 : (j : ℕ) ≠ (i : ℕ) := fun h => hj.1 (Fin.ext h)
        have hne2 : (j : ℕ) ≠ (i : ℕ) + n := fun h => hj.2 (Fin.ext h)
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ j1) h
      · intro h; exact absurd (Finset.mem_univ j2) h
    exact hsum
  · -- (1b) S-system trivial left kernel
    intro n c hker
    ext i
    have hj := hker ⟨i.val, by omega⟩
    unfold sSystemWeight at hj
    have hsum : (∑ l : Fin n, c l * (if (i : ℕ) = (l : ℕ) then (1 : ℝ)
        else if (i : ℕ) = (l : ℕ) + n then -1 else 0)) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        have hne1 : (i : ℕ) ≠ (l : ℕ) := fun h => hli (Fin.ext h.symm)
        have hne2 : (i : ℕ) ≠ (l : ℕ) + n := by omega
        simp [hne1, hne2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Pi.zero_apply]
    linarith
  · -- (2a) Exact log-linear steady-state equivalence
    intro n p x hx i
    exact sSystem_steady_iff_log p x hx i
  · -- (2b) 2D S-system unique positive steady state via Cramer's rule
    intro p hdet
    let a00 := p.g 0 0 - p.h 0 0
    let a01 := p.g 0 1 - p.h 0 1
    let a10 := p.g 1 0 - p.h 1 0
    let a11 := p.g 1 1 - p.h 1 1
    let b0 := Real.log (p.β 0 / p.α 0)
    let b1 := Real.log (p.β 1 / p.α 1)
    let det := a00 * a11 - a01 * a10
    have hdet' : det ≠ 0 := hdet
    let y0 := (b0 * a11 - a01 * b1) / det
    let y1 := (a00 * b1 - b0 * a10) / det
    let xStar : Fin 2 → ℝ := fun j => if j = 0 then Real.exp y0 else Real.exp y1
    refine ⟨xStar, ⟨?_, ?_⟩, ?_⟩
    · intro j
      fin_cases j <;> simp [xStar, Real.exp_pos]
    · intro i
      have hxpos : ∀ j : Fin 2, 0 < xStar j := fun j => by
        fin_cases j <;> simp [xStar, Real.exp_pos]
      rw [sSystem_steady_iff_log p xStar hxpos i]
      fin_cases i
      · simp only [Fin.sum_univ_two, Fin.isValue, xStar, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, Real.log_exp]
        change a00 * y0 + a01 * y1 = b0
        have hdet'' : a00 * a11 - a01 * a10 ≠ 0 := hdet
        dsimp [y0, y1, det]
        field_simp [hdet'']
        ring
      · simp only [Fin.sum_univ_two, Fin.isValue, xStar, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, Real.log_exp]
        change a10 * y0 + a11 * y1 = b1
        have hdet'' : a00 * a11 - a01 * a10 ≠ 0 := hdet
        calc
          a10 * y0 + a11 * y1 = b1 * (a00 * a11 - a01 * a10) / (a00 * a11 - a01 * a10) := by
            dsimp [y0, y1, det]; ring
          _ = b1 := mul_div_cancel_right₀ b1 hdet''
    · intro x ⟨hxpos, hss⟩
      have h0 := (sSystem_steady_iff_log p x hxpos 0).mp (hss 0)
      have h1 := (sSystem_steady_iff_log p x hxpos 1).mp (hss 1)
      simp only [Fin.sum_univ_two, Fin.isValue] at h0 h1
      have hly0 : Real.log (x 0) = y0 := by
        dsimp [y0, det, a00, a01, a10, a11, b0, b1]
        have heq : det * Real.log (x 0) = b0 * a11 - a01 * b1 := by
          dsimp [det, a00, a01, a10, a11, b0, b1]
          linear_combination a11 * h0 - a01 * h1
        dsimp [det, a00, a01, a10, a11, b0, b1] at heq hdet'
        exact (eq_div_iff hdet').mpr (by linarith)
      have hly1 : Real.log (x 1) = y1 := by
        dsimp [y1, det, a00, a01, a10, a11, b0, b1]
        have heq : det * Real.log (x 1) = a00 * b1 - b0 * a10 := by
          dsimp [det, a00, a01, a10, a11, b0, b1]
          linear_combination a00 * h1 - a10 * h0
        dsimp [det, a00, a01, a10, a11, b0, b1] at heq hdet'
        exact (eq_div_iff hdet').mpr (by linarith)
      ext j
      fin_cases j
      · change x 0 = xStar 0
        dsimp [xStar]
        rw [← hly0, Real.exp_log (hxpos 0)]
      · change x 1 = xStar 1
        dsimp [xStar]
        rw [← hly1, Real.exp_log (hxpos 1)]
  · -- (3a) Michaelis-Menten half-maximal
    intro Vmax Km _ hKm
    unfold michaelisMenten
    have hne : Km ≠ 0 := ne_of_gt hKm
    field_simp [hne]
    ring
  · -- (3b) Haldane unimodal global maximum
    intro Vmax Km Ki hVmax hKm hKi Sstar
    have hSpos : 0 < Sstar := Real.sqrt_pos.mpr (mul_pos hKm hKi)
    have hSsq : Sstar ^ 2 = Km * Ki := Real.sq_sqrt (le_of_lt (mul_pos hKm hKi))
    have hrat_pos : 0 < Real.sqrt (Km / Ki) := Real.sqrt_pos.mpr (div_pos hKm hKi)
    have hK_eq : Km / Sstar = Real.sqrt (Km / Ki) := by
      have h1 : (Km / Sstar) ^ 2 = Km / Ki := by
        rw [div_pow, hSsq]
        field_simp [ne_of_gt hKm, ne_of_gt hKi]
      rw [← h1, Real.sqrt_sq (le_of_lt (div_pos hKm hSpos))]
    have hI_eq : Sstar / Ki = Real.sqrt (Km / Ki) := by
      have h1 : (Sstar / Ki) ^ 2 = Km / Ki := by
        rw [div_pow, hSsq]
        field_simp [ne_of_gt hKm, ne_of_gt hKi]
      rw [← h1, Real.sqrt_sq (le_of_lt (div_pos hSpos hKi))]
    have hval : haldaneRate Vmax Km Ki Sstar = Vmax / (1 + 2 * Real.sqrt (Km / Ki)) := by
      unfold haldaneRate
      have hden : Sstar * (1 + Sstar / Ki) + Km = Sstar * (1 + 2 * Real.sqrt (Km / Ki)) := by
        calc
          Sstar * (1 + Sstar / Ki) + Km =
              Sstar + Sstar * (Sstar / Ki) + Sstar * (Km / Sstar) := by
                field_simp [ne_of_gt hSpos]
          _ = Sstar + Sstar * Real.sqrt (Km / Ki) + Sstar * Real.sqrt (Km / Ki) := by
                rw [hI_eq, hK_eq]
          _ = Sstar * (1 + 2 * Real.sqrt (Km / Ki)) := by ring
      rw [hden]
      field_simp [ne_of_gt hSpos, ne_of_gt (by linarith : 0 < 1 + 2 * Real.sqrt (Km / Ki))]
    have hlt_Vmax : haldaneRate Vmax Km Ki Sstar < Vmax := by
      rw [hval, div_lt_iff₀ (by linarith : 0 < 1 + 2 * Real.sqrt (Km / Ki))]
      nlinarith
    have hrew : ∀ S, 0 < S → haldaneRate Vmax Km Ki S = Vmax / (1 + S / Ki + Km / S) := by
      intro S hS
      unfold haldaneRate
      have hneS : S ≠ 0 := ne_of_gt hS
      have hneKi : Ki ≠ 0 := ne_of_gt hKi
      have hden : S * (1 + S / Ki) + Km = S * (1 + S / Ki + Km / S) := by
        field_simp [hneS, hneKi]
      rw [hden]
      have hpos_d : 0 < 1 + S / Ki + Km / S := by positivity
      field_simp [hneS, ne_of_gt hpos_d]
    have hamgm : ∀ S, 0 < S → 2 * Real.sqrt (Km / Ki) ≤ S / Ki + Km / S := by
      intro S hS
      have hsq : 0 ≤ (Real.sqrt (S / Ki) - Real.sqrt (Km / S)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (S / Ki) * Real.sqrt (Km / S) = Real.sqrt (Km / Ki) := by
        rw [← Real.sqrt_mul (le_of_lt (div_pos hS hKi))]
        congr 1
        field_simp [ne_of_gt hS, ne_of_gt hKi]
      have hs1 : Real.sqrt (S / Ki) ^ 2 = S / Ki := Real.sq_sqrt (le_of_lt (div_pos hS hKi))
      have hs2 : Real.sqrt (Km / S) ^ 2 = Km / S := Real.sq_sqrt (le_of_lt (div_pos hKm hS))
      nlinarith
    refine ⟨hSpos, hval, hlt_Vmax, ?_, ?_⟩
    · intro S hS
      rw [hrew S hS, hval]
      exact div_le_div_of_nonneg_left (le_of_lt hVmax)
        (by linarith) (by linarith [hamgm S hS])
    · intro S hS hne
      rw [hrew S hS, hval]
      have hstrict : 2 * Real.sqrt (Km / Ki) < S / Ki + Km / S := by
        have hdiff_ne : Real.sqrt (S / Ki) - Real.sqrt (Km / S) ≠ 0 := by
          intro h0
          have heq : Real.sqrt (S / Ki) = Real.sqrt (Km / S) := sub_eq_zero.mp h0
          have hsqeq : S / Ki = Km / S := by
            have := congrArg (fun u => u ^ 2) heq
            rwa [Real.sq_sqrt (le_of_lt (div_pos hS hKi)),
                 Real.sq_sqrt (le_of_lt (div_pos hKm hS))] at this
          have hS2 : S ^ 2 = Km * Ki := by
            have := (div_eq_div_iff (ne_of_gt hKi) (ne_of_gt hS)).mp hsqeq
            nlinarith
          have : S = Sstar := by
            rw [← Real.sqrt_sq (le_of_lt hS), hS2]
          exact hne this
        have hsq : 0 < (Real.sqrt (S / Ki) - Real.sqrt (Km / S)) ^ 2 :=
          sq_pos_of_ne_zero hdiff_ne
        have hprod : Real.sqrt (S / Ki) * Real.sqrt (Km / S) = Real.sqrt (Km / Ki) := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos hS hKi))]
          congr 1
          field_simp [ne_of_gt hS, ne_of_gt hKi]
        have hs1 : Real.sqrt (S / Ki) ^ 2 = S / Ki := Real.sq_sqrt (le_of_lt (div_pos hS hKi))
        have hs2 : Real.sqrt (Km / S) ^ 2 = Km / S := Real.sq_sqrt (le_of_lt (div_pos hKm hS))
        nlinarith
      exact div_lt_div_of_pos_left hVmax (by linarith) (by linarith)
  · -- (3c) Lin-Log negative-flux breakdown
    intro J0 e e0 eps x0 hJ0 he he0 heps hx0 xNeg
    have hxpos : 0 < xNeg := mul_pos hx0 (Real.exp_pos _)
    have hval : linLogRate J0 e e0 eps xNeg x0 = -(J0 * (e / e0)) := by
      unfold linLogRate
      have hdiv : xNeg / x0 = Real.exp (-2 / eps) := by
        dsimp [xNeg]
        field_simp [ne_of_gt hx0]
      rw [hdiv, Real.log_exp]
      field_simp [ne_of_gt heps]
      ring
    refine ⟨hxpos, hval, ?_⟩
    rw [hval]
    exact neg_lt_zero.mpr (mul_pos hJ0 (div_pos he he0))
  · -- (3d) Fig. 3(a) exact separable factorization
    intro x1 x2 hx1 hx2
    unfold fig3aBisubstrate separableBisubstrate
    have hd1 : (3 : ℝ) / 2 + x1 ≠ 0 := by linarith
    have hd2 : (9 : ℝ) / 10 + x2 ≠ 0 := by linarith
    have hd3 : (27 : ℝ) / 20 + (9 : ℝ) / 10 * x1 + (3 : ℝ) / 2 * x2 + x1 * x2 ≠ 0 := by
      nlinarith
    field_simp [hd1, hd2, hd3]
    ring
  · -- (3e) Footnote 1 permutation symmetry of separable bisubstrate
    intro K1 K2 x1 x2
    unfold separableBisubstrate
    ring
  · -- (4) Verbatim Erratum 1: Convenience kinetics missing `-1`
    intro Vmax KmS KmP S hVmax hKmS hKmP hS
    have hneS : KmS ≠ 0 := ne_of_gt hKmS
    have htrue : convenienceTrue Vmax KmS KmP S 0 = michaelisMenten Vmax KmS S := by
      unfold convenienceTrue michaelisMenten
      rw [zero_div]
      have hden : 1 + S / KmS + (1 + 0) - 1 = (S + KmS) / KmS := by
        field_simp [hneS]; ring
      have hd2 : S + KmS ≠ 0 := by linarith
      rw [hden]
      field_simp [hneS, hd2]
    have hprint : conveniencePrinted Vmax KmS KmP S 0 = michaelisMenten Vmax (2 * KmS) S := by
      unfold conveniencePrinted michaelisMenten
      rw [zero_div]
      have hd1 : 1 + S / KmS + (1 + 0) ≠ 0 := by
        have : 0 < S / KmS := div_pos hS hKmS
        linarith
      have hd2 : S + 2 * KmS ≠ 0 := by linarith
      field_simp [hneS, hd1, hd2]
      ring
    have hlt : conveniencePrinted Vmax KmS KmP S 0 < convenienceTrue Vmax KmS KmP S 0 := by
      rw [hprint, htrue]
      unfold michaelisMenten
      exact div_lt_div_of_pos_left (mul_pos hVmax hS) (by linarith) (by linarith)
    have hatKm : conveniencePrinted Vmax KmS KmP KmS 0 = Vmax / 3 := by
      unfold conveniencePrinted
      have hd1 : 1 + KmS / KmS + (1 + 0 / KmP) ≠ 0 := by
        rw [div_self hneS, zero_div]; norm_num
      field_simp [hneS, hd1]
      ring
    have htrueKm : convenienceTrue Vmax KmS KmP KmS 0 = Vmax / 2 := by
      unfold convenienceTrue
      have hd1 : 1 + KmS / KmS + (1 + 0 / KmP) - 1 ≠ 0 := by
        rw [div_self hneS]; norm_num
      field_simp [hneS, hd1]
      ring
    refine ⟨htrue, hprint, hlt, hatKm, ?_⟩
    rw [hatKm, htrueKm]
    field_simp [ne_of_gt hVmax]
  · -- (5) Verbatim Erratum 2a: Reversible Hill unidirectionality vs Hofmeyr-Cornish-Bowden
    intro Vmax KmS KmP Keq h hVmax hKmS hKmP hKeq hh
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S P hS hP
      unfold revHillPrinted
      have hu : 0 < S / KmS + P / KmP := by
        have h1 : 0 < S / KmS := div_pos hS hKmS
        have h2 : 0 ≤ P / KmP := div_nonneg hP (le_of_lt hKmP)
        linarith
      have hnum : 0 < Vmax * (S / KmS) * (S / KmS + P / KmP) ^ (h - 1) :=
        mul_pos (mul_pos hVmax (div_pos hS hKmS)) (Real.rpow_pos_of_pos hu (h - 1))
      have hden : 0 < 1 + (S / KmS + P / KmP) ^ h := by
        linarith [Real.rpow_pos_of_pos hu h]
      exact div_pos hnum hden
    · intro P _
      unfold revHillPrinted
      simp
    · intro S P hS hP hSP
      unfold revHillRepaired
      have hu : 0 < S / KmS + P / KmP := by
        by_cases hS0 : S = 0
        · subst hS0
          have hPpos : 0 < P := by linarith
          simpa using div_pos hPpos hKmP
        · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
          have h1 : 0 < S / KmS := div_pos hSpos hKmS
          have h2 : 0 ≤ P / KmP := div_nonneg hP (le_of_lt hKmP)
          linarith
      have hfac : 0 < Vmax * (S / KmS + P / KmP) ^ (h - 1) / (1 + (S / KmS + P / KmP) ^ h) :=
        div_pos (mul_pos hVmax (Real.rpow_pos_of_pos hu (h - 1)))
          (by linarith [Real.rpow_pos_of_pos hu h])
      have hrew :
          Vmax * ((S - P / Keq) / KmS) * (S / KmS + P / KmP) ^ (h - 1) /
            (1 + (S / KmS + P / KmP) ^ h) =
          ((S - P / Keq) / KmS) *
            (Vmax * (S / KmS + P / KmP) ^ (h - 1) / (1 + (S / KmS + P / KmP) ^ h)) := by ring
      rw [hrew]
      have hdiff_pos : 0 < (S - P / Keq) / KmS ↔ P < Keq * S := by
        rw [div_pos_iff_of_pos_right hKmS, sub_pos, div_lt_iff₀ hKeq]
        constructor <;> intro hc <;> linarith
      have hdiff_zero : (S - P / Keq) / KmS = 0 ↔ P = Keq * S := by
        rw [div_eq_zero_iff]
        simp only [ne_of_gt hKmS, or_false, sub_eq_zero, eq_div_iff (ne_of_gt hKeq)]
        constructor <;> intro hc <;> linarith
      have hdiff_neg : (S - P / Keq) / KmS < 0 ↔ Keq * S < P := by
        rw [div_neg_iff]
        have h1 : ¬ ((S - P / Keq) > 0 ∧ KmS < 0) := fun hc => absurd hc.2 (not_lt_of_gt hKmS)
        simp only [h1, false_or, hKmS, and_true, sub_neg, lt_div_iff₀ hKeq]
        constructor <;> intro hc <;> linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_pos_iff_of_pos_right hfac, hdiff_pos]
      · rw [mul_eq_zero]
        simp only [ne_of_gt hfac, or_false, hdiff_zero]
      · rw [mul_neg_iff]
        have h2 : ¬ ((S - P / Keq) / KmS > 0 ∧
            Vmax * (S / KmS + P / KmP) ^ (h - 1) / (1 + (S / KmS + P / KmP) ^ h) < 0) :=
          fun hc => absurd hc.2 (not_lt_of_gt hfac)
        simp only [h2, false_or, hfac, and_true, hdiff_neg]
    · -- Cooperative product activation at h = 2: u = 1/4 vs u = 3/4
      unfold revHillPrinted
      have hS : KmS / 4 / KmS = (1 : ℝ) / 4 := by field_simp [ne_of_gt hKmS]
      have hP : KmP / 2 / KmP = (1 : ℝ) / 2 := by field_simp [ne_of_gt hKmP]
      rw [hS, hP, zero_div, add_zero]
      have h1 : ((1 : ℝ) / 4) ^ ((2 : ℝ) - 1) = (1 : ℝ) / 4 := by norm_num
      have h2 : ((1 : ℝ) / 4) ^ (2 : ℝ) = (1 : ℝ) / 16 := by norm_num
      have h3 : ((1 : ℝ) / 4 + (1 : ℝ) / 2) ^ ((2 : ℝ) - 1) = (3 : ℝ) / 4 := by norm_num
      have h4 : ((1 : ℝ) / 4 + (1 : ℝ) / 2) ^ (2 : ℝ) = (9 : ℝ) / 16 := by norm_num
      rw [h1, h2, h3, h4]
      have hl : Vmax * ((1 : ℝ) / 4) * ((1 : ℝ) / 4) / (1 + (1 : ℝ) / 16) = Vmax * ((1 : ℝ) / 17) := by ring
      have hr : Vmax * ((1 : ℝ) / 4) * ((3 : ℝ) / 4) / (1 + (9 : ℝ) / 16) = Vmax * ((3 : ℝ) / 25) := by ring
      rw [hl, hr]
      linarith
  · -- (6a) Verbatim Erratum 2b: Competitive product inhibition K_m^P
    intro Vmax Km KmP S hVmax hKm hKmP hS
    unfold compProductInhib
    have hneKmP : KmP ≠ 0 := ne_of_gt hKmP
    have hneKm : Km ≠ 0 := ne_of_gt hKm
    have hneV : Vmax ≠ 0 := ne_of_gt hVmax
    have hneS : S ≠ 0 := ne_of_gt hS
    have hrat :
        (Vmax * S / (S + Km * (1 + KmP / KmP))) / (Vmax * S / (S + Km * (1 + 0 / KmP))) =
          (S + Km) / (S + 2 * Km) := by
      rw [div_self hneKmP, zero_div]
      have hd1 : S + Km * (1 + 1) ≠ 0 := by linarith
      have hd2 : S + Km * (1 + 0) ≠ 0 := by linarith
      have hd3 : S + 2 * Km ≠ 0 := by linarith
      field_simp [hneV, hneS, hd1, hd2, hd3]
      ring
    have hgt : (1 : ℝ) / 2 < (S + Km) / (S + 2 * Km) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hic50 :
        Vmax * S / (S + Km * (1 + KmP * (1 + S / Km) / KmP)) =
          Vmax * S / (S + Km * (1 + 0 / KmP)) / 2 := by
      have hd1 : S + Km * (1 + KmP * (1 + S / Km) / KmP) = 2 * (S + Km) := by
        field_simp [hneKmP, hneKm]
        ring
      have hd2 : S + Km * (1 + 0 / KmP) = S + Km := by ring
      rw [hd1, hd2]
      have hneSK : S + Km ≠ 0 := by linarith
      field_simp [hneSK]
    exact ⟨hrat, by rwa [hrat], hic50⟩
  · -- (6b) Verbatim Erratum 2c: Holling Type I symmetry
    intro a Ts X P
    unfold hollingTypeI
    ring

/-! ### Suite 3: Monod Bioreactor ODE, Exact First Integral & Exact BINODE Identifiability -/

/-- **Suite 3 (`solution_monod_bioreactor_analysis`)**:
    Complete analytical theory of the Monod bioreactor model (Sec. 4.1, Eqs. 8-12, Table 2):
    1. Exact stoichiometric equivalence between Eq. (8) and Eq. (11).
    2. Yield-weighted total mass dissipation `d(x_1 + Y x_2)/dt = -k_d x_1 <= 0`, giving global
       upper bound `x_1(t) + Y x_2(t) <= x_1(0) + Y x_2(0)` for all `t >= 0`.
    3. Discovery & exact conservation of the closed-form analytic first integral
       `H_bio(x_1, x_2) = x_1 + Y(1 - k_d/mu_max) x_2 - (Y k_d K_{x2}/mu_max) ln x_2` along
       every positive solution of Eq. (8).
    4. Exact peak biomass substrate threshold `x_2* = k_d K_{x2} / (mu_max - k_d)` (strict
       growth iff `x_2 > x_2*`, peak at `x_2 = x_2*`, decay iff `x_2 < x_2*`) and strict
       positive residual substrate lower bound `x_2 > exp(-mu_max H_0 / (Y k_d K_{x2})) > 0`.
    5. Exact Bioreactor BINODE structural identifiability (Eq. 12): trivial kernel
       `det(W_Bio) = -w_12 w_21 != 0`, gauge-invariance of yield `-w_11/w_21`, unique recovery
       of yield `Y` and all three combined process contributions from any two distinct substrate
       levels under the `NNP_2(x_1)` input mask, contrasted against softplus boundary escape
       `w_21 softplus(z_1(x_1, 0)) < 0` at `x_2 = 0`. -/
theorem solution_monod_bioreactor_analysis :
    -- (1) Exact stoichiometric equivalence (Eq. 8 = Eq. 11)
    (∀ (p : MonodParams) (x1 x2 : ℝ),
      matVecMul (monodStoich p) (monodProcessVec p x1 x2) 0 = monodMu p x2 * x1 - p.kd * x1 ∧
      matVecMul (monodStoich p) (monodProcessVec p x1 x2) 1 = -(1 / p.Y) * (monodMu p x2 * x1)) ∧
    -- (2) Yield-weighted mass dissipation & global upper bound
    (∀ (p : MonodParams) (x1 x2 : ℝ → ℝ),
      (∀ t, HasDerivAt x1 (monodMu p (x2 t) * x1 t - p.kd * x1 t) t) →
      (∀ t, HasDerivAt x2 (-(1 / p.Y) * (monodMu p (x2 t) * x1 t)) t) →
      (∀ t, HasDerivAt (fun s => x1 s + p.Y * x2 s) (-p.kd * x1 t) t) ∧
      ((∀ t, 0 ≤ x1 t) → ∀ t, 0 ≤ t → x1 t + p.Y * x2 t ≤ x1 0 + p.Y * x2 0)) ∧
    -- (3) Exact conservation of analytic first integral H_bio
    (∀ (p : MonodParams) (x1 x2 : ℝ → ℝ),
      (∀ t, 0 < x2 t) →
      (∀ t, HasDerivAt x1 (monodMu p (x2 t) * x1 t - p.kd * x1 t) t) →
      (∀ t, HasDerivAt x2 (-(1 / p.Y) * (monodMu p (x2 t) * x1 t)) t) →
      (∀ t, HasDerivAt (fun s => monodFirstIntegral p (x1 s) (x2 s)) 0 t) ∧
      (∀ t, monodFirstIntegral p (x1 t) (x2 t) = monodFirstIntegral p (x1 0) (x2 0))) ∧
    -- (4) Peak biomass threshold x_2* & strict positive residual substrate lower bound
    (∀ (p : MonodParams), p.kd < p.μMax →
      0 < monodCriticalSubstrate p ∧
      (∀ x1 x2, 0 < x1 → 0 ≤ x2 →
        (0 < monodMu p x2 * x1 - p.kd * x1 ↔ monodCriticalSubstrate p < x2) ∧
        (monodMu p x2 * x1 - p.kd * x1 = 0 ↔ x2 = monodCriticalSubstrate p) ∧
        (monodMu p x2 * x1 - p.kd * x1 < 0 ↔ x2 < monodCriticalSubstrate p)) ∧
      (∀ x1 x2 H0, 0 ≤ x1 → 0 < x2 → monodFirstIntegral p x1 x2 = H0 →
        Real.exp (-(p.μMax * H0 / (p.Y * p.kd * p.Kx2))) < x2)) ∧
    -- (5) Exact Bioreactor BINODE identifiability vs softplus boundary violation (Eq. 12)
    (∀ (w11 w12 w21 : ℝ), w12 ≠ 0 → w21 ≠ 0 →
      (∀ v : Fin 2 → ℝ, matVecMul (monodBinodeW w11 w12 w21) v = 0 → v = 0) ∧
      (∀ d : Fin 2 → ℝ, 0 < d 0 →
        -(scaleWeights (monodBinodeW w11 w12 w21) d 0 0) /
          (scaleWeights (monodBinodeW w11 w12 w21) d 1 0) = -(w11 / w21))) ∧
    (∀ (p : MonodParams) (w11 w12 w21 : ℝ)
      (nnp1 : ℝ → ℝ → ℝ) (nnp2 : ℝ → ℝ) (x1 x2a x2b : ℝ),
      w12 ≠ 0 → w21 ≠ 0 → 0 < x1 → 0 ≤ x2a → 0 ≤ x2b → x2a ≠ x2b →
      (w11 * nnp1 x1 x2a + w12 * nnp2 x1 = monodMu p x2a * x1 - p.kd * x1) →
      (w21 * nnp1 x1 x2a = -(1 / p.Y) * (monodMu p x2a * x1)) →
      (w11 * nnp1 x1 x2b + w12 * nnp2 x1 = monodMu p x2b * x1 - p.kd * x1) →
      (w21 * nnp1 x1 x2b = -(1 / p.Y) * (monodMu p x2b * x1)) →
      -(w11 / w21) = p.Y ∧
      w11 * nnp1 x1 x2a = monodMu p x2a * x1 ∧
      -(w12 * nnp2 x1) = p.kd * x1 ∧
      -(w21 * nnp1 x1 x2a) = (1 / p.Y) * (monodMu p x2a * x1)) ∧
    (∀ (w21 x1 : ℝ) (z1 : ℝ → ℝ → ℝ), w21 < 0 → w21 * softplus (z1 x1 0) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Stoichiometric equivalence
    intro p x1 x2
    constructor
    · unfold matVecMul monodStoich monodProcessVec; simp [Fin.sum_univ_two]; ring
    · unfold matVecMul monodStoich monodProcessVec; simp [Fin.sum_univ_two]
  · -- (2) Yield-weighted mass dissipation
    intro p x1 x2 hd1 hd2
    have hsum : ∀ t, HasDerivAt (fun s => x1 s + p.Y * x2 s) (-p.kd * x1 t) t := by
      intro t
      have h := (hd1 t).add ((hd2 t).const_mul p.Y)
      refine h.congr_deriv ?_
      have hYne : p.Y ≠ 0 := ne_of_gt p.Y_pos
      field_simp [hYne]
      ring
    refine ⟨hsum, fun hx1 t ht => ?_⟩
    have hanti : Antitone (fun s => x1 s + p.Y * x2 s) :=
      antitone_of_deriv_nonpos (fun s => (hsum s).differentiableAt) (fun s => by
        rw [(hsum s).deriv]
        nlinarith [p.kd_pos, hx1 s])
    exact hanti ht
  · -- (3) Analytic first integral H_bio conservation
    intro p x1 x2 hx2pos hd1 hd2
    have hderiv : ∀ t, HasDerivAt (fun s => monodFirstIntegral p (x1 s) (x2 s)) 0 t := by
      intro t
      have hlog : HasDerivAt (fun s => Real.log (x2 s))
          ((-(1 / p.Y) * (monodMu p (x2 t) * x1 t)) / x2 t) t :=
        (hd2 t).log (ne_of_gt (hx2pos t))
      have hlin : HasDerivAt (fun s => x1 s + p.Y * (1 - p.kd / p.μMax) * x2 s)
          ((monodMu p (x2 t) * x1 t - p.kd * x1 t) +
            p.Y * (1 - p.kd / p.μMax) * (-(1 / p.Y) * (monodMu p (x2 t) * x1 t))) t :=
        (hd1 t).add ((hd2 t).const_mul (p.Y * (1 - p.kd / p.μMax)))
      have hfull := hlin.sub (hlog.const_mul (p.Y * p.kd * p.Kx2 / p.μMax))
      refine hfull.congr_deriv ?_
      unfold monodMu
      have hYne : p.Y ≠ 0 := ne_of_gt p.Y_pos
      have hμne : p.μMax ≠ 0 := ne_of_gt p.μMax_pos
      have hx2ne : x2 t ≠ 0 := ne_of_gt (hx2pos t)
      have hden : x2 t + p.Kx2 ≠ 0 := by linarith [hx2pos t, p.Kx2_pos]
      field_simp [hYne, hμne, hx2ne, hden]
      ring
    refine ⟨hderiv, fun t => ?_⟩
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  · -- (4) Peak biomass threshold & residual substrate lower bound
    intro p hkd
    have hdiff : 0 < p.μMax - p.kd := sub_pos.mpr hkd
    have hxstar_pos : 0 < monodCriticalSubstrate p :=
      div_pos (mul_pos p.kd_pos p.Kx2_pos) hdiff
    refine ⟨hxstar_pos, ?_, ?_⟩
    · intro x1 x2 hx1 hx2
      have hden_pos : 0 < x2 + p.Kx2 := by linarith [p.Kx2_pos]
      have hfac :
          monodMu p x2 * x1 - p.kd * x1 =
            x1 * ((p.μMax - p.kd) * (x2 - monodCriticalSubstrate p)) / (x2 + p.Kx2) := by
        unfold monodMu monodCriticalSubstrate
        field_simp [ne_of_gt hden_pos, ne_of_gt hdiff]
        ring
      rw [hfac]
      have hc : 0 < x1 * (p.μMax - p.kd) / (x2 + p.Kx2) :=
        div_pos (mul_pos hx1 hdiff) hden_pos
      have hrew :
          x1 * ((p.μMax - p.kd) * (x2 - monodCriticalSubstrate p)) / (x2 + p.Kx2) =
            (x2 - monodCriticalSubstrate p) * (x1 * (p.μMax - p.kd) / (x2 + p.Kx2)) := by ring
      rw [hrew]
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_pos_iff_of_pos_right hc, sub_pos]
      · rw [mul_eq_zero]
        simp [ne_of_gt hc, sub_eq_zero]
      · constructor <;> intro h <;> nlinarith [hc]
    · intro x1 x2 H0 hx1 hx2 hH
      unfold monodFirstIntegral at hH
      have hlin_pos : 0 < p.Y * (1 - p.kd / p.μMax) * x2 := by
        have h1 : 0 < 1 - p.kd / p.μMax := by
          rw [sub_pos, div_lt_one p.μMax_pos]
          exact hkd
        exact mul_pos (mul_pos p.Y_pos h1) hx2
      have hc_pos : 0 < p.Y * p.kd * p.Kx2 / p.μMax :=
        div_pos (mul_pos (mul_pos p.Y_pos p.kd_pos) p.Kx2_pos) p.μMax_pos
      have hlog_gt : -(p.μMax * H0 / (p.Y * p.kd * p.Kx2)) < Real.log x2 := by
        have hlt : -(p.Y * p.kd * p.Kx2 / p.μMax) * Real.log x2 < H0 := by linarith
        have hgt : -H0 < (p.Y * p.kd * p.Kx2 / p.μMax) * Real.log x2 := by linarith
        have hdiv : -H0 / (p.Y * p.kd * p.Kx2 / p.μMax) < Real.log x2 :=
          (div_lt_iff₀' hc_pos).mpr hgt
        have hrew : -H0 / (p.Y * p.kd * p.Kx2 / p.μMax) =
            -(p.μMax * H0 / (p.Y * p.kd * p.Kx2)) := by
          field_simp [ne_of_gt p.μMax_pos, ne_of_gt p.Y_pos, ne_of_gt p.kd_pos, ne_of_gt p.Kx2_pos]
        rwa [← hrew]
      have hexp := Real.exp_lt_exp.mpr hlog_gt
      rwa [Real.exp_log hx2] at hexp
  · -- (5a) Bioreactor BINODE trivial kernel & yield gauge invariance
    intro w11 w12 w21 hw12 hw21
    refine ⟨?_, ?_⟩
    · intro v hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      unfold matVecMul monodBinodeW at h0 h1
      simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, zero_mul, add_zero] at h0 h1
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_left hw21
      rw [hv0, mul_zero, zero_add] at h0
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left hw12
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    · intro d hd0
      unfold scaleWeights monodBinodeW
      have hd0ne : d 0 ≠ 0 := ne_of_gt hd0
      field_simp [hd0ne, hw21]
  · -- (5b) Complete unique yield & process identifiability under NNP_2(x_1) mask
    intro p w11 w12 w21 nnp1 nnp2 x1 x2a x2b _ hw21 hx1 hx2a hx2b hne h1a h2a h1b h2b
    have hmu_ne : monodMu p x2a ≠ monodMu p x2b := by
      intro heq
      unfold monodMu at heq
      have hd1 : x2a + p.Kx2 ≠ 0 := by linarith [p.Kx2_pos]
      have hd2 : x2b + p.Kx2 ≠ 0 := by linarith [p.Kx2_pos]
      have hcross := (div_eq_div_iff hd1 hd2).mp heq
      have : p.μMax * p.Kx2 * (x2a - x2b) = 0 := by linarith
      have hpos : p.μMax * p.Kx2 ≠ 0 := ne_of_gt (mul_pos p.μMax_pos p.Kx2_pos)
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpos))
    have hsub1 : w11 * (nnp1 x1 x2a - nnp1 x1 x2b) = (monodMu p x2a - monodMu p x2b) * x1 := by
      linarith
    have hsub2 : w21 * (nnp1 x1 x2a - nnp1 x1 x2b) =
        -(1 / p.Y) * ((monodMu p x2a - monodMu p x2b) * x1) := by
      linarith
    have hdiff_ne : (monodMu p x2a - monodMu p x2b) * x1 ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hmu_ne) (ne_of_gt hx1)
    have hYeq : -(w11 / w21) = p.Y := by
      have hcomb : (w11 + p.Y * w21) * (nnp1 x1 x2a - nnp1 x1 x2b) = 0 := by
        have hYne : p.Y ≠ 0 := ne_of_gt p.Y_pos
        have hmul : p.Y * (w21 * (nnp1 x1 x2a - nnp1 x1 x2b)) =
            -((monodMu p x2a - monodMu p x2b) * x1) := by
          rw [hsub2]
          field_simp [hYne]
        linarith
      have hnnp_ne : nnp1 x1 x2a - nnp1 x1 x2b ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hsub2
        have hYne : p.Y ≠ 0 := ne_of_gt p.Y_pos
        have : (monodMu p x2a - monodMu p x2b) * x1 = 0 := by
          have := congrArg (fun u => -p.Y * u) hsub2
          field_simp [hYne] at this
          linarith
        exact hdiff_ne this
      have hw : w11 + p.Y * w21 = 0 := (mul_eq_zero.mp hcomb).resolve_right hnnp_ne
      field_simp [hw21]
      linarith
    have hp1 : w11 * nnp1 x1 x2a = monodMu p x2a * x1 := by
      have hw11 : w11 = -p.Y * w21 := by
        have := congrArg (fun u => -w21 * u) hYeq
        field_simp [hw21] at this
        linarith
      rw [hw11, show -p.Y * w21 * nnp1 x1 x2a = -p.Y * (w21 * nnp1 x1 x2a) by ring, h2a]
      field_simp [ne_of_gt p.Y_pos]
    have hp2 : -(w12 * nnp2 x1) = p.kd * x1 := by linarith
    have hp3 : -(w21 * nnp1 x1 x2a) = (1 / p.Y) * (monodMu p x2a * x1) := by linarith
    exact ⟨hYeq, hp1, hp2, hp3⟩
  · -- (5c) Softplus boundary violation at x_2 = 0
    intro w21 x1 z1 hw21
    exact mul_neg_of_neg_of_pos hw21 (softplus_pos (z1 x1 0))

/-! ### Suite 4: Lotka-Volterra Hamiltonian, Lyapunov Minimum & Additive Kernel Gauge -/

/-- **Suite 4 (`solution_lotka_volterra_hamiltonian_and_gauge`)**:
    Complete structural and identifiability analysis of the Lotka-Volterra model and BINODE
    (Sec. 4.2, Eqs. 13-16):
    1. Exact stoichiometric equivalence (Eq. 13 = Eq. 15) and unique strictly positive
       coexistence equilibrium `(delta/gamma, alpha/beta)`.
    2. Exact conservation of the Lotka-Volterra Hamiltonian `H_LV` along every positive
       trajectory of Eq. (13).
    3. Strict global Lyapunov minimum of `H_LV` on `R_{>0}^2` at `(delta/gamma, alpha/beta)`.
    4. **Positive Additive Kernel Gauge Non-Identifiability (Eq. 16)**: When
       `w_11, w_23 > 0` and `w_13, w_22 < 0`, the 1D kernel vector
       `u = (-w_13/w_11, -w_23/w_22, 1)` is strictly positive in all three components, so
       shifting `(NNP_1, NNP_2, NNP_3)` by `c * u` (`c > 0`) preserves the exact ODE vector
       field, exact input masks, AND strict positivity of all three NNPs.
    5. **Exact Converse Classification & Boundary-Anchor Gauge Fixing**: Under the Lotka-Volterra
       input masks, this 1-parameter constant kernel shift `c` is the ONLY additive ambiguity;
       imposing the boundary anchor `NNP_3(0, 0) = 0` uniquely forces `c = 0`. -/
theorem solution_lotka_volterra_hamiltonian_and_gauge :
    -- (1) Stoichiometric equivalence & unique positive equilibrium
    (∀ (p : LVParams) (x1 x2 : ℝ),
      matVecMul (lvStoich p) (lvProcessVec x1 x2) 0 = p.α * x1 - p.β * x1 * x2 ∧
      matVecMul (lvStoich p) (lvProcessVec x1 x2) 1 = p.γ * x1 * x2 - p.δ * x2) ∧
    (∀ (p : LVParams) (x1 x2 : ℝ), 0 < x1 → 0 < x2 →
      ((p.α * x1 - p.β * x1 * x2 = 0 ∧ p.γ * x1 * x2 - p.δ * x2 = 0) ↔
        (x1 = p.δ / p.γ ∧ x2 = p.α / p.β))) ∧
    -- (2) Exact Hamiltonian conservation along Eq. (13)
    (∀ (p : LVParams) (x1 x2 : ℝ → ℝ),
      (∀ t, 0 < x1 t) → (∀ t, 0 < x2 t) →
      (∀ t, HasDerivAt x1 (p.α * x1 t - p.β * x1 t * x2 t) t) →
      (∀ t, HasDerivAt x2 (p.γ * x1 t * x2 t - p.δ * x2 t) t) →
      (∀ t, HasDerivAt (fun s => lvHamiltonian p (x1 s) (x2 s)) 0 t) ∧
      (∀ t, lvHamiltonian p (x1 t) (x2 t) = lvHamiltonian p (x1 0) (x2 0))) ∧
    -- (3) Strict global Lyapunov minimum at coexistence equilibrium
    (∀ (p : LVParams) (x1 x2 : ℝ), 0 < x1 → 0 < x2 →
      lvHamiltonian p (p.δ / p.γ) (p.α / p.β) ≤ lvHamiltonian p x1 x2 ∧
      (lvHamiltonian p x1 x2 = lvHamiltonian p (p.δ / p.γ) (p.α / p.β) ↔
        x1 = p.δ / p.γ ∧ x2 = p.α / p.β)) ∧
    -- (4) Positive additive kernel gauge preserving vector field, input masks & positivity
    (∀ (w11 w13 w22 w23 c : ℝ) (n1 n2 : ℝ → ℝ) (n3 : ℝ → ℝ → ℝ),
      0 < w11 → w13 < 0 → w22 < 0 → 0 < w23 → 0 < c →
      let u1 := -w13 / w11
      let u2 := -w23 / w22
      0 < u1 ∧ 0 < u2 ∧
      ((∀ x1, 0 < n1 x1) → (∀ x2, 0 < n2 x2) → (∀ x1 x2, 0 < n3 x1 x2) →
        (∀ x1, 0 < n1 x1 + c * u1) ∧ (∀ x2, 0 < n2 x2 + c * u2) ∧
        (∀ x1 x2, 0 < n3 x1 x2 + c)) ∧
      (∀ x1 x2,
        matVecMul (lvBinodeW w11 w13 w22 w23)
          (fun j => match j with
            | ⟨0, _⟩ => n1 x1 + c * u1
            | ⟨1, _⟩ => n2 x2 + c * u2
            | ⟨2, _⟩ => n3 x1 x2 + c) =
        matVecMul (lvBinodeW w11 w13 w22 w23)
          (fun j => match j with
            | ⟨0, _⟩ => n1 x1
            | ⟨1, _⟩ => n2 x2
            | ⟨2, _⟩ => n3 x1 x2))) ∧
    -- (5) Converse exact classification & boundary-anchor gauge fixing
    (∀ (w11 w13 w22 w23 : ℝ) (n1 n2 m1 m2 : ℝ → ℝ) (n3 m3 : ℝ → ℝ → ℝ),
      w11 ≠ 0 → w13 ≠ 0 → w22 ≠ 0 → w23 ≠ 0 →
      (∀ x1 x2,
        w11 * m1 x1 + w13 * m3 x1 x2 = w11 * n1 x1 + w13 * n3 x1 x2 ∧
        w22 * m2 x2 + w23 * m3 x1 x2 = w22 * n2 x2 + w23 * n3 x1 x2) →
      (∃ c : ℝ, (∀ x1 x2, m3 x1 x2 - n3 x1 x2 = c) ∧
        (∀ x1, m1 x1 - n1 x1 = c * (-w13 / w11)) ∧
        (∀ x2, m2 x2 - n2 x2 = c * (-w23 / w22))) ∧
      (m3 0 0 = n3 0 0 →
        (∀ x1, m1 x1 = n1 x1) ∧ (∀ x2, m2 x2 = n2 x2) ∧ (∀ x1 x2, m3 x1 x2 = n3 x1 x2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Stoichiometric equivalence
    intro p x1 x2
    constructor <;> (unfold matVecMul lvStoich lvProcessVec; simp [Fin.sum_univ_three]; ring)
  · -- (1b) Unique positive equilibrium
    intro p x1 x2 hx1 hx2
    constructor
    · intro ⟨h1, h2⟩
      have hx2eq : x2 = p.α / p.β := by
        have hfac : x1 * (p.α - p.β * x2) = 0 := by linarith
        have h0 : p.α - p.β * x2 = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hx1)
        exact (eq_div_iff (ne_of_gt p.β_pos)).mpr (by linarith)
      have hx1eq : x1 = p.δ / p.γ := by
        have hfac : x2 * (p.γ * x1 - p.δ) = 0 := by linarith
        have h0 : p.γ * x1 - p.δ = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hx2)
        exact (eq_div_iff (ne_of_gt p.γ_pos)).mpr (by linarith)
      exact ⟨hx1eq, hx2eq⟩
    · intro ⟨hx1eq, hx2eq⟩
      subst hx1eq; subst hx2eq
      constructor
      · field_simp [ne_of_gt p.β_pos, ne_of_gt p.γ_pos]; ring
      · field_simp [ne_of_gt p.β_pos, ne_of_gt p.γ_pos]; ring
  · -- (2) Exact Hamiltonian conservation
    intro p x1 x2 hx1 hx2 hd1 hd2
    have hderiv : ∀ t, HasDerivAt (fun s => lvHamiltonian p (x1 s) (x2 s)) 0 t := by
      intro t
      have h1 := ((hd1 t).const_mul p.γ).sub
        (((hd1 t).log (ne_of_gt (hx1 t))).const_mul p.δ)
      have hfull : HasDerivAt (fun s => lvHamiltonian p (x1 s) (x2 s))
          (((p.γ * (p.α * x1 t - p.β * x1 t * x2 t) -
              p.δ * ((p.α * x1 t - p.β * x1 t * x2 t) / x1 t)) +
            p.β * (p.γ * x1 t * x2 t - p.δ * x2 t)) -
           p.α * ((p.γ * x1 t * x2 t - p.δ * x2 t) / x2 t)) t := by
        unfold lvHamiltonian
        exact (h1.add ((hd2 t).const_mul p.β)).sub
          (((hd2 t).log (ne_of_gt (hx2 t))).const_mul p.α)
      refine hfull.congr_deriv ?_
      field_simp [ne_of_gt (hx1 t), ne_of_gt (hx2 t)]
      ring
    refine ⟨hderiv, fun t => ?_⟩
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  · -- (3) Strict global Lyapunov minimum
    intro p x1 x2 hx1 hx2
    let x1s := p.δ / p.γ
    let x2s := p.α / p.β
    have hx1s : 0 < x1s := div_pos p.δ_pos p.γ_pos
    have hx2s : 0 < x2s := div_pos p.α_pos p.β_pos
    have hu1 : 0 < x1 / x1s := div_pos hx1 hx1s
    have hu2 : 0 < x2 / x2s := div_pos hx2 hx2s
    have hdiff :
        lvHamiltonian p x1 x2 - lvHamiltonian p x1s x2s =
          p.δ * ((x1 / x1s - 1) - Real.log (x1 / x1s)) +
          p.α * ((x2 / x2s - 1) - Real.log (x2 / x2s)) := by
      unfold lvHamiltonian
      rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx1s),
          Real.log_div (ne_of_gt hx2) (ne_of_gt hx2s)]
      dsimp [x1s, x2s]
      field_simp [ne_of_gt p.γ_pos, ne_of_gt p.β_pos, ne_of_gt p.δ_pos, ne_of_gt p.α_pos]
      ring
    have hle1 : 0 ≤ (x1 / x1s - 1) - Real.log (x1 / x1s) := by
      linarith [(log_le_sub_one_strict hu1).1]
    have hle2 : 0 ≤ (x2 / x2s - 1) - Real.log (x2 / x2s) := by
      linarith [(log_le_sub_one_strict hu2).1]
    refine ⟨by linarith [mul_nonneg (le_of_lt p.δ_pos) hle1, mul_nonneg (le_of_lt p.α_pos) hle2], ?_⟩
    constructor
    · intro heq
      have h0 :
          p.δ * ((x1 / x1s - 1) - Real.log (x1 / x1s)) +
          p.α * ((x2 / x2s - 1) - Real.log (x2 / x2s)) = 0 := by linarith
      have ht1 : p.δ * ((x1 / x1s - 1) - Real.log (x1 / x1s)) = 0 := by
        nlinarith [mul_nonneg (le_of_lt p.δ_pos) hle1, mul_nonneg (le_of_lt p.α_pos) hle2]
      have ht2 : p.α * ((x2 / x2s - 1) - Real.log (x2 / x2s)) = 0 := by linarith
      have hl1 : Real.log (x1 / x1s) = x1 / x1s - 1 := by
        have := (mul_eq_zero.mp ht1).resolve_left (ne_of_gt p.δ_pos)
        linarith
      have hl2 : Real.log (x2 / x2s) = x2 / x2s - 1 := by
        have := (mul_eq_zero.mp ht2).resolve_left (ne_of_gt p.α_pos)
        linarith
      have hr1 : x1 / x1s = 1 := (log_le_sub_one_strict hu1).2.mp hl1
      have hr2 : x2 / x2s = 1 := (log_le_sub_one_strict hu2).2.mp hl2
      exact ⟨(div_eq_one_iff_eq (ne_of_gt hx1s)).mp hr1,
             (div_eq_one_iff_eq (ne_of_gt hx2s)).mp hr2⟩
    · intro ⟨h1, h2⟩
      rw [h1, h2]
  · -- (4) Positive additive kernel gauge
    intro w11 w13 w22 w23 c n1 n2 n3 hw11 hw13 hw22 hw23 hc u1 u2
    have hu1 : 0 < u1 := div_pos (neg_pos.mpr hw13) hw11
    have hu2 : 0 < u2 := by
      dsimp [u2]
      rw [div_pos_iff]
      exact Or.inr ⟨neg_lt_zero.mpr hw23, hw22⟩
    refine ⟨hu1, hu2, ?_, ?_⟩
    · intro hn1 hn2 hn3
      exact ⟨fun x1 => add_pos (hn1 x1) (mul_pos hc hu1),
             fun x2 => add_pos (hn2 x2) (mul_pos hc hu2),
             fun x1 x2 => add_pos (hn3 x1 x2) hc⟩
    · intro x1 x2
      ext i
      fin_cases i
      · unfold matVecMul lvBinodeW
        simp only [Fin.sum_univ_three, zero_mul, add_zero]
        dsimp [u1]
        field_simp [ne_of_gt hw11]
        ring
      · unfold matVecMul lvBinodeW
        simp only [Fin.sum_univ_three, zero_mul, zero_add]
        dsimp [u2]
        field_simp [ne_of_lt hw22]
        ring
  · -- (5) Converse exact classification & boundary-anchor gauge fixing
    intro w11 w13 w22 w23 n1 n2 m1 m2 n3 m3 hw11 hw13 hw22 hw23 heq
    have hd1 : ∀ x1 x2, m3 x1 x2 - n3 x1 x2 = -(w11 / w13) * (m1 x1 - n1 x1) := by
      intro x1 x2
      have h := (heq x1 x2).1
      field_simp [hw13]
      linarith
    have hd2 : ∀ x1 x2, m3 x1 x2 - n3 x1 x2 = -(w22 / w23) * (m2 x2 - n2 x2) := by
      intro x1 x2
      have h := (heq x1 x2).2
      field_simp [hw23]
      linarith
    let c := m3 0 0 - n3 0 0
    have hm3 : ∀ x1 x2, m3 x1 x2 - n3 x1 x2 = c := by
      intro x1 x2
      calc
        m3 x1 x2 - n3 x1 x2 = -(w11 / w13) * (m1 x1 - n1 x1) := hd1 x1 x2
        _ = m3 x1 0 - n3 x1 0 := (hd1 x1 0).symm
        _ = -(w22 / w23) * (m2 0 - n2 0) := hd2 x1 0
        _ = m3 0 0 - n3 0 0 := (hd2 0 0).symm
    have hm1 : ∀ x1, m1 x1 - n1 x1 = c * (-w13 / w11) := by
      intro x1
      have h := (heq x1 0).1
      have h3 := hm3 x1 0
      field_simp [hw11]
      linear_combination h - w13 * h3
    have hm2 : ∀ x2, m2 x2 - n2 x2 = c * (-w23 / w22) := by
      intro x2
      have h := (heq 0 x2).2
      have h3 := hm3 0 x2
      field_simp [hw22]
      linear_combination h - w23 * h3
    refine ⟨⟨c, hm3, hm1, hm2⟩, ?_⟩
    intro hanchor
    have hc0 : c = 0 := sub_eq_zero.mpr hanchor
    refine ⟨fun x1 => ?_, fun x2 => ?_, fun x1 x2 => ?_⟩
    · have := hm1 x1; rw [hc0, zero_mul] at this; linarith
    · have := hm2 x2; rw [hc0, zero_mul] at this; linarith
    · have := hm3 x1 x2; rw [hc0] at this; linarith

/-! ### Suite 5: Pharmacokinetics Bateman Solution, Peak, AUC & Erratum 4a-b -/

/-- **Suite 5 (`solution_pharmacokinetics_bateman_and_identifiability`)**:
    Complete analytical solution and identifiability audit of the single-dose compartmental
    pharmacokinetics model (Sec. 4.3, Eqs. 17-22):
    1. Exact stoichiometric total drug mass conservation `x_1 + x_2 + x_3 = D` via left-kernel
       vector `(1, 1, 1)` of `N_PK`.
    2. Complete closed-form Bateman solution verifying all 3 ODEs, initial conditions
       `(0, D, 0)`, exact conservation `x_1 + x_2 + x_3 = D`, strict positivity on `t > 0`, and
       asymptotic urinary clearance `(x_1, x_2, x_3) -> (0, 0, D)` as `t -> +infinity`.
    3. Exact time to peak plasma amount `T_max = ln(k_2/k_1)/(k_2 - k_1) > 0`, unimodality
       (`dx_1/dt > 0` on `(0, T_max)`, `0` at `T_max`, `< 0` on `(T_max, +infty)`), exact peak
       height `C_max = D (k_1/k_2)^{k_1/(k_2 - k_1)} < D`, and exact cumulative `AUC = D / k_1`.
    4. **Verbatim Erratum 4a (PK BINODE Mass-Conservation Failure, Eqs. 20-22)**: Decoupling
       `dxhat_1/dt = F(xhat)` from `-k_2 xhat_2` and `+k_1 xhat_1` breaks total drug conservation
       whenever `F != k_2 x_2 - k_1 x_1`, whereas a 2-NNP BINODE with stoichiometric matrix
       `N_PK` preserves `x_1 + x_2 + x_3 = const` identically for ALL network parameters.
    5. **Verbatim Erratum 4b (Infinite-Dimensional Single-Trajectory Non-Identifiability)**:
       For EVERY `phi : R -> R` with `phi 0 = 0`, `F_phi(x) = (k_2 x_2 - k_1 x_1) + phi(x_1 + x_2 + x_3 - D)`
       generates the EXACT SAME Bateman trajectory from `(0, D, 0)` (zero rollout loss!) despite
       arbitrary nonzero `x_3`-dependence (e.g., `phi(u) = k_1 u` eliminates `x_1` completely!).
       Observing two distinct doses `D_1 != D_2` uniquely restores affine identifiability. -/
theorem solution_pharmacokinetics_bateman_and_identifiability :
    -- (1) Stoichiometric left-kernel conservation
    IsLeftKernel pkStoich (fun _ => 1) ∧
    -- (2) Complete closed-form Bateman solution (ICs, ODEs, conservation, positivity, limits)
    (∀ p : PKParams,
      pkBatemanX1 p 0 = 0 ∧ pkBatemanX2 p 0 = p.D ∧ pkBatemanX3 p 0 = 0 ∧
      (∀ t, HasDerivAt (pkBatemanX1 p) (p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t) t) ∧
      (∀ t, HasDerivAt (pkBatemanX2 p) (-p.k2 * pkBatemanX2 p t) t) ∧
      (∀ t, HasDerivAt (pkBatemanX3 p) (p.k1 * pkBatemanX1 p t) t) ∧
      (∀ t, pkBatemanX1 p t + pkBatemanX2 p t + pkBatemanX3 p t = p.D) ∧
      (∀ t, 0 < t → 0 < pkBatemanX1 p t ∧ 0 < pkBatemanX2 p t ∧ 0 < pkBatemanX3 p t) ∧
      Tendsto (pkBatemanX1 p) atTop (𝓝 0) ∧
      Tendsto (pkBatemanX2 p) atTop (𝓝 0) ∧
      Tendsto (pkBatemanX3 p) atTop (𝓝 p.D)) ∧
    -- (3) Exact T_max, unimodality, C_max < D, and exact AUC = D / k_1
    (∀ p : PKParams,
      0 < pkTmax p ∧
      HasDerivAt (pkBatemanX1 p) 0 (pkTmax p) ∧
      (∀ t, t < pkTmax p → 0 < p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t) ∧
      (∀ t, pkTmax p < t → p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t < 0) ∧
      pkBatemanX1 p (pkTmax p) = pkCmax p ∧
      pkCmax p < p.D ∧
      (∀ t, HasDerivAt (fun s => pkBatemanX3 p s / p.k1) (pkBatemanX1 p t) t) ∧
      Tendsto (fun s => pkBatemanX3 p s / p.k1) atTop (𝓝 (p.D / p.k1))) ∧
    -- (4) Verbatim Erratum 4a: PK BINODE conservation violation vs N_PK stoichiometric repair
    (∀ (p : PKParams) (F : ℝ → ℝ → ℝ → ℝ) (x1 x2 x3 : ℝ → ℝ),
      (∀ t, HasDerivAt x1 (F (x1 t) (x2 t) (x3 t)) t) →
      (∀ t, HasDerivAt x2 (-p.k2 * x2 t) t) →
      (∀ t, HasDerivAt x3 (p.k1 * x1 t) t) →
      ∀ t, HasDerivAt (fun s => x1 s + x2 s + x3 s)
        (F (x1 t) (x2 t) (x3 t) - (p.k2 * x2 t - p.k1 * x1 t)) t) ∧
    (∀ (V : (Fin 3 → ℝ) → Fin 2 → ℝ) (X : ℝ → Fin 3 → ℝ),
      (∀ t i, HasDerivAt (fun s => X s i) (matVecMul pkStoich (V (X t)) i) t) →
      ∀ t, X t 0 + X t 1 + X t 2 = X 0 0 + X 0 1 + X 0 2) ∧
    -- (5) Verbatim Erratum 4b: Infinite-dimensional single-trajectory non-identifiability & multi-dose repair
    (∀ (p : PKParams) (φ : ℝ → ℝ), φ 0 = 0 →
      let Fφ := fun x1 x2 x3 => (p.k2 * x2 - p.k1 * x1) + φ (x1 + x2 + x3 - p.D)
      ∀ t, HasDerivAt (pkBatemanX1 p)
        (Fφ (pkBatemanX1 p t) (pkBatemanX2 p t) (pkBatemanX3 p t)) t) ∧
    (∀ (p : PKParams) (a1 a2 a3 b D1 D2 : ℝ), D1 ≠ D2 →
      (∀ x1 x2 x3, x1 + x2 + x3 = D1 →
        a1 * x1 + a2 * x2 + a3 * x3 + b = p.k2 * x2 - p.k1 * x1) →
      (∀ x1 x2 x3, x1 + x2 + x3 = D2 →
        a1 * x1 + a2 * x2 + a3 * x3 + b = p.k2 * x2 - p.k1 * x1) →
      a1 = -p.k1 ∧ a2 = p.k2 ∧ a3 = 0 ∧ b = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Left kernel of pkStoich
    intro j
    fin_cases j <;> (unfold pkStoich; simp [Fin.sum_univ_three])
  · -- (2) Complete closed-form Bateman solution
    intro p
    have hne : p.k2 - p.k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.k_ne)
    have hIC1 : pkBatemanX1 p 0 = 0 := by unfold pkBatemanX1; simp
    have hIC2 : pkBatemanX2 p 0 = p.D := by unfold pkBatemanX2; simp
    have hIC3 : pkBatemanX3 p 0 = 0 := by
      unfold pkBatemanX3
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hne]
      ring
    have hexp_lim : ∀ {r : ℝ}, 0 < r → Tendsto (fun t => Real.exp (-r * t)) atTop (𝓝 0) := by
      intro r hr
      have hneg : Tendsto (fun t => -r * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
      exact Real.tendsto_exp_atBot.comp hneg
    have hlim1 : Tendsto (pkBatemanX1 p) atTop (𝓝 0) := by
      unfold pkBatemanX1
      have h := ((hexp_lim p.k1_pos).sub (hexp_lim p.k2_pos)).const_mul
        (p.D * (p.k2 / (p.k2 - p.k1)))
      simpa using h
    have hlim2 : Tendsto (pkBatemanX2 p) atTop (𝓝 0) := by
      unfold pkBatemanX2
      simpa using (hexp_lim p.k2_pos).const_mul p.D
    have hlim3 : Tendsto (pkBatemanX3 p) atTop (𝓝 p.D) := by
      have heq : pkBatemanX3 p = fun t => p.D - pkBatemanX1 p t - pkBatemanX2 p t := by
        ext t; linarith [pkBateman_mass_sum p t]
      rw [heq]
      have h := ((tendsto_const_nhds (x := p.D)).sub hlim1).sub hlim2
      simpa using h
    have hpos : ∀ t, 0 < t → 0 < pkBatemanX1 p t ∧ 0 < pkBatemanX2 p t ∧ 0 < pkBatemanX3 p t := by
      intro t ht
      have hx2 : 0 < pkBatemanX2 p t := mul_pos p.D_pos (Real.exp_pos _)
      have hx1 : 0 < pkBatemanX1 p t := by
        unfold pkBatemanX1
        rcases lt_or_gt_of_ne p.k_ne with hlt | hgt
        · have h1 : 0 < p.k2 - p.k1 := sub_pos.mpr hlt
          have h2 : -p.k2 * t < -p.k1 * t := by nlinarith
          have h3 : 0 < Real.exp (-p.k1 * t) - Real.exp (-p.k2 * t) :=
            sub_pos.mpr (Real.exp_lt_exp.mpr h2)
          exact mul_pos (mul_pos p.D_pos (div_pos p.k2_pos h1)) h3
        · have h1 : p.k2 - p.k1 < 0 := sub_neg.mpr hgt
          have h2 : -p.k1 * t < -p.k2 * t := by nlinarith
          have h3 : Real.exp (-p.k1 * t) - Real.exp (-p.k2 * t) < 0 :=
            sub_neg.mpr (Real.exp_lt_exp.mpr h2)
          exact mul_pos_of_neg_of_neg
            (mul_neg_of_pos_of_neg p.D_pos (div_neg_of_pos_of_neg p.k2_pos h1)) h3
      have hx3 : 0 < pkBatemanX3 p t := by
        -- Use strict positivity of pkBatemanX3' = k1 * x1 > 0 on (0, t]
        have hstrict : StrictMonoOn (pkBatemanX3 p) (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici 0)
          · exact (continuous_iff_continuousAt.mpr
              (fun s => (pkBatemanX3_hasDeriv p s).differentiableAt.continuousAt)).continuousOn
          · intro s hs
            rw [interior_Ici] at hs
            have hs' : 0 < s := hs
            rw [(pkBatemanX3_hasDeriv p s).deriv]
            have hx1s : 0 < pkBatemanX1 p s := by
              unfold pkBatemanX1
              rcases lt_or_gt_of_ne p.k_ne with hlt | hgt
              · exact mul_pos (mul_pos p.D_pos (div_pos p.k2_pos (sub_pos.mpr hlt)))
                  (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
              · exact mul_pos_of_neg_of_neg
                  (mul_neg_of_pos_of_neg p.D_pos (div_neg_of_pos_of_neg p.k2_pos (sub_neg.mpr hgt)))
                  (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
            exact mul_pos p.k1_pos hx1s
        have hlt := hstrict (le_refl (0 : ℝ)) (le_of_lt ht) ht
        rwa [hIC3] at hlt
      exact ⟨hx1, hx2, hx3⟩
    exact ⟨hIC1, hIC2, hIC3, pkBatemanX1_hasDeriv p, pkBatemanX2_hasDeriv p,
           pkBatemanX3_hasDeriv p, pkBateman_mass_sum p, hpos, hlim1, hlim2, hlim3⟩
  · -- (3) Exact T_max, unimodality, C_max < D, and exact AUC
    intro p
    have hne : p.k2 - p.k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.k_ne)
    have hTpos : 0 < pkTmax p := by
      unfold pkTmax
      rcases lt_or_gt_of_ne p.k_ne with hlt | hgt
      · exact div_pos (Real.log_pos ((one_lt_div p.k1_pos).mpr hlt)) (sub_pos.mpr hlt)
      · exact div_pos_of_neg_of_neg (Real.log_neg (div_pos p.k2_pos p.k1_pos)
          ((div_lt_one p.k1_pos).mpr hgt)) (sub_neg.mpr hgt)
    -- Rewrite derivative of x1 in factored form
    have hd_fac : ∀ t,
        p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t =
          p.D * p.k2 * Real.exp (-p.k2 * t) *
            ((p.k2 - p.k1 * Real.exp ((p.k2 - p.k1) * t)) / (p.k2 - p.k1)) := by
      intro t
      unfold pkBatemanX1 pkBatemanX2
      have hexp : Real.exp (-p.k2 * t) * Real.exp ((p.k2 - p.k1) * t) = Real.exp (-p.k1 * t) := by
        rw [← Real.exp_add]
        congr 1; ring
      rw [← hexp]
      field_simp [hne]
      ring
    have hTexp : Real.exp ((p.k2 - p.k1) * pkTmax p) = p.k2 / p.k1 := by
      unfold pkTmax
      rw [mul_div_cancel₀ _ hne, Real.exp_log (div_pos p.k2_pos p.k1_pos)]
    have hd_zero : p.k2 * pkBatemanX2 p (pkTmax p) - p.k1 * pkBatemanX1 p (pkTmax p) = 0 := by
      rw [hd_fac, hTexp]
      field_simp [ne_of_gt p.k1_pos, hne]
      ring
    have hderiv_at_T : HasDerivAt (pkBatemanX1 p) 0 (pkTmax p) := by
      simpa [hd_zero] using pkBatemanX1_hasDeriv p (pkTmax p)
    have hinc : ∀ t, t < pkTmax p → 0 < p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t := by
      intro t ht
      rw [hd_fac]
      have hpre : 0 < p.D * p.k2 * Real.exp (-p.k2 * t) :=
        mul_pos (mul_pos p.D_pos p.k2_pos) (Real.exp_pos _)
      refine mul_pos hpre ?_
      rcases lt_or_gt_of_ne p.k_ne with hlt | hgt
      · have h1 : 0 < p.k2 - p.k1 := sub_pos.mpr hlt
        have h2 : (p.k2 - p.k1) * t < (p.k2 - p.k1) * pkTmax p :=
          mul_lt_mul_of_pos_left ht h1
        have h3 : Real.exp ((p.k2 - p.k1) * t) < p.k2 / p.k1 := by
          rw [← hTexp]; exact Real.exp_lt_exp.mpr h2
        have h4 : p.k1 * Real.exp ((p.k2 - p.k1) * t) < p.k2 :=
          (lt_div_iff₀' p.k1_pos).mp h3
        exact div_pos (sub_pos.mpr h4) h1
      · have h1 : p.k2 - p.k1 < 0 := sub_neg.mpr hgt
        have h2 : (p.k2 - p.k1) * pkTmax p < (p.k2 - p.k1) * t :=
          mul_lt_mul_of_neg_left ht h1
        have h3 : p.k2 / p.k1 < Real.exp ((p.k2 - p.k1) * t) := by
          rw [← hTexp]; exact Real.exp_lt_exp.mpr h2
        have h4 : p.k2 < p.k1 * Real.exp ((p.k2 - p.k1) * t) :=
          (div_lt_iff₀' p.k1_pos).mp h3
        exact div_pos_of_neg_of_neg (sub_neg.mpr h4) h1
    have hdec : ∀ t, pkTmax p < t → p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t < 0 := by
      intro t ht
      rw [hd_fac]
      have hpre : 0 < p.D * p.k2 * Real.exp (-p.k2 * t) :=
        mul_pos (mul_pos p.D_pos p.k2_pos) (Real.exp_pos _)
      refine mul_neg_of_pos_of_neg hpre ?_
      rcases lt_or_gt_of_ne p.k_ne with hlt | hgt
      · have h1 : 0 < p.k2 - p.k1 := sub_pos.mpr hlt
        have h2 : (p.k2 - p.k1) * pkTmax p < (p.k2 - p.k1) * t :=
          mul_lt_mul_of_pos_left ht h1
        have h3 : p.k2 / p.k1 < Real.exp ((p.k2 - p.k1) * t) := by
          rw [← hTexp]; exact Real.exp_lt_exp.mpr h2
        have h4 : p.k2 < p.k1 * Real.exp ((p.k2 - p.k1) * t) :=
          (div_lt_iff₀' p.k1_pos).mp h3
        exact div_neg_of_neg_of_pos (sub_neg.mpr h4) h1
      · have h1 : p.k2 - p.k1 < 0 := sub_neg.mpr hgt
        have h2 : (p.k2 - p.k1) * t < (p.k2 - p.k1) * pkTmax p :=
          mul_lt_mul_of_neg_left ht h1
        have h3 : Real.exp ((p.k2 - p.k1) * t) < p.k2 / p.k1 := by
          rw [← hTexp]; exact Real.exp_lt_exp.mpr h2
        have h4 : p.k1 * Real.exp ((p.k2 - p.k1) * t) < p.k2 :=
          (lt_div_iff₀' p.k1_pos).mp h3
        exact div_neg_of_pos_of_neg (sub_pos.mpr h4) h1
    have hCmax : pkBatemanX1 p (pkTmax p) = pkCmax p := by
      -- At T_max, k1 * x1(T_max) = k2 * x2(T_max) => x1(T_max) = (k2/k1) * D * exp(-k2 T_max)
      -- Wait: directly from hd_zero: x1(T_max) = (k2 / k1) * D * exp(-k2 * T_max) = D * exp(-k1 * T_max)!
      have hx1_eq : pkBatemanX1 p (pkTmax p) = p.D * Real.exp (-p.k1 * pkTmax p) := by
        have h1 : p.k1 * pkBatemanX1 p (pkTmax p) = p.k2 * pkBatemanX2 p (pkTmax p) := by linarith
        have h2 : Real.exp (-p.k2 * pkTmax p) = (p.k1 / p.k2) * Real.exp (-p.k1 * pkTmax p) := by
          have hm : Real.exp (-p.k2 * pkTmax p) * Real.exp ((p.k2 - p.k1) * pkTmax p) =
              Real.exp (-p.k1 * pkTmax p) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hTexp] at hm
          field_simp [ne_of_gt p.k1_pos, ne_of_gt p.k2_pos] at hm ⊢
          linarith
        unfold pkBatemanX2 at h1
        rw [h2] at h1
        field_simp [ne_of_gt p.k1_pos, ne_of_gt p.k2_pos] at h1 ⊢
        linarith
      rw [hx1_eq]
      unfold pkCmax pkTmax
      rw [Real.rpow_def_of_pos (div_pos p.k1_pos p.k2_pos)]
      congr 2
      rw [Real.log_div (ne_of_gt p.k1_pos) (ne_of_gt p.k2_pos),
          Real.log_div (ne_of_gt p.k2_pos) (ne_of_gt p.k1_pos)]
      field_simp [hne]
      ring
    have hCmax_lt : pkCmax p < p.D := by
      rw [← hCmax]
      -- From conservation x1 + x2 + x3 = D and x2(T_max) > 0, x3(T_max) >= 0:
      have hx2T : 0 < pkBatemanX2 p (pkTmax p) := mul_pos p.D_pos (Real.exp_pos _)
      have hx1_eq : pkBatemanX1 p (pkTmax p) = p.D * Real.exp (-p.k1 * pkTmax p) := by
        have h1 : p.k1 * pkBatemanX1 p (pkTmax p) = p.k2 * pkBatemanX2 p (pkTmax p) := by linarith
        have h2 : Real.exp (-p.k2 * pkTmax p) = (p.k1 / p.k2) * Real.exp (-p.k1 * pkTmax p) := by
          have hm : Real.exp (-p.k2 * pkTmax p) * Real.exp ((p.k2 - p.k1) * pkTmax p) =
              Real.exp (-p.k1 * pkTmax p) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hTexp] at hm
          field_simp [ne_of_gt p.k1_pos, ne_of_gt p.k2_pos] at hm ⊢
          linarith
        unfold pkBatemanX2 at h1
        rw [h2] at h1
        field_simp [ne_of_gt p.k1_pos, ne_of_gt p.k2_pos] at h1 ⊢
        linarith
      rw [hx1_eq]
      have hexp_lt : Real.exp (-p.k1 * pkTmax p) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [p.k1_pos, hTpos])
      nlinarith [p.D_pos, hx2T]
    have hAUC_deriv : ∀ t, HasDerivAt (fun s => pkBatemanX3 p s / p.k1) (pkBatemanX1 p t) t := by
      intro t
      exact ((pkBatemanX3_hasDeriv p t).div_const p.k1).congr_deriv
        (by field_simp [ne_of_gt p.k1_pos])
    have hAUC_lim : Tendsto (fun s => pkBatemanX3 p s / p.k1) atTop (𝓝 (p.D / p.k1)) := by
      have hexp_lim : ∀ {r : ℝ}, 0 < r → Tendsto (fun t => Real.exp (-r * t)) atTop (𝓝 0) := by
        intro r hr
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)
      have hlim1 : Tendsto (pkBatemanX1 p) atTop (𝓝 0) := by
        unfold pkBatemanX1
        simpa using ((hexp_lim p.k1_pos).sub (hexp_lim p.k2_pos)).const_mul
          (p.D * (p.k2 / (p.k2 - p.k1)))
      have hlim2 : Tendsto (pkBatemanX2 p) atTop (𝓝 0) := by
        unfold pkBatemanX2
        simpa using (hexp_lim p.k2_pos).const_mul p.D
      have hlim3 : Tendsto (pkBatemanX3 p) atTop (𝓝 p.D) := by
        have heq : pkBatemanX3 p = fun t => p.D - pkBatemanX1 p t - pkBatemanX2 p t := by
          ext t; linarith [pkBateman_mass_sum p t]
        rw [heq]
        simpa using ((tendsto_const_nhds (x := p.D)).sub hlim1).sub hlim2
      exact hlim3.div_const p.k1
    exact ⟨hTpos, hderiv_at_T, hinc, hdec, hCmax, hCmax_lt, hAUC_deriv, hAUC_lim⟩
  · -- (4a) Erratum 4a: PK BINODE conservation violation
    intro p F x1 x2 x3 hd1 hd2 hd3 t
    exact (((hd1 t).add (hd2 t)).add (hd3 t)).congr_deriv (by ring)
  · -- (4b) Stoichiometric N_PK repair preserves exact total mass for ALL V
    intro V X hODE t
    have hker : IsLeftKernel pkStoich (fun _ => 1) := by
      intro j; fin_cases j <;> (unfold pkStoich; simp [Fin.sum_univ_three])
    have hcons := (solution_binode_conservation_and_gauge.1 pkStoich V (fun _ => 1) X hker hODE).2 t
    unfold linearMoiety at hcons
    simpa [Fin.sum_univ_three] using hcons
  · -- (5a) Erratum 4b: Infinite-dimensional single-trajectory non-identifiability
    intro p φ hφ0 Fφ t
    have hsum := pkBateman_mass_sum p t
    have hval : Fφ (pkBatemanX1 p t) (pkBatemanX2 p t) (pkBatemanX3 p t) =
        p.k2 * pkBatemanX2 p t - p.k1 * pkBatemanX1 p t := by
      dsimp [Fφ]
      rw [hsum, sub_self, hφ0, add_zero]
    rw [hval]
    exact pkBatemanX1_hasDeriv p t
  · -- (5b) Multi-dose affine identifiability repair
    intro p a1 a2 a3 b D1 D2 hDne hP1 hP2
    have h01 := hP1 0 0 D1 (by ring)
    have h02 := hP2 0 0 D2 (by ring)
    have ha3 : a3 = 0 := by
      have hdiff : a3 * (D1 - D2) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hDne)
    have hb : b = 0 := by rw [ha3] at h01; linarith
    have h1 := hP1 1 0 (D1 - 1) (by ring)
    have h2 := hP1 0 1 (D1 - 1) (by ring)
    rw [ha3, hb] at h1 h2
    exact ⟨by linarith, by linarith, ha3, hb⟩

/-! ### Suite 6: 6D Ultradian Endocrine Model, Overdamped Spectrum, Absorbing Box & Errata 4c/5 -/

/-- **Suite 6 (`solution_ultradian_endocrine_analysis`)**:
    Complete mathematical, dynamical, and dimensional audit of the 6D ultradian endocrine
    glucose-insulin model (Sec. 4.4, Eqs. 23-27, Appendix D Table 4):
    1. Exact inter-compartmental insulin transport cancellation `f + g = -x_1/t_1 - x_2/t_2`,
       overdamped Hurwitz Metzler spectrum (`tr < 0`, `det > 0`, `tr^2 - 4 det > 0`, proving
       two distinct negative real eigenvalues so oscillations require delayed glucose feedback),
       and exact quasi-steady mass & concentration ratios (`x_2/x_1` and `(x_2/V_2)/(x_1/V_1) < 1`).
    2. Exact bounds, strict monotonicities, and `0^{-beta}` boundary regularization of
       `f_1, f_2, f_3, f_4` (Eq. 25).
    3. Inward-pointing boundary tangency on all 6 faces of `R_{>=0}^6`, dissipative absorbing
       box ceilings `x_1 + x_2 <= R_m max(t_1, t_2)` and `x_3 <= R_g C_3 V_3 / U_0`, and 3-stage
       Erlang delay chain steady-state identity `x_4 = x_5 = x_6 = x_1`.
    4. **Verbatim Erratum 4c (Eq. 27 Ultradian BINODE breaks transport balance)** and
       **Verbatim Erratum 5 (5a: line 707 misdescribes `+f_4(x_6)` as glucose utilization despite
       positive sign and strict decrease in `x_6`; 5b: exact 1000x meal-input unit mismatch `g`
       vs `mg` in `I_G(t)`; 5c: insulin mass `mU` vs printed concentration `uU/mL` dimensional
       mismatch whenever `V_1 != 1`)**. -/
theorem solution_ultradian_endocrine_analysis :
    -- (1) Linear insulin transport cancellation, overdamped Metzler spectrum & quasi-steady ratio
    (∀ (p : UltradianParams) (x1 x2 : ℝ),
      ultradianF p x1 x2 + ultradianG p x1 x2 = -(x1 / p.t1 + x2 / p.t2)) ∧
    (∀ (p : UltradianParams),
      ultradianInsTrace p < 0 ∧
      0 < ultradianInsDet p ∧
      0 < (ultradianInsTrace p) ^ 2 - 4 * ultradianInsDet p) ∧
    (∀ (p : UltradianParams) (x1 x2 : ℝ),
      (ultradianG p x1 x2 = 0 ↔ x2 = ((p.E / p.V1) / (p.E / p.V2 + 1 / p.t2)) * x1) ∧
      (0 < x1 → ultradianG p x1 x2 = 0 →
        (x2 / p.V2) / (x1 / p.V1) = (p.E * p.t2) / (p.E * p.t2 + p.V2) ∧
        (x2 / p.V2) / (x1 / p.V1) < 1)) ∧
    -- (2) Exact bounds, strict monotonicities & f_3 boundary regularization (Eq. 25)
    (∀ (p : UltradianParams),
      0 < ultradianKappa p ∧
      (∀ x3, 0 < ultradianF1 p x3 ∧ ultradianF1 p x3 < p.Rm) ∧
      (∀ x3 x3', x3 < x3' → ultradianF1 p x3 < ultradianF1 p x3') ∧
      (∀ x3, 0 ≤ x3 → 0 ≤ ultradianF2 p x3 ∧ ultradianF2 p x3 < p.Ub) ∧
      ultradianF2 p 0 = 0 ∧
      (∀ x2, 0 < x2 → ultradianF3Raw p x2 = ultradianF3Reg p x2) ∧
      (∀ x2, 0 ≤ x2 →
        p.U0 / (p.C3 * p.V3) ≤ ultradianF3Reg p x2 ∧
        ultradianF3Reg p x2 < (p.U0 + p.Um) / (p.C3 * p.V3)) ∧
      ultradianF3Reg p 0 = p.U0 / (p.C3 * p.V3) ∧
      (∀ x6, 0 < ultradianF4 p x6 ∧ ultradianF4 p x6 < p.Rg) ∧
      (∀ x6 x6', x6 < x6' → ultradianF4 p x6' < ultradianF4 p x6)) ∧
    -- (3) Positive-orthant inward-pointing & absorbing dissipative ceilings + 3-stage delay SS
    (∀ (p : UltradianParams) (x1 x2 x3 x4 x5 x6 IG : ℝ),
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 → 0 ≤ IG →
      0 < ultradianF1 p x3 + ultradianF p 0 x2 ∧
      0 ≤ ultradianG p x1 0 ∧
      0 < ultradianF4 p x6 + IG - ultradianF2 p 0 - ultradianF3Reg p x2 * 0 ∧
      0 ≤ (x1 - 0) / p.td ∧ 0 ≤ (x4 - 0) / p.td ∧ 0 ≤ (x5 - 0) / p.td) ∧
    (∀ (p : UltradianParams) (x1 x2 x3 x6 : ℝ),
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 →
      (p.Rm * max p.t1 p.t2 ≤ x1 + x2 →
        (ultradianF1 p x3 + ultradianF p x1 x2) + ultradianG p x1 x2 < 0) ∧
      (ultradianGlucoseCeiling p ≤ x3 →
        ultradianF4 p x6 - ultradianF2 p x3 - ultradianF3Reg p x2 * x3 < 0)) ∧
    (∀ (p : UltradianParams) (x1 x4 x5 x6 : ℝ),
      ((x1 - x4) / p.td = 0 ∧ (x4 - x5) / p.td = 0 ∧ (x5 - x6) / p.td = 0) ↔
        (x4 = x1 ∧ x5 = x1 ∧ x6 = x1)) ∧
    -- (4) Verbatim Erratum 4c & Erratum 5b-c (meal integral 1000x & insulin volume mismatch)
    (∀ (p : UltradianParams) (x1 x2 x3 nnp1 nnp2 : ℝ),
      (ultradianF1 p x3 + nnp1) + nnp2 - (ultradianF1 p x3 - x1 / p.t1 - x2 / p.t2) =
        nnp1 + nnp2 + x1 / p.t1 + x2 / p.t2) ∧
    (∀ (p : UltradianParams) (q ti : ℝ),
      (∀ t, HasDerivAt (fun s => q * (1 - Real.exp (-p.k * (s - ti))))
        (ultradianMealInflow q p.k ti t) t) ∧
      Tendsto (fun s => q * (1 - Real.exp (-p.k * (s - ti)))) atTop (𝓝 q) ∧
      (∀ t, ultradianMealInflow (1000 * q) p.k ti t = 1000 * ultradianMealInflow q p.k ti t)) ∧
    (∀ (p : UltradianParams) (x1 : ℝ),
      0 < x1 → p.V1 ≠ 1 → (x1 / p.V1) / p.t1 ≠ x1 / p.t1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Transport cancellation
    intro p x1 x2
    unfold ultradianF ultradianG
    ring
  · -- (1b) Overdamped Hurwitz Metzler spectrum
    intro p
    have ha : 0 < p.E / p.V1 + 1 / p.t1 := add_pos (div_pos p.E_pos p.V1_pos) (div_pos one_pos p.t1_pos)
    have hb : 0 < p.E / p.V2 + 1 / p.t2 := add_pos (div_pos p.E_pos p.V2_pos) (div_pos one_pos p.t2_pos)
    have htr : ultradianInsTrace p < 0 := by unfold ultradianInsTrace; linarith
    have hdet : 0 < ultradianInsDet p := by
      unfold ultradianInsDet
      have h1 : 0 < (p.E / p.V1) * (1 / p.t2) :=
        mul_pos (div_pos p.E_pos p.V1_pos) (div_pos one_pos p.t2_pos)
      have h2 : 0 < (1 / p.t1) * (p.E / p.V2) :=
        mul_pos (div_pos one_pos p.t1_pos) (div_pos p.E_pos p.V2_pos)
      have h3 : 0 < (1 / p.t1) * (1 / p.t2) :=
        mul_pos (div_pos one_pos p.t1_pos) (div_pos one_pos p.t2_pos)
      linarith
    have hdisc : 0 < (ultradianInsTrace p) ^ 2 - 4 * ultradianInsDet p := by
      unfold ultradianInsTrace ultradianInsDet
      have hoff : 0 < 4 * ((p.E / p.V1) * (p.E / p.V2)) :=
        mul_pos (by norm_num) (mul_pos (div_pos p.E_pos p.V1_pos) (div_pos p.E_pos p.V2_pos))
      have hsq : 0 ≤ ((p.E / p.V1 + 1 / p.t1) - (p.E / p.V2 + 1 / p.t2)) ^ 2 := sq_nonneg _
      nlinarith
    exact ⟨htr, hdet, hdisc⟩
  · -- (1c) Quasi-steady ratio
    intro p x1 x2
    have hden : 0 < p.E / p.V2 + 1 / p.t2 :=
      add_pos (div_pos p.E_pos p.V2_pos) (div_pos one_pos p.t2_pos)
    have hiff : ultradianG p x1 x2 = 0 ↔ x2 = ((p.E / p.V1) / (p.E / p.V2 + 1 / p.t2)) * x1 := by
      unfold ultradianG
      have hrew : p.E * (x1 / p.V1 - x2 / p.V2) - x2 / p.t2 =
          (p.E / p.V1) * x1 - (p.E / p.V2 + 1 / p.t2) * x2 := by ring
      rw [hrew, sub_eq_zero]
      constructor
      · intro h
        field_simp [ne_of_gt hden, ne_of_gt p.V1_pos]
        field_simp [ne_of_gt p.V1_pos] at h
        linarith
      · intro h
        rw [h]
        field_simp [ne_of_gt hden]
    refine ⟨hiff, fun hx1 hg0 => ?_⟩
    have hx2 := hiff.mp hg0
    have hpos_et : 0 < p.E * p.t2 + p.V2 := add_pos (mul_pos p.E_pos p.t2_pos) p.V2_pos
    have hrat : (x2 / p.V2) / (x1 / p.V1) = (p.E * p.t2) / (p.E * p.t2 + p.V2) := by
      rw [hx2]
      field_simp [ne_of_gt p.V1_pos, ne_of_gt p.V2_pos, ne_of_gt p.t2_pos, ne_of_gt hx1,
        ne_of_gt hden, ne_of_gt hpos_et]
    refine ⟨hrat, ?_⟩
    rw [hrat, div_lt_one hpos_et]
    linarith [p.V2_pos]
  · -- (2) Response function bounds, monotonicities & f_3 regularization
    intro p
    have hkap : 0 < ultradianKappa p := by
      unfold ultradianKappa
      exact mul_pos (div_pos one_pos p.C4_pos)
        (add_pos (div_pos one_pos p.V2_pos) (div_pos one_pos (mul_pos p.E_pos p.t2_pos)))
    have hf1_b : ∀ x3, 0 < ultradianF1 p x3 ∧ ultradianF1 p x3 < p.Rm := by
      intro x3
      unfold ultradianF1
      have hexp : 0 < Real.exp (-x3 / (p.V3 * p.C1) + p.a1) := Real.exp_pos _
      exact ⟨div_pos p.Rm_pos (by linarith),
             (div_lt_iff₀ (by linarith)).mpr (by nlinarith [p.Rm_pos])⟩
    have hf1_m : ∀ x3 x3', x3 < x3' → ultradianF1 p x3 < ultradianF1 p x3' := by
      intro x3 x3' hlt
      unfold ultradianF1
      have harg : -x3' / (p.V3 * p.C1) + p.a1 < -x3 / (p.V3 * p.C1) + p.a1 := by
        have hvc : 0 < p.V3 * p.C1 := mul_pos p.V3_pos p.C1_pos
        linarith [div_lt_div_of_pos_right (neg_lt_neg hlt) hvc]
      exact div_lt_div_of_pos_left p.Rm_pos (by linarith [Real.exp_pos (-x3' / (p.V3 * p.C1) + p.a1)])
        (by linarith [Real.exp_lt_exp.mpr harg])
    have hf2_b : ∀ x3, 0 ≤ x3 → 0 ≤ ultradianF2 p x3 ∧ ultradianF2 p x3 < p.Ub := by
      intro x3 hx3
      unfold ultradianF2
      have harg : -x3 / (p.C2 * p.V3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx3) (le_of_lt (mul_pos p.C2_pos p.V3_pos))
      have hexp_le : Real.exp (-x3 / (p.C2 * p.V3)) ≤ 1 := Real.exp_le_one_iff.mpr harg
      have hexp_pos : 0 < Real.exp (-x3 / (p.C2 * p.V3)) := Real.exp_pos _
      exact ⟨mul_nonneg (le_of_lt p.Ub_pos) (by linarith), by nlinarith [p.Ub_pos]⟩
    have hf2_0 : ultradianF2 p 0 = 0 := by unfold ultradianF2; simp
    have hf3_eq : ∀ x2, 0 < x2 → ultradianF3Raw p x2 = ultradianF3Reg p x2 := by
      intro x2 hx2
      unfold ultradianF3Raw ultradianF3Reg
      have hu : 0 < ultradianKappa p * x2 := mul_pos hkap hx2
      have hpow_pos : 0 < (ultradianKappa p * x2) ^ p.β := Real.rpow_pos_of_pos hu p.β
      have hneg : (ultradianKappa p * x2) ^ (-p.β) = ((ultradianKappa p * x2) ^ p.β)⁻¹ :=
        Real.rpow_neg (le_of_lt hu) p.β
      rw [hneg]
      have hd1 : 1 + ((ultradianKappa p * x2) ^ p.β)⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + (ultradianKappa p * x2) ^ p.β ≠ 0 := by positivity
      congr 1
      congr 1
      field_simp [ne_of_gt hpow_pos, hd1, hd2]
      ring
    have hf3_b : ∀ x2, 0 ≤ x2 →
        p.U0 / (p.C3 * p.V3) ≤ ultradianF3Reg p x2 ∧
        ultradianF3Reg p x2 < (p.U0 + p.Um) / (p.C3 * p.V3) := by
      intro x2 hx2
      unfold ultradianF3Reg
      have hu : 0 ≤ ultradianKappa p * x2 := mul_nonneg (le_of_lt hkap) hx2
      have hpow : 0 ≤ (ultradianKappa p * x2) ^ p.β := Real.rpow_nonneg hu p.β
      have hfrac_nn : 0 ≤ (ultradianKappa p * x2) ^ p.β / (1 + (ultradianKappa p * x2) ^ p.β) :=
        div_nonneg hpow (by linarith)
      have hfrac_lt : (ultradianKappa p * x2) ^ p.β / (1 + (ultradianKappa p * x2) ^ p.β) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have hcv : 0 < p.C3 * p.V3 := mul_pos p.C3_pos p.V3_pos
      have h1 : p.U0 ≤ p.U0 + p.Um * (ultradianKappa p * x2) ^ p.β /
          (1 + (ultradianKappa p * x2) ^ p.β) := by
        rw [mul_div_assoc]
        nlinarith [p.Um_pos, hfrac_nn]
      have h2 : p.U0 + p.Um * (ultradianKappa p * x2) ^ p.β /
          (1 + (ultradianKappa p * x2) ^ p.β) < p.U0 + p.Um := by
        rw [mul_div_assoc]
        nlinarith [p.Um_pos, hfrac_lt]
      constructor
      · rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hcv)
      · rw [one_div_mul_eq_div]
        exact div_lt_div_of_pos_right h2 hcv
    have hf3_0 : ultradianF3Reg p 0 = p.U0 / (p.C3 * p.V3) := by
      unfold ultradianF3Reg
      rw [mul_zero, Real.zero_rpow (ne_of_gt p.β_pos)]
      ring
    have hf4_b : ∀ x6, 0 < ultradianF4 p x6 ∧ ultradianF4 p x6 < p.Rg := by
      intro x6
      unfold ultradianF4
      have hexp : 0 < Real.exp (p.α * (x6 / (p.C5 * p.V1) - 1)) := Real.exp_pos _
      exact ⟨div_pos p.Rg_pos (by linarith),
             (div_lt_iff₀ (by linarith)).mpr (by nlinarith [p.Rg_pos])⟩
    have hf4_dec : ∀ x6 x6', x6 < x6' → ultradianF4 p x6' < ultradianF4 p x6 := by
      intro x6 x6' hlt
      unfold ultradianF4
      have harg : p.α * (x6 / (p.C5 * p.V1) - 1) < p.α * (x6' / (p.C5 * p.V1) - 1) := by
        have hcv : 0 < p.C5 * p.V1 := mul_pos p.C5_pos p.V1_pos
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right (div_lt_div_of_pos_right hlt hcv) 1) p.α_pos
      exact div_lt_div_of_pos_left p.Rg_pos
        (by linarith [Real.exp_pos (p.α * (x6 / (p.C5 * p.V1) - 1))])
        (by linarith [Real.exp_lt_exp.mpr harg])
    exact ⟨hkap, hf1_b, hf1_m, hf2_b, hf2_0, hf3_eq, hf3_b, hf3_0, hf4_b, hf4_dec⟩
  · -- (3a) Inward-pointing on all 6 faces of R_{>=0}^6
    intro p x1 x2 x3 x4 x5 x6 IG hx1 hx2 _ hx4 hx5 _ hIG
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ultradianF1 ultradianF
      simp only [zero_div, zero_sub, sub_zero, mul_neg]
      have h1 : 0 < p.Rm / (1 + Real.exp (-x3 / (p.V3 * p.C1) + p.a1)) :=
        div_pos p.Rm_pos (by linarith [Real.exp_pos (-x3 / (p.V3 * p.C1) + p.a1)])
      have h2 : 0 ≤ p.E * (x2 / p.V2) := mul_nonneg (le_of_lt p.E_pos) (div_nonneg hx2 (le_of_lt p.V2_pos))
      linarith
    · unfold ultradianG
      simp only [zero_div, sub_zero]
      exact mul_nonneg (le_of_lt p.E_pos) (div_nonneg hx1 (le_of_lt p.V1_pos))
    · unfold ultradianF4 ultradianF2
      simp only [neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero, sub_zero]
      have h4 : 0 < p.Rg / (1 + Real.exp (p.α * (x6 / (p.C5 * p.V1) - 1))) :=
        div_pos p.Rg_pos (by linarith [Real.exp_pos (p.α * (x6 / (p.C5 * p.V1) - 1))])
      linarith
    · exact div_nonneg (by linarith) (le_of_lt p.td_pos)
    · exact div_nonneg (by linarith) (le_of_lt p.td_pos)
    · exact div_nonneg (by linarith) (le_of_lt p.td_pos)
  · -- (3b) Absorbing dissipative ceilings
    intro p x1 x2 x3 x6 hx1 hx2 hx3
    refine ⟨?_, ?_⟩
    · intro hceil
      have hsum : (ultradianF1 p x3 + ultradianF p x1 x2) + ultradianG p x1 x2 =
          ultradianF1 p x3 - (x1 / p.t1 + x2 / p.t2) := by
        unfold ultradianF ultradianG; ring
      rw [hsum]
      have hf1 : ultradianF1 p x3 < p.Rm := by
        unfold ultradianF1
        exact (div_lt_iff₀ (by linarith [Real.exp_pos (-x3 / (p.V3 * p.C1) + p.a1)])).mpr
          (by nlinarith [p.Rm_pos, Real.exp_pos (-x3 / (p.V3 * p.C1) + p.a1)])
      have hmax_pos : 0 < max p.t1 p.t2 := lt_max_of_lt_left p.t1_pos
      have h1 : x1 / max p.t1 p.t2 ≤ x1 / p.t1 :=
        div_le_div_of_nonneg_left hx1 p.t1_pos (le_max_left p.t1 p.t2)
      have h2 : x2 / max p.t1 p.t2 ≤ x2 / p.t2 :=
        div_le_div_of_nonneg_left hx2 p.t2_pos (le_max_right p.t1 p.t2)
      have h3 : p.Rm ≤ (x1 + x2) / max p.t1 p.t2 := (le_div_iff₀ hmax_pos).mpr hceil
      have h4 : (x1 + x2) / max p.t1 p.t2 = x1 / max p.t1 p.t2 + x2 / max p.t1 p.t2 :=
        add_div x1 x2 (max p.t1 p.t2)
      linarith
    · intro hceil
      have hf4 : ultradianF4 p x6 < p.Rg := by
        unfold ultradianF4
        exact (div_lt_iff₀ (by linarith [Real.exp_pos (p.α * (x6 / (p.C5 * p.V1) - 1))])).mpr
          (by nlinarith [p.Rg_pos, Real.exp_pos (p.α * (x6 / (p.C5 * p.V1) - 1))])
      have hf2 : 0 ≤ ultradianF2 p x3 := by
        unfold ultradianF2
        have harg : -x3 / (p.C2 * p.V3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx3) (le_of_lt (mul_pos p.C2_pos p.V3_pos))
        exact mul_nonneg (le_of_lt p.Ub_pos) (by linarith [Real.exp_le_one_iff.mpr harg])
      have hf3 : p.U0 / (p.C3 * p.V3) ≤ ultradianF3Reg p x2 := by
        unfold ultradianF3Reg
        have hkap : 0 < ultradianKappa p := by
          unfold ultradianKappa
          exact mul_pos (div_pos one_pos p.C4_pos)
            (add_pos (div_pos one_pos p.V2_pos) (div_pos one_pos (mul_pos p.E_pos p.t2_pos)))
        have hpow : 0 ≤ (ultradianKappa p * x2) ^ p.β :=
          Real.rpow_nonneg (mul_nonneg (le_of_lt hkap) hx2) p.β
        have hfrac : 0 ≤ p.Um * (ultradianKappa p * x2) ^ p.β /
            (1 + (ultradianKappa p * x2) ^ p.β) :=
          div_nonneg (mul_nonneg (le_of_lt p.Um_pos) hpow) (by linarith)
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos p.C3_pos p.V3_pos))
      have hterm : p.Rg ≤ ultradianF3Reg p x2 * x3 := by
        have h1 : p.U0 / (p.C3 * p.V3) * x3 ≤ ultradianF3Reg p x2 * x3 :=
          mul_le_mul_of_nonneg_right hf3 hx3
        have h2 : p.Rg = p.U0 / (p.C3 * p.V3) * ultradianGlucoseCeiling p := by
          unfold ultradianGlucoseCeiling
          field_simp [ne_of_gt p.U0_pos, ne_of_gt p.C3_pos, ne_of_gt p.V3_pos]
        have h3 : p.U0 / (p.C3 * p.V3) * ultradianGlucoseCeiling p ≤ p.U0 / (p.C3 * p.V3) * x3 :=
          mul_le_mul_of_nonneg_left hceil (le_of_lt (div_pos p.U0_pos (mul_pos p.C3_pos p.V3_pos)))
        linarith
      linarith
  · -- (3c) 3-stage Erlang delay steady-state identity
    intro p x1 x4 x5 x6
    have htd : p.td ≠ 0 := ne_of_gt p.td_pos
    simp [div_eq_zero_iff, htd, sub_eq_zero]
    constructor
    · intro ⟨h1, h2, h3⟩; exact ⟨h1.symm, by linarith, by linarith⟩
    · intro ⟨h1, h2, h3⟩; exact ⟨h1.symm, by linarith, by linarith⟩
  · -- (4a) Erratum 4c: Ultradian BINODE transport violation
    intro p x1 x2 x3 nnp1 nnp2
    ring
  · -- (4b) Erratum 5b: Meal-input exact integral & 1000x unit mismatch
    intro p q ti
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hd : HasDerivAt (fun s => Real.exp (-p.k * (s - ti)))
          (-p.k * Real.exp (-p.k * (t - ti))) t := by
        have hlin : HasDerivAt (fun s => -p.k * (s - ti)) (-p.k) t := by
          simpa using ((hasDerivAt_id t).sub_const ti).const_mul (-p.k)
        simpa [mul_comm] using hlin.exp
      exact (((hasDerivAt_const t (1 : ℝ)).sub hd).const_mul q).congr_deriv
        (by unfold ultradianMealInflow; ring)
    · have hshift : Tendsto (fun s => -p.k * (s - ti)) atTop atBot := by
        have h1 : Tendsto (fun s => s - ti) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-ti) tendsto_id
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.k_pos) h1
      have hexp : Tendsto (fun s => Real.exp (-p.k * (s - ti))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hshift
      have hfull := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul q
      simpa using hfull
    · intro t
      unfold ultradianMealInflow
      ring
  · -- (4c) Erratum 5c: Insulin volume mismatch when V_1 != 1
    intro p x1 hx1 hV1ne hEq
    have h1 : x1 / p.V1 = x1 := (div_left_inj' (ne_of_gt p.t1_pos)).mp hEq
    have h2 : x1 = x1 * p.V1 := (div_eq_iff (ne_of_gt p.V1_pos)).mp h1
    have h3 : x1 * (1 - p.V1) = 0 := by linarith
    have h4 : 1 - p.V1 = 0 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt hx1)
    exact hV1ne (by linarith)

/-! ### Suite 7: Published Quantitative Benchmark Witnesses Across All 4 Biomedical Models -/

/-- **Suite 7 (`solution_published_benchmark_witnesses`)**:
    Exact rational and analytic verification across all four published benchmarks in
    Fonseca, Laubenbacher & Bottcher (2026, arXiv:2605.24170):
    1. **Monod Bioreactor (Table 2)**: `x_2* = 207/415000`, initial growth rate at the lowest
       published substrate `x_2(0) = 0.1` satisfies `mu(0.1) > 3/4 > k_d = 3/100`, and Table 1
       Convenience Kinetics Erratum 1 produces an exact `2/3` rate distortion at `S = K_m^S`.
    2. **Lotka-Volterra (Sec. 4.2)**: Strict nested Hamiltonian ordering of all three published
       initial trajectories `H(1,1) = 2 < H(0.5, 1.5) < H(1.7, 1.7) < H(1.6, 0.4)`, plus an
       explicit positive kernel shift `c = 1` preserving the exact vector field.
    3. **Pharmacokinetics (Sec. 4.3)**: Exact `k_2/k_1 = 24/5`, `AUC = D/k_1 = 2/3`, rigorous
       time-to-peak bracket `5/2 < T_max < 3` (true `T_max ≈ 2.752 h`), and concrete zero-loss
       `x_1`-independent rival `F_rival(x) = (87/100) x_2 + (3/20) x_3 - 3/200` solving the
       Bateman trajectory identically despite spurious `x_3`-slope `3/20`.
    4. **Ultradian Endocrine (Appendix D Table 4)**: Exact `kappa = 31/17600`, `tr = -863/3300`,
       `det = 59/11000`, quasi-steady mass ratio `x_2/x_1 = 220/93` and concentration ratio
       `20/31`, glucose ceiling `45000 mg`, initial concentrations `36/V_1 = 12`, `44/V_2 = 4`,
       `11000/V_3 = 1100 mg/L`, and exact `1000x` meal peak `498 mg/min > 2 R_g` vs raw
       `0.498 mg/min < R_g / 360`. -/
theorem solution_published_benchmark_witnesses :
    -- (1) Table 2 Monod bioreactor & Table 1 convenience kinetics Erratum 1
    (monodCriticalSubstrate witnessMonodTable2 = (207 : ℝ) / 415000 ∧
     (3 : ℝ) / 4 < monodMu witnessMonodTable2 ((1 : ℝ) / 10) ∧
     witnessMonodTable2.kd < monodMu witnessMonodTable2 ((1 : ℝ) / 10) ∧
     conveniencePrinted 1 1 1 1 0 / convenienceTrue 1 1 1 1 0 = (2 : ℝ) / 3) ∧
    -- (2) Sec. 4.2 Lotka-Volterra nested orbit energies & concrete c = 1 positive kernel shift
    (lvHamiltonian witnessLVSec42 1 1 = 2 ∧
     lvHamiltonian witnessLVSec42 1 1 < lvHamiltonian witnessLVSec42 ((1 : ℝ) / 2) ((3 : ℝ) / 2) ∧
     lvHamiltonian witnessLVSec42 ((1 : ℝ) / 2) ((3 : ℝ) / 2) <
       lvHamiltonian witnessLVSec42 ((17 : ℝ) / 10) ((17 : ℝ) / 10) ∧
     lvHamiltonian witnessLVSec42 ((17 : ℝ) / 10) ((17 : ℝ) / 10) <
       lvHamiltonian witnessLVSec42 ((8 : ℝ) / 5) ((2 : ℝ) / 5) ∧
     (∀ x1 x2 : ℝ,
       matVecMul (lvBinodeW 1 (-1) (-1) 1)
         (fun j => match j with
           | ⟨0, _⟩ => x1 + 1 | ⟨1, _⟩ => x2 + 1 | ⟨2, _⟩ => x1 * x2 + 1) =
       matVecMul (lvStoich witnessLVSec42) (lvProcessVec x1 x2))) ∧
    -- (3) Sec. 4.3 Pharmacokinetics exact ratios, 5/2 < T_max < 3 & concrete x_1-free rival
    (witnessPKSec43.k2 / witnessPKSec43.k1 = (24 : ℝ) / 5 ∧
     witnessPKSec43.D / witnessPKSec43.k1 = (2 : ℝ) / 3 ∧
     (5 : ℝ) / 2 < pkTmax witnessPKSec43 ∧
     pkTmax witnessPKSec43 < 3 ∧
     (∀ t, HasDerivAt (pkBatemanX1 witnessPKSec43)
       ((87 : ℝ) / 100 * pkBatemanX2 witnessPKSec43 t +
        (3 : ℝ) / 20 * pkBatemanX3 witnessPKSec43 t - (3 : ℝ) / 200) t)) ∧
    -- (4) Appendix D Table 4 Ultradian endocrine exact quantities & 1000x meal Erratum 5b
    (ultradianKappa witnessUltradianTable4 = (31 : ℝ) / 17600 ∧
     ultradianInsTrace witnessUltradianTable4 = -(863 : ℝ) / 3300 ∧
     ultradianInsDet witnessUltradianTable4 = (59 : ℝ) / 11000 ∧
     (witnessUltradianTable4.E / witnessUltradianTable4.V1) /
       (witnessUltradianTable4.E / witnessUltradianTable4.V2 + 1 / witnessUltradianTable4.t2) =
       (220 : ℝ) / 93 ∧
     (witnessUltradianTable4.E * witnessUltradianTable4.t2) /
       (witnessUltradianTable4.E * witnessUltradianTable4.t2 + witnessUltradianTable4.V2) =
       (20 : ℝ) / 31 ∧
     ultradianGlucoseCeiling witnessUltradianTable4 = 45000 ∧
     (36 : ℝ) / witnessUltradianTable4.V1 = 12 ∧
     (44 : ℝ) / witnessUltradianTable4.V2 = 4 ∧
     (11000 : ℝ) / witnessUltradianTable4.V3 = 1100 ∧
     ultradianMealInflow 60000 witnessUltradianTable4.k 300 300 = 498 ∧
     2 * witnessUltradianTable4.Rg < ultradianMealInflow 60000 witnessUltradianTable4.k 300 300 ∧
     ultradianMealInflow 60 witnessUltradianTable4.k 300 300 = (249 : ℝ) / 500 ∧
     ultradianMealInflow 60 witnessUltradianTable4.k 300 300 <
       witnessUltradianTable4.Rg / 360) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Table 2 Monod & Table 1 convenience kinetics
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold monodCriticalSubstrate witnessMonodTable2; norm_num
    · unfold monodMu witnessMonodTable2; norm_num
    · unfold monodMu witnessMonodTable2; norm_num
    · unfold conveniencePrinted convenienceTrue; norm_num
  · -- (2) Sec. 4.2 Lotka-Volterra nested orbits & c = 1 shift
    have hH11 : lvHamiltonian witnessLVSec42 1 1 = 2 := by
      unfold lvHamiltonian witnessLVSec42; simp; norm_num
    have hH05 : lvHamiltonian witnessLVSec42 ((1 : ℝ) / 2) ((3 : ℝ) / 2) =
        2 - Real.log ((3 : ℝ) / 4) := by
      unfold lvHamiltonian witnessLVSec42
      have hlog : Real.log ((1 : ℝ) / 2) + Real.log ((3 : ℝ) / 2) = Real.log ((3 : ℝ) / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hH17 : lvHamiltonian witnessLVSec42 ((17 : ℝ) / 10) ((17 : ℝ) / 10) =
        (17 : ℝ) / 5 - Real.log ((289 : ℝ) / 100) := by
      unfold lvHamiltonian witnessLVSec42
      have hlog : Real.log ((17 : ℝ) / 10) + Real.log ((17 : ℝ) / 10) =
          Real.log ((289 : ℝ) / 100) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hH16 : lvHamiltonian witnessLVSec42 ((8 : ℝ) / 5) ((2 : ℝ) / 5) =
        2 - Real.log ((16 : ℝ) / 25) := by
      unfold lvHamiltonian witnessLVSec42
      have hlog : Real.log ((8 : ℝ) / 5) + Real.log ((2 : ℝ) / 5) = Real.log ((16 : ℝ) / 25) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlt1 : lvHamiltonian witnessLVSec42 1 1 <
        lvHamiltonian witnessLVSec42 ((1 : ℝ) / 2) ((3 : ℝ) / 2) := by
      rw [hH11, hH05]
      have : Real.log ((3 : ℝ) / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    have hlt2 : lvHamiltonian witnessLVSec42 ((1 : ℝ) / 2) ((3 : ℝ) / 2) <
        lvHamiltonian witnessLVSec42 ((17 : ℝ) / 10) ((17 : ℝ) / 10) := by
      rw [hH05, hH17]
      have hdiv : Real.log ((289 : ℝ) / 100) - Real.log ((3 : ℝ) / 4) =
          Real.log ((289 : ℝ) / 75) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have hexp : ((289 : ℝ) / 75) < Real.exp ((7 : ℝ) / 5) := by
        have h1 : (1 + (7 : ℝ) / 100) ^ (20 : ℕ) ≤ Real.exp ((20 : ℝ) * ((7 : ℝ) / 100)) :=
          exp_lower_pow (by norm_num)
        have h2 : (20 : ℝ) * ((7 : ℝ) / 100) = (7 : ℝ) / 5 := by norm_num
        rw [h2] at h1
        have h3 : ((289 : ℝ) / 75) < (1 + (7 : ℝ) / 100) ^ (20 : ℕ) := by norm_num
        linarith
      have hlog := Real.log_lt_log (by norm_num) hexp
      rw [Real.log_exp] at hlog
      linarith
    have hlt3 : lvHamiltonian witnessLVSec42 ((17 : ℝ) / 10) ((17 : ℝ) / 10) <
        lvHamiltonian witnessLVSec42 ((8 : ℝ) / 5) ((2 : ℝ) / 5) := by
      rw [hH17, hH16]
      have hdiv : Real.log ((289 : ℝ) / 100) - Real.log ((16 : ℝ) / 25) =
          Real.log ((289 : ℝ) / 64) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have hexp : Real.exp ((7 : ℝ) / 5) < (289 : ℝ) / 64 := by
        have h1 : Real.exp ((14 : ℝ) * ((1 : ℝ) / 10)) ≤ (1 / (1 - (1 : ℝ) / 10)) ^ (14 : ℕ) :=
          exp_upper_pow (by norm_num)
        have h2 : (14 : ℝ) * ((1 : ℝ) / 10) = (7 : ℝ) / 5 := by norm_num
        rw [h2] at h1
        have h3 : (1 / (1 - (1 : ℝ) / 10)) ^ (14 : ℕ) < (289 : ℝ) / 64 := by norm_num
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      linarith
    refine ⟨hH11, hlt1, hlt2, hlt3, ?_⟩
    intro x1 x2
    ext i
    fin_cases i
    · unfold matVecMul lvBinodeW lvStoich lvProcessVec witnessLVSec42
      simp [Fin.sum_univ_three]
    · unfold matVecMul lvBinodeW lvStoich lvProcessVec witnessLVSec42
      simp [Fin.sum_univ_three]
      ring
  · -- (3) Sec. 4.3 Pharmacokinetics exact ratios, 5/2 < T_max < 3, and x_1-free rival
    have hrat : witnessPKSec43.k2 / witnessPKSec43.k1 = (24 : ℝ) / 5 := by
      unfold witnessPKSec43; norm_num
    have hauc : witnessPKSec43.D / witnessPKSec43.k1 = (2 : ℝ) / 3 := by
      unfold witnessPKSec43; norm_num
    have hTdef : pkTmax witnessPKSec43 = Real.log ((24 : ℝ) / 5) / ((57 : ℝ) / 100) := by
      unfold pkTmax witnessPKSec43; norm_num
    have hTlo : (5 : ℝ) / 2 < pkTmax witnessPKSec43 := by
      rw [hTdef, lt_div_iff₀ (by norm_num)]
      have hexp : Real.exp ((57 : ℝ) / 40) < (24 : ℝ) / 5 := by
        have h1 : Real.exp ((10 : ℝ) * ((57 : ℝ) / 400)) ≤
            (1 / (1 - (57 : ℝ) / 400)) ^ (10 : ℕ) :=
          exp_upper_pow (by norm_num)
        have h2 : (10 : ℝ) * ((57 : ℝ) / 400) = (57 : ℝ) / 40 := by norm_num
        rw [h2] at h1
        have h3 : (1 / (1 - (57 : ℝ) / 400)) ^ (10 : ℕ) < (24 : ℝ) / 5 := by norm_num
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      linarith
    have hThi : pkTmax witnessPKSec43 < 3 := by
      rw [hTdef, div_lt_iff₀ (by norm_num)]
      have hexp : (24 : ℝ) / 5 < Real.exp ((171 : ℝ) / 100) := by
        have h1 : (1 + (171 : ℝ) / 1000) ^ (10 : ℕ) ≤ Real.exp ((10 : ℝ) * ((171 : ℝ) / 1000)) :=
          exp_lower_pow (by norm_num)
        have h2 : (10 : ℝ) * ((171 : ℝ) / 1000) = (171 : ℝ) / 100 := by norm_num
        rw [h2] at h1
        have h3 : (24 : ℝ) / 5 < (1 + (171 : ℝ) / 1000) ^ (10 : ℕ) := by norm_num
        linarith
      have hlog := Real.log_lt_log (by norm_num) hexp
      rw [Real.log_exp] at hlog
      linarith
    refine ⟨hrat, hauc, hTlo, hThi, ?_⟩
    intro t
    have hsum := pkBateman_mass_sum witnessPKSec43 t
    have hderiv := pkBatemanX1_hasDeriv witnessPKSec43 t
    refine hderiv.congr_deriv ?_
    unfold witnessPKSec43 at hsum ⊢
    dsimp at hsum ⊢
    linarith
  · -- (4) Appendix D Table 4 Ultradian endocrine exact quantities & 1000x meal Erratum 5b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ultradianKappa witnessUltradianTable4; norm_num
    · unfold ultradianInsTrace witnessUltradianTable4; norm_num
    · unfold ultradianInsDet witnessUltradianTable4; norm_num
    · unfold witnessUltradianTable4; norm_num
    · unfold witnessUltradianTable4; norm_num
    · unfold ultradianGlucoseCeiling witnessUltradianTable4; norm_num
    · unfold witnessUltradianTable4; norm_num
    · unfold witnessUltradianTable4; norm_num
    · unfold witnessUltradianTable4; norm_num
    · unfold ultradianMealInflow witnessUltradianTable4; simp; norm_num
    · unfold ultradianMealInflow witnessUltradianTable4; simp; norm_num
    · unfold ultradianMealInflow witnessUltradianTable4; simp; norm_num
    · unfold ultradianMealInflow witnessUltradianTable4; simp; norm_num

end

end BioProblems.BiochemicallyInformedNeuralODE
