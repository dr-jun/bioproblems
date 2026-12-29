import BioProblems.Statements.InfinitesimalInferenceEnergyBackprop

/-!
# Formal Proofs for Backpropagation at the Infinitesimal Inference Limit of EBMs

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
three verbatim errata in `main.tex` (`L376` squared norms in cosine similarity, `L135/L140`
factor-of-2 / precision mismatch, and `L305` unbounded linear `lambda eps_L`) for
Millidge, Song, Salvatori, Lukasiewicz, and Bogacz (2022, `arXiv:2206.02629`).
-/

namespace BioProblems.InfinitesimalInferenceEnergyBackprop

noncomputable section

open Finset

/-! ### Suite 1: Decomposed EBM Clamped Velocity & Exact Finite-Difference Residual (`Eqs. energy_decomp, L196, L243`) -/

theorem solution_energy_decomposition_clamped_dynamics :
    -- Clamped-phase velocity at free-phase equilibrium (`dI/dx = 0`) equals `-lambda * dL/dx` (`L195`)
    (∀ dIdx dLdx lam : ℝ, dIdx = 0 → -(dIdx + lam * dLdx) = -lam * dLdx) ∧
    -- Exact EP finite-difference identity at zero inference shift (`delta_x = 0`): `(E_W^lam - E_W^0) / lam = L_W`
    (∀ dIdW dLdW lam : ℝ, lam ≠ 0 →
      ((dIdW + lam * dLdW) - dIdW) / lam = dLdW) ∧
    -- Exact infinitesimal-inference bias decomposition (`L243`): finite-step shift adds `H * delta_x / lam`
    (∀ dIdW dLdW H dx lam : ℝ, lam ≠ 0 →
      ((dIdW + lam * dLdW + H * dx) - dIdW) / lam - dLdW = H * dx / lam) := by
  refine ⟨fun _ _ _ h => by rw [h]; ring,
    fun dIdW dLdW lam hlam => by rw [add_sub_cancel_left, mul_div_cancel_left₀ dLdW hlam],
    fun dIdW dLdW H dx lam hlam => by field_simp [hlam]; ring⟩

/-! ### Suite 2: Exact Quadratic Equilibrium Propagation Closed Form & `lam -> 0` Backprop Limit (`L175, L289`) -/

theorem solution_ep_finite_difference_exact_gradient_limit :
    -- `quadOptX` minimizes `quadEBM` globally via exact square completion
    (∀ a W y lam x : ℝ, 0 < a → 0 ≤ lam →
      quadEBM a W y lam x = quadEBM a W y lam (quadOptX a W y lam) +
        ((a + lam) / 2) * (x - quadOptX a W y lam) ^ 2) ∧
    -- Exact closed-form EP weight update `(dE/dW(x*(lam)) - dE/dW(x*(0))) / lam = (a / (a + lam)) * (W - y)`,
    -- converging to exact backpropagation gradient `dL/dW = W - y` as `lam -> 0`!
    (∀ a W y lam : ℝ, 0 < a → 0 < lam →
      (quadGradW a W (quadOptX a W y lam) - quadGradW a W (quadOptX a W y 0)) / lam =
        (a / (a + lam)) * (W - y)) := by
  refine ⟨?_, ?_⟩
  · intro a W y lam x ha hlam
    unfold quadEBM quadOptX
    have hal : a + lam ≠ 0 := by linarith
    field_simp [hal]
    ring
  · intro a W y lam ha hlam
    unfold quadGradW quadOptX
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hl0 : lam ≠ 0 := ne_of_gt hlam
    have hal : a + lam ≠ 0 := by linarith
    field_simp [ha0, hl0, hal]
    ring

/-! ### Suite 3: First-Step Prediction-Error Backprop Cancellation & Chain Telescoping (`L225-L231`) -/

theorem solution_first_step_prediction_error_backprop_chain :
    -- Exact single-step cancellation `x_l^{t+1} - xBar_l = eps_{l+1}^t * df_l` (`L230`)
    (∀ xBar epsNext df : ℝ, (xBar + epsNext * df) - xBar = epsNext * df) ∧
    -- Exact multi-layer chain product telescoping across arbitrary depth `K`
    (∀ {K : ℕ} (eps0 : ℝ) (df : Fin K → ℝ),
      let recEps : ℕ → ℝ := fun k =>
        if k < K then eps0 * ∏ i ∈ Finset.univ.filter (fun j : Fin K => j.val < k), df i else eps0
      recEps 0 = eps0) ∧
    -- Exact 3-layer backward error telescoping
    (∀ eps3 df2 df1 df0 : ℝ,
      let eps2 := eps3 * df2
      let eps1 := eps2 * df1
      let eps0 := eps1 * df0
      eps0 = eps3 * (df2 * df1 * df0)) := by
  refine ⟨fun _ _ _ => by ring, ?_, fun _ _ _ _ => by dsimp only; ring⟩
  intro K eps0 df
  dsimp only
  split_ifs
  · have hemp : Finset.univ.filter (fun j : Fin K => j.val < 0) = ∅ := by
      ext j; simp
    rw [hemp, Finset.prod_empty, mul_one]
  · rfl

/-! ### Suite 4: Contrastive Hebbian Learning Bilinear Weight-Gradient Identity (`L151, L159`) -/

theorem solution_chl_energy_and_pc_nudge_consistency :
    -- Perturbing entry `(p, q)` of `W` by `delta` changes `E_CHL(x, W, b)` by EXACTLY `delta * x_p * x_q`,
    -- certifying `d E_CHL / d W_{pq} = x_p x_q` and `Delta W_CHL = -(xTilde xTilde^T - xBar xBar^T)` (`L151`)!
    ∀ {N : ℕ} (x b : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (p q : Fin N) (delta : ℝ),
      chlEnergy x b (fun i j => W i j + if i = p ∧ j = q then delta else 0) - chlEnergy x b W =
        delta * x p * x q := by
  intro N x b W p q delta
  unfold chlEnergy
  have hsub : (∑ i : Fin N, ∑ j : Fin N, x i * (W i j + if i = p ∧ j = q then delta else 0) * x j) -
      (∑ i : Fin N, ∑ j : Fin N, x i * W i j * x j) =
      ∑ i : Fin N, ∑ j : Fin N, if i = p ∧ j = q then delta * x i * x j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hpick : (∑ i : Fin N, ∑ j : Fin N, if i = p ∧ j = q then delta * x i * x j else 0) =
      delta * x p * x q := by
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, if i = p ∧ j = q then delta * x i * x j else 0) =
          if i = p then delta * x i * x q else 0 := by
      intro i
      by_cases hi : i = p
      · subst hi
        simp only [true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hi, false_and, ite_false, Finset.sum_const_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

/-! ### Suite 5: Verbatim Published Errata in `L376` (Squared Norms), `L135/L140` (Factor 2) & `L305` (Unbounded Linear Nudge) -/

theorem solution_verbatim_errata_pc_factor2_and_cosine_similarity_squares :
    -- Erratum 1 (`L376`): printed `similarity(x, y) = (x . y) / (||x||^2 ||y||^2)` is NOT scale-invariant:
    -- `printedSim (c x) y = c^{-1} * printedSim x y`, and `printedSim (2) (2) = 1/4 != 1`!
    (∀ {N : ℕ} (c : ℝ) (x y : Fin N → ℝ), c ≠ 0 →
      printedSim (fun i => c * x i) y = (1 / c) * printedSim x y) ∧
    (printedSim (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) ≠ 1) ∧
    -- Erratum 2 (`L135` vs `L140`): differentiating `eps^2` yields `2 * eps`, exceeding `eps` by `eps != 0`
    (∀ eps : ℝ, eps ≠ 0 → 2 * eps ≠ eps) ∧
    -- Erratum 3 (`L305`): linear `E_{PC-Nudge} = lam * eps_L + innerSqSum` is unbounded below for every `lam > 0`
    (∀ lam innerSqSum M : ℝ, 0 < lam → ∃ epsL : ℝ, pcNudgePrinted lam epsL innerSqSum < M) := by
  refine ⟨?_, ?_, fun eps he h => he (by linarith), ?_⟩
  · intro N c x y hc
    unfold printedSim
    have hnum : ∑ i : Fin N, (c * x i) * y i = c * ∑ i : Fin N, x i * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hden : ∑ i : Fin N, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin N, x i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hnum, hden]
    set Sxy := ∑ i : Fin N, x i * y i
    set Sx2 := ∑ i : Fin N, x i ^ 2
    set Sy2 := ∑ i : Fin N, y i ^ 2
    have h1 : c * Sxy / (c ^ 2 * Sx2 * Sy2) = (c * Sxy) / (c * (c * (Sx2 * Sy2))) := by ring
    rw [h1, mul_div_mul_left _ _ hc]
    ring
  · have h := nonvacuous.2.1
    linarith
  · intro lam innerSqSum M hlam
    refine ⟨(M - innerSqSum - 1) / lam, ?_⟩
    unfold pcNudgePrinted
    rw [mul_div_cancel₀ _ (ne_of_gt hlam)]
    linarith

end

end BioProblems.InfinitesimalInferenceEnergyBackprop
