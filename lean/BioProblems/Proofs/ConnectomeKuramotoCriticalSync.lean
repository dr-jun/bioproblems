import BioProblems.Statements.ConnectomeKuramotoCriticalSync

/-!
# Formal Proofs for Critical Synchronization Dynamics of the Kuramoto Model on Connectome Graphs

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering weighted-connectome Kuramoto mean-frequency conservation and rotational symmetry,
XY/synchronization potential-energy Lyapunov gradient flow for symmetric and homeostatic
connectomes, complex Kuramoto order parameter bounds and variance susceptibility positivity,
critical dynamical scaling, exponential-grid local slope `eta_eff`, spectral lower critical
dimension `d_l = 4`, heavy-tail duration integrals, and 5 verbatim published errata audited
directly against `arXiv:1903.00385` (`article.tex`) for Geza Odor and Jeffrey Kelling (2019,
*Scientific Reports* 9:19621).
-/

namespace BioProblems.ConnectomeKuramotoCriticalSync

noncomputable section

open Finset

/-! ### Helper Lemmas -/

private lemma symm_weighted_sin_sum_zero {N : ℕ} (W : Fin N → Fin N → ℝ) (θ : Fin N → ℝ)
    (hSym : ∀ i j, W i j = W j i) :
    ∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ j - θ i) = 0 := by
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ j - θ i) =
        -(∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ j - θ i)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSym j i, ← neg_sub (θ j) (θ i), Real.sin_neg]
    ring
  linarith

private lemma orderParamSq_eq_pairwise_cos {N : ℕ} (θ : Fin N → ℝ) :
    orderParamSq θ =
      (∑ j : Fin N, ∑ k : Fin N, Real.cos (θ j - θ k)) / (N : ℝ) ^ 2 := by
  unfold orderParamSq
  congr 1
  have hcos :
      (∑ j : Fin N, Real.cos (θ j)) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, Real.cos (θ j) * Real.cos (θ k) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hsin :
      (∑ j : Fin N, Real.sin (θ j)) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, Real.sin (θ j) * Real.sin (θ k) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hcos, hsin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.cos_sub]

private lemma expTimeGrid_ge_two (k : ℕ) : (2 : ℝ) ≤ expTimeGrid k := by
  unfold expTimeGrid
  have hpow : (1 : ℝ) ≤ (108 / 100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

private lemma expTimeGrid_strictMono : StrictMono expTimeGrid := by
  intro a b hab
  unfold expTimeGrid
  have hlt : (108 / 100 : ℝ) ^ a < (108 / 100 : ℝ) ^ b :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 108 / 100) hab
  linarith

private lemma hasDerivAt_kuramotoPotential {N : ℕ} (W : Fin N → Fin N → ℝ) (K : ℝ)
    (hSym : ∀ i j, W i j = W j i) (θ : ℝ → Fin N → ℝ) (v : Fin N → ℝ) (t₀ : ℝ)
    (hθ : ∀ i : Fin N, HasDerivAt (fun t => θ t i) (v i) t₀) :
    HasDerivAt (fun t => kuramotoPotential W K (θ t))
      (-(∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * v i)) t₀ := by
  have hinner :
      HasDerivAt
        (fun t => ∑ i : Fin N, ∑ j : Fin N, W i j * Real.cos (θ t j - θ t i))
        (∑ i : Fin N, ∑ j : Fin N,
          W i j * (-(Real.sin (θ t₀ j - θ t₀ i)) * (v j - v i))) t₀ := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hsub : HasDerivAt (fun t => θ t j - θ t i) (v j - v i) t₀ := (hθ j).sub (hθ i)
    have hcos : HasDerivAt (fun t => Real.cos (θ t j - θ t i))
        (-Real.sin (θ t₀ j - θ t₀ i) * (v j - v i)) t₀ := hsub.cos
    exact hcos.const_mul (W i j)
  have hpot := hinner.const_mul (-(K / 2))
  have hval :
      -(K / 2) *
          (∑ i : Fin N, ∑ j : Fin N, W i j * (-Real.sin (θ t₀ j - θ t₀ i) * (v j - v i))) =
        -(∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * v i) := by
    have hsplit :
        ∑ i : Fin N, ∑ j : Fin N, W i j * (-Real.sin (θ t₀ j - θ t₀ i) * (v j - v i)) =
          (∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) * v i) -
          (∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) * v j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hflip :
        ∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) * v j =
          -(∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) * v i) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSym j i, ← neg_sub (θ t₀ j) (θ t₀ i), Real.sin_neg]
      ring
    rw [hsplit, hflip]
    have hfactor :
        ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * v i =
          K * ∑ i : Fin N, ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hfactor]
    ring
  rw [hval] at hpot
  exact hpot

/-! ### Suite 1: Weighted-Connectome Kuramoto Conservation & Rotational Symmetry (`Eq. 2`, `L342`) -/

theorem solution_weighted_kuramoto_conservation_and_symmetry :
    -- (1) Global U(1) rotational invariance of the weighted Kuramoto vector field
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (ω θ : Fin N → ℝ) (K α : ℝ) (i : Fin N),
      kuramotoRHS W ω K (fun j => θ j + α) i = kuramotoRHS W ω K θ i) ∧
    -- (2) Symmetric raw connectome exact unweighted mean-frequency conservation
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (ω θ : Fin N → ℝ) (K : ℝ),
      (∀ i j, W i j = W j i) →
      ∑ i : Fin N, kuramotoRHS W ω K θ i = ∑ i : Fin N, ω i) ∧
    -- (3) Homeostatic normalized connectome: unit row sum, detailed balance, and exact strength-weighted conservation
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (ω θ : Fin N → ℝ) (K : ℝ),
      (∀ i j, W i j = W j i) → (∀ i, 0 < nodeStrength W i) →
      (∀ i, ∑ j : Fin N, homeostaticWeight W i j = 1) ∧
      (∀ i j, nodeStrength W i * homeostaticWeight W i j =
        nodeStrength W j * homeostaticWeight W j i) ∧
      ∑ i : Fin N, nodeStrength W i * kuramotoRHS (homeostaticWeight W) ω K θ i =
        ∑ i : Fin N, nodeStrength W i * ω i) ∧
    -- (4) Heterogeneous witness: homeostatic normalization breaks unweighted conservation while preserving strength-weighted sum
    (let θw : Fin 3 → ℝ := ![0, Real.pi / 2, 0]
     ∑ i : Fin 3, kuramotoRHS (homeostaticWeight path3W) (fun _ => 0) 1 θw i = 1 ∧
     ∑ i : Fin 3, nodeStrength path3W i *
       kuramotoRHS (homeostaticWeight path3W) (fun _ => 0) 1 θw i = 0) ∧
    -- (5) Phase-locked synchronous state for identical frequencies on any weighted/inhibitory graph
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (Ω K α : ℝ) (i : Fin N),
      kuramotoRHS W (fun _ => Ω) K (fun _ => α) i = Ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N W ω θ K α i
    unfold kuramotoRHS
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  · intro N W ω θ K hSym
    unfold kuramotoRHS
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, symm_weighted_sin_sum_zero W θ hSym,
      mul_zero, add_zero]
  · intro N W ω θ K hSym hs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold homeostaticWeight
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hs i))
    · intro i j
      unfold homeostaticWeight
      rw [mul_div_cancel₀ _ (ne_of_gt (hs i)), mul_div_cancel₀ _ (ne_of_gt (hs j)), hSym i j]
    · have hterm :
          ∀ i : Fin N,
            nodeStrength W i * kuramotoRHS (homeostaticWeight W) ω K θ i =
              nodeStrength W i * ω i + K * ∑ j : Fin N, W i j * Real.sin (θ j - θ i) := by
        intro i
        unfold kuramotoRHS homeostaticWeight
        rw [mul_add, ← mul_assoc, mul_comm (nodeStrength W i) K, mul_assoc, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hs i))]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, symm_weighted_sin_sum_zero W θ hSym,
        mul_zero, add_zero]
  · dsimp only
    have hs0 : nodeStrength path3W 0 = 1 := by
      unfold nodeStrength path3W; simp [Fin.sum_univ_three]
    have hs1 : nodeStrength path3W 1 = 2 := by
      unfold nodeStrength path3W; simp [Fin.sum_univ_three]; norm_num
    have hs2 : nodeStrength path3W 2 = 1 := by
      unfold nodeStrength path3W; simp [Fin.sum_univ_three]
    constructor
    · simp only [Fin.sum_univ_three, kuramotoRHS, homeostaticWeight, hs0, hs1, hs2,
        path3W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      simp [Real.sin_pi_div_two]
      norm_num
    · simp only [Fin.sum_univ_three, kuramotoRHS, homeostaticWeight, hs0, hs1, hs2,
        path3W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      simp [Real.sin_pi_div_two]
      norm_num
  · intro N W Ω K α i
    unfold kuramotoRHS
    simp

/-! ### Suite 2: Potential-Energy & Gradient-Flow Identity for Identical Frequencies -/

theorem solution_potential_energy_and_gradient_flow :
    -- (1) Exact Lyapunov gradient-flow dissipation on symmetric raw connectome (identical frequency Omega)
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (K Ω : ℝ) (θ : ℝ → Fin N → ℝ) (t₀ : ℝ),
      (∀ i j, W i j = W j i) →
      (∀ i : Fin N, HasDerivAt (fun t => θ t i)
        (kuramotoRHS W (fun _ => Ω) K (θ t₀) i) t₀) →
      HasDerivAt (fun t => kuramotoPotential W K (θ t))
        (-(∑ i : Fin N, (kuramotoRHS W (fun _ => Ω) K (θ t₀) i - Ω) ^ 2)) t₀ ∧
      -(∑ i : Fin N, (kuramotoRHS W (fun _ => Ω) K (θ t₀) i - Ω) ^ 2) ≤ 0) ∧
    -- (2) Exact strength-weighted Lyapunov dissipation on homeostatic normalized connectome W'
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (K Ω : ℝ) (θ : ℝ → Fin N → ℝ) (t₀ : ℝ),
      (∀ i j, W i j = W j i) → (∀ i, 0 < nodeStrength W i) →
      (∀ i : Fin N, HasDerivAt (fun t => θ t i)
        (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i) t₀) →
      HasDerivAt (fun t => kuramotoPotential W K (θ t))
        (-(∑ i : Fin N, nodeStrength W i *
          (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) ^ 2)) t₀ ∧
      -(∑ i : Fin N, nodeStrength W i *
        (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) ^ 2) ≤ 0) ∧
    -- (3) Global potential bounds on nonnegative-weight connectome and coherent global minimum
    (∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) (α : ℝ),
      0 ≤ K → (∀ i j, 0 ≤ W i j) →
      -(K / 2) * totalWeight W ≤ kuramotoPotential W K θ ∧
      kuramotoPotential W K θ ≤ (K / 2) * totalWeight W ∧
      kuramotoPotential W K (fun _ => α) = -(K / 2) * totalWeight W) ∧
    -- (4) Inhibitory link sign-flip strictly raises coherent-state potential energy (frustration)
    (∀ {N : ℕ} (W W_inh : Fin N → Fin N → ℝ) (K : ℝ) (i₀ j₀ : Fin N),
      0 < K → 0 < W i₀ j₀ →
      W_inh i₀ j₀ = -W i₀ j₀ →
      (∀ i j, (i, j) ≠ (i₀, j₀) → W_inh i j = W i j) →
      kuramotoPotential W_inh K (fun _ => 0) =
        kuramotoPotential W K (fun _ => 0) + K * W i₀ j₀ ∧
      kuramotoPotential W K (fun _ => 0) < kuramotoPotential W_inh K (fun _ => 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N W K Ω θ t₀ hSym hθ
    have hd := hasDerivAt_kuramotoPotential W K hSym θ
      (fun i => kuramotoRHS W (fun _ => Ω) K (θ t₀) i) t₀ hθ
    have hrate :
        -(∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) *
            kuramotoRHS W (fun _ => Ω) K (θ t₀) i) =
          -(∑ i : Fin N, (kuramotoRHS W (fun _ => Ω) K (θ t₀) i - Ω) ^ 2) := by
      congr 1
      have h1 :
          ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) *
              kuramotoRHS W (fun _ => Ω) K (θ t₀) i =
            (∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * Ω) +
            ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold kuramotoRHS; ring
      have hΩ :
          ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * Ω = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, symm_weighted_sin_sum_zero W (θ t₀) hSym]
        ring
      rw [h1, hΩ, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold kuramotoRHS; ring
    rw [hrate] at hd
    refine ⟨hd, ?_⟩
    have hnn : 0 ≤ ∑ i : Fin N, (kuramotoRHS W (fun _ => Ω) K (θ t₀) i - Ω) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  · intro N W K Ω θ t₀ hSym hs hθ
    have hd := hasDerivAt_kuramotoPotential W K hSym θ
      (fun i => kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i) t₀ hθ
    have hcoup :
        ∀ i : Fin N,
          K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i) =
            nodeStrength W i * (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) := by
      intro i
      unfold kuramotoRHS homeostaticWeight
      have hsub :
          Ω + K * ∑ j : Fin N, W i j / nodeStrength W i * Real.sin (θ t₀ j - θ t₀ i) - Ω =
            K * ∑ j : Fin N, W i j / nodeStrength W i * Real.sin (θ t₀ j - θ t₀ i) := by ring
      conv_rhs =>
        rw [hsub, ← mul_assoc, mul_comm (nodeStrength W i) K, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hs i))]
    have hrate :
        -(∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) *
            kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i) =
          -(∑ i : Fin N, nodeStrength W i *
            (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) ^ 2) := by
      congr 1
      have hsplit :
          ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) *
              kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i =
            (∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * Ω) +
            ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) *
              (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hΩ :
          ∑ i : Fin N, (K * ∑ j : Fin N, W i j * Real.sin (θ t₀ j - θ t₀ i)) * Ω = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, symm_weighted_sin_sum_zero W (θ t₀) hSym]
        ring
      rw [hsplit, hΩ, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoup i]; ring
    rw [hrate] at hd
    refine ⟨hd, ?_⟩
    have hnn :
        0 ≤ ∑ i : Fin N, nodeStrength W i *
          (kuramotoRHS (homeostaticWeight W) (fun _ => Ω) K (θ t₀) i - Ω) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hs i)) (sq_nonneg _)
    linarith
  · intro N W K θ α hK hW
    have hle : ∑ i : Fin N, ∑ j : Fin N, W i j * Real.cos (θ j - θ i) ≤ totalWeight W := by
      unfold totalWeight
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      calc W i j * Real.cos (θ j - θ i) ≤ W i j * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hW i j)
        _ = W i j := mul_one _
    have hge : -(totalWeight W) ≤ ∑ i : Fin N, ∑ j : Fin N, W i j * Real.cos (θ j - θ i) := by
      unfold totalWeight
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      calc -(W i j) = W i j * (-1) := by ring
        _ ≤ W i j * Real.cos (θ j - θ i) :=
            mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (hW i j)
    refine ⟨?_, ?_, ?_⟩
    · unfold kuramotoPotential; nlinarith
    · unfold kuramotoPotential; nlinarith
    · unfold kuramotoPotential totalWeight
      simp
  · intro N W W_inh K i₀ j₀ hK hWpos hflip hother
    have hsum :
        (∑ i : Fin N, ∑ j : Fin N, W_inh i j) =
          (∑ i : Fin N, ∑ j : Fin N, W i j) - 2 * W i₀ j₀ := by
      have hdiff :
          (∑ i : Fin N, ∑ j : Fin N, W_inh i j) - (∑ i : Fin N, ∑ j : Fin N, W i j) =
            ∑ i : Fin N, ∑ j : Fin N, (W_inh i j - W i j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => (by rw [Finset.sum_sub_distrib])
      have heval :
          ∑ i : Fin N, ∑ j : Fin N, (W_inh i j - W i j) = -2 * W i₀ j₀ := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [hflip]; ring
          · intro j _ hj
            rw [hother i₀ j (fun h => hj (Prod.mk.inj h).2), sub_self]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hother i j (fun h => hi (Prod.mk.inj h).1), sub_self]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      linarith
    have heq :
        kuramotoPotential W_inh K (fun _ => 0) =
          kuramotoPotential W K (fun _ => 0) + K * W i₀ j₀ := by
      unfold kuramotoPotential
      simp only [sub_self, Real.cos_zero, mul_one]
      rw [hsum]; ring
    exact ⟨heq, by nlinarith⟩

/-! ### Suite 3: Order Parameter `R in [0, 1]` & Variance Susceptibility Positivity (`Eq. 3`, `L246`) -/

theorem solution_order_parameter_and_susceptibility :
    -- (1) Equivalence of Complex modulus (Eq. 3) with real cosine/sine & pairwise-cosine forms
    (∀ {N : ℕ} (θ : Fin N → ℝ), 0 < N →
      ‖complexOrderParam θ‖ = orderParam θ ∧
      orderParamSq θ = (∑ j : Fin N, ∑ k : Fin N, Real.cos (θ j - θ k)) / (N : ℝ) ^ 2) ∧
    -- (2) Exact bounds R in [0, 1], U(1) invariance, coherent saturation R = 1, incoherent zero witness
    (∀ {N : ℕ} (θ : Fin N → ℝ) (α : ℝ), 0 < N →
      0 ≤ orderParam θ ∧ orderParam θ ≤ 1 ∧
      orderParam (fun j => θ j + α) = orderParam θ ∧
      orderParam (fun _ : Fin N => α) = 1) ∧
    (∀ m : ℕ, 0 < m →
      orderParam (fun k : Fin (m + m) => if k.val < m then (0 : ℝ) else Real.pi) = 0) ∧
    -- (3) Variance susceptibility nonnegativity, exact variance identity, zero iff constant, Popoviciu upper bound N/4
    (∀ {M : ℕ} (N : ℕ) (r : Fin M → ℝ), 0 < N → 0 < M → (∀ m, 0 ≤ r m ∧ r m ≤ 1) →
      0 ≤ kuramotoSusceptibility N r ∧
      sampleVar r = sampleMean (fun m => (r m) ^ 2) - (sampleMean r) ^ 2 ∧
      (kuramotoSusceptibility N r = 0 ↔ ∀ m, r m = sampleMean r) ∧
      kuramotoSusceptibility N r ≤ (N : ℝ) / 4) ∧
    -- (4) Incoherent noise floor R_T = 1/sqrt(N) and published KKI-18 / 2dll graph statistics
    ((∀ N : ℕ, 0 < N →
        (incoherentThreshold N) ^ 2 = 1 / (N : ℝ) ∧
        0 < incoherentThreshold N ∧ incoherentThreshold N ≤ 1) ∧
      incoherentThreshold lattice2dllN = 1 / 6000 ∧
      cmk2016MaxN < lattice2dllN ∧
      (10328 / 100 : ℝ) < (2 * (kki18Edges : ℝ)) / (kki18Nodes : ℝ) ∧
      (2 * (kki18Edges : ℝ)) / (kki18Nodes : ℝ) < (10329 / 100 : ℝ) ∧
      kki18Modules * kki18MinModule < kki18Nodes ∧
      kki18Nodes < kki18Modules * kki18MaxModule) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N θ hN
    refine ⟨?_, orderParamSq_eq_pairwise_cos θ⟩
    unfold complexOrderParam orderParam orderParamSq
    set S : ℂ := ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))
    have hre : S.re = ∑ j : Fin N, Real.cos (θ j) := by
      simp only [S, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : S.im = ∑ j : Fin N, Real.sin (θ j) := by
      simp only [S, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hSnorm : ‖S‖ = Real.sqrt (S.re ^ 2 + S.im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    rw [hSnorm, hre, him, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hNpos),
      inv_mul_eq_div]
  · intro N θ α hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsq_le : orderParamSq θ ≤ 1 := by
      rw [orderParamSq_eq_pairwise_cos]
      have hsum_le : ∑ j : Fin N, ∑ k : Fin N, Real.cos (θ j - θ k) ≤ (N : ℝ) ^ 2 := by
        calc ∑ j : Fin N, ∑ k : Fin N, Real.cos (θ j - θ k)
            ≤ ∑ _j : Fin N, ∑ _k : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Real.cos_le_one _
          _ = (N : ℝ) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]
      exact (div_le_one (sq_pos_of_pos hNpos)).mpr hsum_le
    refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_⟩
    · calc orderParam θ = Real.sqrt (orderParamSq θ) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq_le
        _ = 1 := Real.sqrt_one
    · unfold orderParam
      rw [orderParamSq_eq_pairwise_cos, orderParamSq_eq_pairwise_cos]
      congr 2
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring_nf
    · unfold orderParam
      rw [orderParamSq_eq_pairwise_cos]
      have hsum : ∑ _j : Fin N, ∑ _k : Fin N, Real.cos (α - α) = (N : ℝ) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]
      rw [hsum, div_self (ne_of_gt (sq_pos_of_pos hNpos)), Real.sqrt_one]
  · intro m hm
    unfold orderParam orderParamSq
    have hcos_zero :
        ∑ k : Fin (m + m), Real.cos (if k.val < m then (0 : ℝ) else Real.pi) = 0 := by
      have hsplit := Fin.sum_univ_add (a := m) (b := m)
        (f := fun k : Fin (m + m) => Real.cos (if k.val < m then (0 : ℝ) else Real.pi))
      rw [hsplit]
      have h1 : ∑ i : Fin m, Real.cos (if (Fin.castAdd m i).val < m then (0 : ℝ) else Real.pi) =
          (m : ℝ) := by
        have hterm : ∀ i : Fin m,
            Real.cos (if (Fin.castAdd m i).val < m then (0 : ℝ) else Real.pi) = 1 := by
          intro i
          simp [Fin.castAdd, i.isLt]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        simp
      have h2 : ∑ i : Fin m, Real.cos (if (Fin.natAdd m i).val < m then (0 : ℝ) else Real.pi) =
          -(m : ℝ) := by
        have hterm : ∀ i : Fin m,
            Real.cos (if (Fin.natAdd m i).val < m then (0 : ℝ) else Real.pi) = -1 := by
          intro i
          have hnot : ¬ (m + i.val < m) := by omega
          simp [Fin.natAdd, hnot, Real.cos_pi]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        simp
      rw [h1, h2, add_neg_cancel]
    have hsin_zero :
        ∑ k : Fin (m + m), Real.sin (if k.val < m then (0 : ℝ) else Real.pi) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> simp [Real.sin_pi]
    rw [hcos_zero, hsin_zero]
    simp
  · intro M N r hN hM hr
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hvar_nn : 0 ≤ sampleVar r :=
      div_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _) (le_of_lt hMpos)
    have hvar_id : sampleVar r = sampleMean (fun m => (r m) ^ 2) - (sampleMean r) ^ 2 := by
      unfold sampleVar sampleMean
      have hexp :
          ∑ m : Fin M, (r m - (∑ k : Fin M, r k) / (M : ℝ)) ^ 2 =
            (∑ m : Fin M, (r m) ^ 2) - ((∑ k : Fin M, r k) ^ 2) / (M : ℝ) := by
        set μ := (∑ k : Fin M, r k) / (M : ℝ)
        have h1 :
            ∑ m : Fin M, (r m - μ) ^ 2 =
              (∑ m : Fin M, (r m) ^ 2) - 2 * μ * (∑ m : Fin M, r m) + (M : ℝ) * μ ^ 2 := by
          have hterm : ∀ m : Fin M, (r m - μ) ^ 2 = (r m) ^ 2 - 2 * μ * r m + μ ^ 2 := fun m => by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1]
        have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
        dsimp only [μ]
        field_simp [hMne]
        ring
      rw [hexp]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      field_simp [hMne]
    refine ⟨mul_nonneg (le_of_lt hNpos) hvar_nn, hvar_id, ?_, ?_⟩
    · constructor
      · intro hzero m
        unfold kuramotoSusceptibility sampleVar at hzero
        have hsum0 : ∑ k : Fin M, (r k - sampleMean r) ^ 2 = 0 := by
          have hdiv0 : (∑ k : Fin M, (r k - sampleMean r) ^ 2) / (M : ℝ) = 0 :=
            (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hNpos)
          exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hMpos)
        have hsq0 : (r m - sampleMean r) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 m (Finset.mem_univ m)
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro hconst
        unfold kuramotoSusceptibility sampleVar
        have hsum0 : ∑ m : Fin M, (r m - sampleMean r) ^ 2 = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [hconst m, sub_self, sq, mul_zero]
        rw [hsum0, zero_div, mul_zero]
    · have hpop : sampleVar r ≤ 1 / 4 := by
        have hshift :
            sampleVar r =
              sampleMean (fun m => (r m - 1 / 2) ^ 2) - (sampleMean r - 1 / 2) ^ 2 := by
          rw [hvar_id]
          unfold sampleMean
          have hexp :
              ∑ m : Fin M, (r m - 1 / 2) ^ 2 =
                (∑ m : Fin M, (r m) ^ 2) - (∑ m : Fin M, r m) + (M : ℝ) / 4 := by
            have hterm : ∀ m : Fin M, (r m - 1 / 2) ^ 2 = (r m) ^ 2 - r m + 1 / 4 := fun m => by ring
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hexp]
          have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
          field_simp [hMne]
          ring
        have hbound : sampleMean (fun m => (r m - 1 / 2) ^ 2) ≤ 1 / 4 := by
          unfold sampleMean
          have hsum_le : ∑ m : Fin M, (r m - 1 / 2) ^ 2 ≤ (M : ℝ) * (1 / 4) := by
            calc ∑ m : Fin M, (r m - 1 / 2) ^ 2
                ≤ ∑ _m : Fin M, (1 / 4 : ℝ) := Finset.sum_le_sum fun m _ => by
                  have hlo := (hr m).1
                  have hhi := (hr m).2
                  nlinarith
              _ = (M : ℝ) * (1 / 4) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_le_iff₀ hMpos]
          linarith
        nlinarith [sq_nonneg (sampleMean r - 1 / 2)]
      unfold kuramotoSusceptibility
      nlinarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNge1
      unfold incoherentThreshold
      refine ⟨?_, div_pos one_pos hsq_pos, (div_le_one hsq_pos).mpr hsq_ge1⟩
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hNpos)]
    · unfold incoherentThreshold lattice2dllN
      have hsq : Real.sqrt (36000000 : ℝ) = 6000 := by
        rw [show (36000000 : ℝ) = 6000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      push_cast
      rw [hsq]
    · unfold cmk2016MaxN lattice2dllN; norm_num
    · unfold kki18Edges kki18Nodes; norm_num
    · unfold kki18Edges kki18Nodes; norm_num
    · unfold kki18Modules kki18MinModule kki18Nodes; norm_num
    · unfold kki18Modules kki18MaxModule kki18Nodes; norm_num

/-! ### Suite 4: Critical Dynamical Scaling, Local Slope `eta_eff` & Spectral Dimension (`Eqs. 1, 4-8`) -/

theorem solution_critical_scaling_local_slope_and_dimension :
    -- (1) Exponential grid strict monotonicity & crossing midpoint bracketing (Eq. 6)
    (∀ k : ℕ, 2 ≤ expTimeGrid k ∧ expTimeGrid k < expTimeGrid (k + 1) ∧
      expTimeGrid k < crossingMidpoint k ∧ crossingMidpoint k < expTimeGrid (k + 1)) ∧
    -- (2) Exact recovery of pure power-law exponent by eta_eff (Eq. 7) & logSlope (Eq. 1)
    (∀ C η : ℝ, 0 < C → ∀ k : ℕ, etaEff (fun t => C * t ^ η) k = η) ∧
    (∀ C d r₁ r₂ : ℝ, 0 < C → 0 < r₁ → r₁ < r₂ → logSlope (fun r => C * r ^ d) r₁ r₂ = d) ∧
    -- (3) Correction-to-scaling curvature diagnostic for supercritical / subcritical veering
    (∀ C η : ℝ, 0 < C → ∀ (f : ℝ → ℝ) (k : ℕ),
      0 < f (expTimeGrid k) → 0 < f (expTimeGrid (k + 3)) →
      (η < etaEff (fun t => C * t ^ η * f t) k ↔ f (expTimeGrid k) < f (expTimeGrid (k + 3))) ∧
      (etaEff (fun t => C * t ^ η * f t) k < η ↔ f (expTimeGrid (k + 3)) < f (expTimeGrid k))) ∧
    -- (4) Exact crossover matching between Eq. (4) & Eq. (5): zTilde * (eta + delta) = 1/2
    (∀ N η δ zTilde : ℝ, 1 < N → ∀ (fUp fDown : ℝ → ℝ),
      0 < fUp 1 → fUp 1 = fDown 1 →
      (growthScaling N (N ^ zTilde) η zTilde fUp = decayScaling N (N ^ zTilde) δ zTilde fDown ↔
        zTilde * (η + δ) = 1 / 2)) ∧
    -- (5) Spectral lower critical dimension d_l = 4 infrared integral & heavy-tail duration regime 1 < tau <= 2
    ((∀ ds eps Λ : ℝ, 0 < eps → eps < Λ → 4 < ds →
        irPhaseVariance ds eps Λ = (Λ ^ (ds / 2 - 2) - eps ^ (ds / 2 - 2)) / (ds / 2 - 2) ∧
        irPhaseVariance ds eps Λ < Λ ^ (ds / 2 - 2) / (ds / 2 - 2)) ∧
      (∀ eps Λ : ℝ, 0 < eps → eps < Λ →
        irPhaseVariance 4 eps Λ = Real.log (Λ / eps)) ∧
      (∀ τ t₀ B : ℝ, 1 < τ → 0 < t₀ → t₀ < B →
        tailNormIntegral τ t₀ B = (t₀ ^ (1 - τ) - B ^ (1 - τ)) / (τ - 1) ∧
        tailNormIntegral τ t₀ B < t₀ ^ (1 - τ) / (τ - 1)) ∧
      (∀ t₀ B : ℝ, 0 < t₀ → t₀ < B →
        tailNormIntegral 1 t₀ B = Real.log (B / t₀) ∧
        tailMeanIntegral 2 t₀ B = Real.log (B / t₀)) ∧
      (∀ τ t₀ B : ℝ, 1 < τ → τ < 2 → 0 < t₀ → t₀ < B →
        tailMeanIntegral τ t₀ B = (B ^ (2 - τ) - t₀ ^ (2 - τ)) / (2 - τ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hge := expTimeGrid_ge_two k
    have hlt := expTimeGrid_strictMono (Nat.lt_succ_self k)
    unfold crossingMidpoint
    exact ⟨hge, hlt, by linarith, by linarith⟩
  · intro C η hC k
    have ht1 : 0 < expTimeGrid k := by linarith [expTimeGrid_ge_two k]
    have ht2 : 0 < expTimeGrid (k + 3) := by linarith [expTimeGrid_ge_two (k + 3)]
    have hlt : expTimeGrid k < expTimeGrid (k + 3) := expTimeGrid_strictMono (by omega)
    have hden : Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log ht1 hlt))
    unfold etaEff
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht2 η)),
      Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht1 η)),
      Real.log_rpow ht2, Real.log_rpow ht1]
    have hnum :
        Real.log C + η * Real.log (expTimeGrid (k + 3)) -
            (Real.log C + η * Real.log (expTimeGrid k)) =
          η * (Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k)) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hden]
  · intro C d r₁ r₂ hC hr₁ hlt
    have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
    have hden : Real.log r₂ - Real.log r₁ ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log hr₁ hlt))
    unfold logSlope
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hr₂ d)),
      Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hr₁ d)),
      Real.log_rpow hr₂, Real.log_rpow hr₁]
    have hnum :
        Real.log C + d * Real.log r₂ - (Real.log C + d * Real.log r₁) =
          d * (Real.log r₂ - Real.log r₁) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hden]
  · intro C η hC f k hf1 hf2
    have ht1 : 0 < expTimeGrid k := by linarith [expTimeGrid_ge_two k]
    have ht2 : 0 < expTimeGrid (k + 3) := by linarith [expTimeGrid_ge_two (k + 3)]
    have hlt : expTimeGrid k < expTimeGrid (k + 3) := expTimeGrid_strictMono (by omega)
    have hden_pos : 0 < Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k) :=
      sub_pos.mpr (Real.log_lt_log ht1 hlt)
    have hdecomp :
        etaEff (fun t => C * t ^ η * f t) k =
          η + (Real.log (f (expTimeGrid (k + 3))) - Real.log (f (expTimeGrid k))) /
            (Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k)) := by
      unfold etaEff
      have hmul1 : C * expTimeGrid k ^ η ≠ 0 :=
        mul_ne_zero (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht1 η))
      have hmul2 : C * expTimeGrid (k + 3) ^ η ≠ 0 :=
        mul_ne_zero (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht2 η))
      rw [Real.log_mul hmul2 (ne_of_gt hf2), Real.log_mul hmul1 (ne_of_gt hf1),
        Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht2 η)),
        Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos ht1 η)),
        Real.log_rpow ht2, Real.log_rpow ht1]
      have hden_ne : Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k) ≠ 0 :=
        ne_of_gt hden_pos
      field_simp [hden_ne]
      ring
    rw [hdecomp]
    constructor
    · constructor
      · intro hgt
        have hpos : 0 < (Real.log (f (expTimeGrid (k + 3))) - Real.log (f (expTimeGrid k))) /
            (Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k)) := by linarith
        have hl : Real.log (f (expTimeGrid k)) < Real.log (f (expTimeGrid (k + 3))) := by
          have := (div_pos_iff_of_pos_right hden_pos).mp hpos; linarith
        exact (Real.log_lt_log_iff hf1 hf2).mp hl
      · intro hflt
        have hl : 0 < Real.log (f (expTimeGrid (k + 3))) - Real.log (f (expTimeGrid k)) :=
          sub_pos.mpr (Real.log_lt_log hf1 hflt)
        have hpos := div_pos hl hden_pos
        linarith
    · constructor
      · intro hlt'
        have hneg : (Real.log (f (expTimeGrid (k + 3))) - Real.log (f (expTimeGrid k))) /
            (Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k)) < 0 := by linarith
        have hl : Real.log (f (expTimeGrid (k + 3))) < Real.log (f (expTimeGrid k)) := by
          have := (div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2])
          linarith [this.1]
        exact (Real.log_lt_log_iff hf2 hf1).mp hl
      · intro hflt
        have hl : Real.log (f (expTimeGrid (k + 3))) - Real.log (f (expTimeGrid k)) < 0 :=
          sub_neg.mpr (Real.log_lt_log hf2 hflt)
        have hneg := div_neg_of_neg_of_pos hl hden_pos
        linarith
  · intro N η δ zTilde hN fUp fDown hfpos hfeq
    have hNpos : 0 < N := by linarith
    have hNz_pos : 0 < N ^ zTilde := Real.rpow_pos_of_pos hNpos zTilde
    unfold growthScaling decayScaling
    rw [div_self (ne_of_gt hNz_pos), ← hfeq]
    rw [← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_mul (le_of_lt hNpos),
      ← Real.rpow_add hNpos]
    constructor
    · intro h
      have hpow : N ^ (-(1 / 2 : ℝ) + zTilde * η) = N ^ (zTilde * -δ) :=
        mul_right_cancel₀ (ne_of_gt hfpos) h
      have hexp : -(1 / 2 : ℝ) + zTilde * η = zTilde * -δ :=
        (Real.rpow_right_inj hNpos (ne_of_gt hN)).mp hpow
      linarith
    · intro h
      have hexp : -(1 / 2 : ℝ) + zTilde * η = zTilde * -δ := by linarith
      rw [hexp]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ds eps Λ heps hlt hds
      have hΛ : 0 < Λ := lt_trans heps hlt
      have h0not : (0 : ℝ) ∉ Set.uIcc eps Λ := by
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        intro hmem; linarith [hmem.1]
      have hp : ds / 2 - 3 ≠ -1 := by linarith
      have hint : irPhaseVariance ds eps Λ =
          (Λ ^ (ds / 2 - 2) - eps ^ (ds / 2 - 2)) / (ds / 2 - 2) := by
        unfold irPhaseVariance
        rw [integral_rpow (Or.inr ⟨hp, h0not⟩)]
        have h1 : ds / 2 - 3 + 1 = ds / 2 - 2 := by ring
        rw [h1]
      refine ⟨hint, ?_⟩
      rw [hint]
      have hden : 0 < ds / 2 - 2 := by linarith
      have heps_pow : 0 < eps ^ (ds / 2 - 2) := Real.rpow_pos_of_pos heps _
      exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
    · intro eps Λ heps hlt
      have h0not : (0 : ℝ) ∉ Set.uIcc eps Λ := by
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        intro hmem; linarith [hmem.1]
      unfold irPhaseVariance
      have h1 : (4 : ℝ) / 2 - 3 = -1 := by norm_num
      rw [h1]
      simp_rw [Real.rpow_neg_one]
      exact integral_inv h0not
    · intro τ t₀ B hτ ht₀ hlt
      have h0not : (0 : ℝ) ∉ Set.uIcc t₀ B := by
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        intro hmem; linarith [hmem.1]
      have hp : -τ ≠ -1 := by linarith
      have hint : tailNormIntegral τ t₀ B = (t₀ ^ (1 - τ) - B ^ (1 - τ)) / (τ - 1) := by
        unfold tailNormIntegral
        rw [integral_rpow (Or.inr ⟨hp, h0not⟩)]
        have h1 : -τ + 1 = 1 - τ := by ring
        have hden : 1 - τ = -(τ - 1) := by ring
        rw [h1, hden, div_neg]
        ring
      refine ⟨hint, ?_⟩
      rw [hint]
      have hB : 0 < B := lt_trans ht₀ hlt
      have hBpow : 0 < B ^ (1 - τ) := Real.rpow_pos_of_pos hB _
      exact (div_lt_div_iff_of_pos_right (by linarith : 0 < τ - 1)).mpr (by linarith)
    · intro t₀ B ht₀ hlt
      have h0not : (0 : ℝ) ∉ Set.uIcc t₀ B := by
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        intro hmem; linarith [hmem.1]
      constructor
      · unfold tailNormIntegral
        simp_rw [Real.rpow_neg_one]
        exact integral_inv h0not
      · unfold tailMeanIntegral
        have h1 : (1 : ℝ) - 2 = -1 := by norm_num
        rw [h1]
        simp_rw [Real.rpow_neg_one]
        exact integral_inv h0not
    · intro τ t₀ B hτ1 hτ2 ht₀ hlt
      have h0not : (0 : ℝ) ∉ Set.uIcc t₀ B := by
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        intro hmem; linarith [hmem.1]
      have hp : 1 - τ ≠ -1 := by linarith
      unfold tailMeanIntegral
      rw [integral_rpow (Or.inr ⟨hp, h0not⟩)]
      have h1 : 1 - τ + 1 = 2 - τ := by ring
      rw [h1]

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:1903.00385`, `article.tex`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (L66, L305 vs L467, L472): KKI-18 threshold printed 0.001094 != 1/sqrt(804092) = 0.00111519...
    (kki18ThresholdPrinted ^ 2 * (kki18Nodes : ℝ) = 962366252912 / 10 ^ 12 ∧
      kki18ThresholdPrinted < 1115 / 1000000 ∧
      1115 / 1000000 < incoherentThreshold kki18Nodes ∧
      incoherentThreshold kki18Nodes < 1116 / 1000000 ∧
      (835536 : ℝ) < 1 / kki18ThresholdPrinted ^ 2) ∧
    -- Erratum 2 (L230, L237 vs L374): correlation volume xi ~ t^(1/zTilde), contradicting printed xi ~ t^zTilde
    ((∀ t zTilde : ℝ, 1 < t → 0 < zTilde → (t ^ zTilde = t ^ (1 / zTilde) ↔ zTilde = 1)) ∧
      (∀ zTilde : ℝ, zTilde * (mfEta + mfDelta) = 1 / 2 → zTilde = mfZTilde) ∧
      mfZTilde ≠ 1 ∧
      lattice2dllBreakdownT ^ mfZTilde < 15 ∧
      (18000000 : ℝ) < lattice2dllBreakdownT ^ (1 / mfZTilde)) ∧
    -- Erratum 3 (L377 vs L282): inverted limit 1/t -> infty; on grid t_k = 1 + 1.08^k, 1/t_k <= 1/2 and -> 0
    ((∀ k : ℕ, 0 < 1 / expTimeGrid k ∧ 1 / expTimeGrid k ≤ 1 / 2) ∧
      Filter.Tendsto (fun k : ℕ => 1 / expTimeGrid k) Filter.atTop (nhds 0)) ∧
    -- Erratum 4 (L342, L356 vs L498): row-normalization breaks symmetry whenever s_i != s_j, contradicting W''_ij = W''_ji = -W'_ij
    ((∀ {N : ℕ} (W : Fin N → Fin N → ℝ) (i j : Fin N),
        W i j = W j i → 0 < W i j → 0 < nodeStrength W i → 0 < nodeStrength W j →
        (homeostaticWeight W i j = homeostaticWeight W j i ↔
          nodeStrength W i = nodeStrength W j)) ∧
      (∀ {N : ℕ} (W W_inh : Fin N → Fin N → ℝ) (i j : Fin N),
        W i j = W j i → 0 < W i j → 0 < nodeStrength W i → 0 < nodeStrength W j →
        nodeStrength W i ≠ nodeStrength W j →
        W_inh i j = -homeostaticWeight W i j → W_inh j i = -homeostaticWeight W j i →
        W_inh i j ≠ W_inh j i) ∧
      homeostaticWeight path3W 0 1 = 1 ∧ homeostaticWeight path3W 1 0 = 1 / 2) ∧
    -- Erratum 5 (L558 vs L600 & L450 vs L479): node-inhibited eta_eff 0.23 vs 0.25 & K_c = 1.65 < 1.7
    (kki18NodeInhibEtaResults ≠ kki18NodeInhibEtaConclusion ∧
      kki18NodeInhibEtaConclusion - kki18NodeInhibEtaResults = 2 / 100 ∧
      kki18Kc < kki18SyncClaimedK ∧
      kki18CritTauT < neuroExpTauMin ∧
      neuroExpTauMin < lattice2dllCritTauT ∧
      lattice2dllCritTauT < neuroExpTauMax) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < (kki18Nodes : ℝ) := by unfold kki18Nodes; norm_num
    have hsq_pos : 0 < Real.sqrt (kki18Nodes : ℝ) := Real.sqrt_pos.mpr hNpos
    have hlo : (1115 / 1000000 : ℝ) < incoherentThreshold kki18Nodes := by
      unfold incoherentThreshold
      rw [lt_div_iff₀ hsq_pos]
      have h1 : (1115 / 1000000 : ℝ) ^ 2 * (kki18Nodes : ℝ) < 1 ^ 2 := by
        unfold kki18Nodes; norm_num
      have hsq : ((1115 / 1000000 : ℝ) * Real.sqrt (kki18Nodes : ℝ)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]; exact h1
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 1115 / 1000000) hsq_pos]
    have hhi : incoherentThreshold kki18Nodes < (1116 / 1000000 : ℝ) := by
      unfold incoherentThreshold
      rw [div_lt_iff₀ hsq_pos]
      have h1 : (1 : ℝ) ^ 2 < (1116 / 1000000 : ℝ) ^ 2 * (kki18Nodes : ℝ) := by
        unfold kki18Nodes; norm_num
      have hsq : (1 : ℝ) ^ 2 < ((1116 / 1000000 : ℝ) * Real.sqrt (kki18Nodes : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]; exact h1
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 1116 / 1000000) hsq_pos]
    refine ⟨?_, ?_, hlo, hhi, ?_⟩
    · unfold kki18ThresholdPrinted kki18Nodes; norm_num
    · unfold kki18ThresholdPrinted; norm_num
    · unfold kki18ThresholdPrinted; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t zTilde ht hz
      have htpos : 0 < t := by linarith
      rw [Real.rpow_right_inj htpos (ne_of_gt ht)]
      constructor
      · intro heq
        have hsq : zTilde ^ 2 = 1 := by
          have := congrArg (fun x => x * zTilde) heq
          rw [div_mul_cancel₀ _ (ne_of_gt hz)] at this
          linarith
        nlinarith
      · intro h1; rw [h1]; norm_num
    · intro zTilde h
      unfold mfEta mfDelta mfZTilde at *; linarith
    · unfold mfZTilde; norm_num
    · unfold lattice2dllBreakdownT mfZTilde
      have hpow5 : ((800 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) = 800 ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 800)]
        norm_num
      have hlt5 : ((800 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) < (15 : ℝ) ^ (5 : ℕ) := by
        rw [hpow5]; norm_num
      by_contra hge
      push Not at hge
      have hge5 : (15 : ℝ) ^ (5 : ℕ) ≤ ((800 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hge 5
      linarith
    · unfold lattice2dllBreakdownT mfZTilde
      have hpow2 : ((800 : ℝ) ^ (1 / (2 / 5 : ℝ))) ^ (2 : ℕ) = 800 ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 800)]
        norm_num
      have hlt2 : (18000000 : ℝ) ^ (2 : ℕ) < ((800 : ℝ) ^ (1 / (2 / 5 : ℝ))) ^ (2 : ℕ) := by
        rw [hpow2]; norm_num
      have hnn : 0 ≤ (800 : ℝ) ^ (1 / (2 / 5 : ℝ)) := by positivity
      by_contra hle
      push Not at hle
      have hle2 : ((800 : ℝ) ^ (1 / (2 / 5 : ℝ))) ^ (2 : ℕ) ≤ (18000000 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hnn hle 2
      linarith
  · refine ⟨?_, ?_⟩
    · intro k
      have hge := expTimeGrid_ge_two k
      have hpos : 0 < expTimeGrid k := by linarith
      refine ⟨div_pos one_pos hpos, ?_⟩
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) hge
    · have hpow : Filter.Tendsto (fun k : ℕ => (108 / 100 : ℝ) ^ k) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hgrid : Filter.Tendsto expTimeGrid Filter.atTop Filter.atTop := by
        unfold expTimeGrid
        exact tendsto_const_nhds.add_atTop hpow
      have hinv := tendsto_inv_atTop_zero.comp hgrid
      simpa only [Function.comp_def, one_div] using hinv
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro N W i j hSym hWpos hsi hsj
      unfold homeostaticWeight
      rw [hSym, div_eq_div_iff (ne_of_gt hsi) (ne_of_gt hsj)]
      constructor
      · intro h
        have := mul_left_cancel₀ (ne_of_gt (by rwa [← hSym] : 0 < W j i)) h
        exact this.symm
      · intro h; rw [h]
    · intro N W W_inh i j hSym hWpos hsi hsj hne h1 h2 heq
      rw [h1, h2] at heq
      have hpos : homeostaticWeight W i j = homeostaticWeight W j i := by linarith
      unfold homeostaticWeight at hpos
      rw [hSym, div_eq_div_iff (ne_of_gt hsi) (ne_of_gt hsj)] at hpos
      have hEq := mul_left_cancel₀ (ne_of_gt (by rwa [← hSym] : 0 < W j i)) hpos
      exact hne hEq.symm
    · unfold homeostaticWeight nodeStrength path3W
      simp [Fin.sum_univ_three]
    · unfold homeostaticWeight nodeStrength path3W
      simp [Fin.sum_univ_three]; norm_num
  · unfold kki18NodeInhibEtaResults kki18NodeInhibEtaConclusion kki18Kc kki18SyncClaimedK
      kki18CritTauT lattice2dllCritTauT neuroExpTauMin neuroExpTauMax
    norm_num

end

end BioProblems.ConnectomeKuramotoCriticalSync
