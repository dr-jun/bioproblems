import BioProblems.Statements.STDPHomeostaticGradientDescent

/-!
# Proofs for A Biological Gradient Descent for Prediction Through a Combination of STDP and Homeostatic Plasticity

Complete machine-checked Lean 4 proofs for Galtier and Wainrib (2012/2013),
Neural Computation, arXiv:1206.4812.
-/

namespace BioProblems.STDPHomeostaticGradientDescent

theorem solution_stdp_homeostatic_kernel_decomposition :
    StatementSTDPHomeostaticDecomposition := by
  intro gamma l x y xg yg
  unfold bioPlasticityOp
  exact ⟨by ring, by ring, by ring⟩

theorem solution_fourier_exponential_kernel_identities :
    StatementFourierKernelIdentities := by
  intro gamma xi hgamma
  have hgne : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hgamma)
  have hden1 : (gamma : ℂ) + 2 * Real.pi * Complex.I * (xi : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hden2 : (gamma : ℂ) - 2 * Real.pi * Complex.I * (xi : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hden3 : ((gamma ^ 2 + 4 * Real.pi ^ 2 * xi ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod_den : ((gamma : ℂ) + 2 * Real.pi * Complex.I * (xi : ℂ)) *
      ((gamma : ℂ) - 2 * Real.pi * Complex.I * (xi : ℂ)) =
      ((gamma ^ 2 + 4 * Real.pi ^ 2 * xi ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(4 * (Real.pi : ℂ) ^ 2 * (xi : ℂ) ^ 2) * hI
  have h1 : gHat gamma xi * gPrimeHat gamma xi =
      ((gamma ^ 2 / (gamma ^ 2 + 4 * Real.pi ^ 2 * xi ^ 2) : ℝ) : ℂ) := by
    unfold gHat gPrimeHat
    rw [div_mul_div_comm, hprod_den]
    push_cast
    ring
  refine ⟨h1, ?_, ?_⟩
  · unfold gHat gPrimeHat
    field_simp [hden1, hden2]
    ring
  · unfold gHat gPrimeHat
    field_simp [hden1, hden2, hgne]
    ring

theorem solution_gradient_descent_energy_dissipation :
    StatementGradientDescentConvexity := by
  intro T n l u s xi W dW
  have hgrad_inner : frobInner (predEnergyGrad l u s xi W) dW =
      ∑ t : Fin T, ∑ i : Fin n,
        (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) *
          (∑ j : Fin n, dW i j * s t j) := by
    unfold frobInner predEnergyGrad
    simp only [Matrix.of_apply]
    calc ∑ i : Fin n, ∑ j : Fin n,
            (∑ t : Fin T, (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) * s t j) * dW i j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T,
            (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) * (dW i j * s t j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun t _ => by ring)
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ j : Fin n,
            (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) * (dW i j * s t j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ t : Fin T, ∑ i : Fin n, ∑ j : Fin n,
            (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) * (dW i j * s t j) :=
          Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : Fin n,
            (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) *
              (∑ j : Fin n, dW i j * s t j) := by
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i _ => ?_))
          rw [Finset.mul_sum]
  have hid : predEnergy l u s xi (W + dW) - predEnergy l u s xi W -
      frobInner (predEnergyGrad l u s xi W) dW =
      (1 / 2 : ℝ) * ∑ t : Fin T, ∑ i : Fin n, (∑ j : Fin n, dW i j * s t j) ^ 2 := by
    rw [hgrad_inner]
    unfold predEnergy
    have hsplit : ∀ t i,
        (-l * u t i + (∑ j : Fin n, (W + dW) i j * s t j) - xi t i) ^ 2 -
        (-l * u t i + (∑ j : Fin n, W i j * s t j) - xi t i) ^ 2 -
        2 * ((-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) *
          (∑ j : Fin n, dW i j * s t j)) =
        (∑ j : Fin n, dW i j * s t j) ^ 2 := by
      intro t i
      have hadd : (∑ j : Fin n, (W + dW) i j * s t j) =
          (∑ j : Fin n, W i j * s t j) + (∑ j : Fin n, dW i j * s t j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by simp [Matrix.add_apply]; ring)
      rw [hadd]
      ring
    have hsum_eq :
        (∑ t : Fin T, ∑ i : Fin n,
          (-l * u t i + (∑ j : Fin n, (W + dW) i j * s t j) - xi t i) ^ 2) -
        (∑ t : Fin T, ∑ i : Fin n,
          (-l * u t i + (∑ j : Fin n, W i j * s t j) - xi t i) ^ 2) -
        2 * (∑ t : Fin T, ∑ i : Fin n,
          (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) *
            (∑ j : Fin n, dW i j * s t j)) =
        ∑ t : Fin T, ∑ i : Fin n, (∑ j : Fin n, dW i j * s t j) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => hsplit t i)
    linarith
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hnn : 0 ≤ ∑ t : Fin T, ∑ i : Fin n, (∑ j : Fin n, dW i j * s t j) ^ 2 :=
      Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    linarith
  · unfold frobInner
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        predEnergyGrad l u s xi W i j * predEnergyGrad l u s xi W i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
    linarith

theorem solution_causal_kernel_unit_norm_and_adjoint :
    StatementCausalKernelAndAdjoint := by
  constructor
  · intro gamma T hgamma hT
    have hexp_pos : 0 < Real.exp (-gamma * T) := Real.exp_pos _
    have hexp_le : Real.exp (-gamma * T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    refine ⟨fun t => mul_pos hgamma (Real.exp_pos _), by linarith, by linarith, ?_⟩
    have h1 : HasDerivAt (fun t => -gamma * t) (-gamma) T := by
      simpa using (hasDerivAt_id T).const_mul (-gamma)
    have h2 := (hasDerivAt_const T (1 : ℝ)).sub h1.exp
    change HasDerivAt (fun t => 1 - Real.exp (-gamma * t)) _ T at h2
    rw [h2.deriv]
    ring
  · intro M x y k
    calc ∑ s : Fin M, (∑ t : Fin M, x t * k ((t.val : ℤ) - (s.val : ℤ))) * y s
        = ∑ s : Fin M, ∑ t : Fin M, x t * (y s * k ((t.val : ℤ) - (s.val : ℤ))) := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun t _ => by ring)
      _ = ∑ t : Fin M, ∑ s : Fin M, x t * (y s * k ((t.val : ℤ) - (s.val : ℤ))) :=
          Finset.sum_comm
      _ = ∑ t : Fin M, x t * ∑ s : Fin M, y s * k ((t.val : ℤ) - (s.val : ℤ)) := by
          refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)

theorem solution_exact_fixed_point_recovery_condition :
    StatementExactConnectivityRecovery := by
  intro T n l u s WStar W
  refine ⟨?_, ?_, ?_⟩
  · unfold predEnergy
    simp
  · unfold predEnergyGrad
    ext i j
    simp
  · unfold predEnergy
    congr 1
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i _ => ?_))
    have hsub : (∑ j : Fin n, W i j * s t j) - (∑ j : Fin n, WStar i j * s t j) =
        ∑ j : Fin n, (W i j - WStar i j) * s t j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hrew : -l * u t i + (∑ j : Fin n, W i j * s t j) -
        (-l * u t i + ∑ j : Fin n, WStar i j * s t j) =
        (∑ j : Fin n, W i j * s t j) - (∑ j : Fin n, WStar i j * s t j) := by ring
    rw [hrew, hsub]

end BioProblems.STDPHomeostaticGradientDescent
