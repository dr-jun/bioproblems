import BioProblems.Statements.HopfWholeBrainLinearApprox

/-!
# Verified Proofs for Whole-Brain Supercritical Hopf Model & Linear Approximation

Machine-checked Lean 4 proofs for Ponce-Alvarez & Deco (2024), *Scientific Reports* 14:2615
(`PMC10831083`, Eqs. 1–8, 12, 16–17, 21–22):
1. Hopf polar normal form & limit-cycle bifurcation (`solution_hopf_polar_normal_form`).
2. Graph-Laplacian coupling dissipation, global subcritical stability & Eq. (12) sign correction
   (`solution_coupled_network_energy_and_jacobian`).
3. Eigenbasis Lyapunov solution, Eq. (17) erratum disproof & single-node covariance/PSD
   (`solution_lyapunov_solution_and_erratum_and_psd`).
-/

namespace BioProblems.Proofs.HopfWholeBrainLinearApprox

open BioProblems.Statements.HopfWholeBrainLinearApprox

theorem solution_hopf_polar_normal_form : TargetHopfPolarNormalForm := by
  have hid : ∀ (a ω x y : ℝ),
      2 * (x * hopfDx a ω x y + y * hopfDy a ω x y) =
        2 * (x ^ 2 + y ^ 2) * (a - (x ^ 2 + y ^ 2)) ∧
      x * hopfDy a ω x y - y * hopfDx a ω x y = ω * (x ^ 2 + y ^ 2) := by
    intro a ω x y
    unfold hopfDx hopfDy
    constructor <;> ring
  refine ⟨hid, ?_, ?_⟩
  · intro a ω x y ha hne
    rw [(hid a ω x y).1]
    have hr2 : 0 < x ^ 2 + y ^ 2 := by
      rcases hne with hx | hy
      · linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · linarith [sq_nonneg x, sq_pos_of_ne_zero hy]
    nlinarith
  · intro a ω x y _ha hne
    rw [(hid a ω x y).1]
    have hr2 : 0 < x ^ 2 + y ^ 2 := by
      rcases hne with hx | hy
      · linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · linarith [sq_nonneg x, sq_pos_of_ne_zero hy]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h0
        have hsub : a - (x ^ 2 + y ^ 2) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (by linarith)
        linarith
      · intro heq; rw [heq]; ring
    · constructor
      · intro hpos; nlinarith
      · intro hlt; nlinarith
    · constructor
      · intro hneg; nlinarith
      · intro hgt; nlinarith

private lemma graph_laplacian_1d {N : ℕ} (C : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (hC : ∀ j k, C j k = C k j) :
    2 * (∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) =
      -(∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) ^ 2) := by
  have hswap : (∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) =
      ∑ j : Fin N, ∑ k : Fin N, C j k * (x j - x k) * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [hC k j]
  have htwo : 2 * (∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) =
      (∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) +
      (∑ j : Fin N, ∑ k : Fin N, C j k * (x j - x k) * x k) := by
    rw [← hswap]
    ring
  rw [htwo, ← Finset.sum_add_distrib]
  have hcomb :
      (∑ j : Fin N, ((∑ k : Fin N, C j k * (x k - x j) * x j) +
        (∑ k : Fin N, C j k * (x j - x k) * x k))) =
      ∑ j : Fin N, ∑ k : Fin N, -(C j k * (x k - x j) ^ 2) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hcomb]
  simp only [Finset.sum_neg_distrib]

theorem solution_coupled_network_energy_and_jacobian : TargetCoupledNetworkEnergyAndJacobian := by
  have hlap : ∀ {N : ℕ} (g : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
      (∀ j k, C j k = C k j) →
      (∑ j : Fin N, ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j)) =
        -(g / 2) * ∑ j : Fin N, ∑ k : Fin N, C j k * ((x k - x j) ^ 2 + (y k - y j) ^ 2) := by
    intro N g C x y hC
    have hx := graph_laplacian_1d C x hC
    have hy := graph_laplacian_1d C y hC
    have hsplit_lhs :
        (∑ j : Fin N, ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j)) =
        g * ((∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) +
          (∑ j : Fin N, ∑ k : Fin N, C j k * (y k - y j) * y j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hsplit_rhs :
        (∑ j : Fin N, ∑ k : Fin N, C j k * ((x k - x j) ^ 2 + (y k - y j) ^ 2)) =
        (∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) ^ 2) +
        (∑ j : Fin N, ∑ k : Fin N, C j k * (y k - y j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit_lhs, hsplit_rhs]
    have hsum : 2 * ((∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) * x j) +
        (∑ j : Fin N, ∑ k : Fin N, C j k * (y k - y j) * y j)) =
        -((∑ j : Fin N, ∑ k : Fin N, C j k * (x k - x j) ^ 2) +
          (∑ j : Fin N, ∑ k : Fin N, C j k * (y k - y j) ^ 2)) := by linarith
    have hmul := congrArg (fun v => (g / 2) * v) hsum
    linarith
  refine ⟨hlap, ?_, ?_⟩
  · intro N a aMax g C x y ha haMax hg hCsym hCnonneg
    have hdecomp : networkEnergyRate a g C x y =
        (∑ j : Fin N, (a j * (x j ^ 2 + y j ^ 2) - (x j ^ 2 + y j ^ 2) ^ 2)) +
        (∑ j : Fin N, ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j)) := by
      unfold networkEnergyRate
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hkx : x j * (g * ∑ k : Fin N, C j k * (x k - x j)) =
          ∑ k : Fin N, g * C j k * ((x k - x j) * x j) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hky : y j * (g * ∑ k : Fin N, C j k * (y k - y j)) =
          ∑ k : Fin N, g * C j k * ((y k - y j) * y j) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hadd : (∑ k : Fin N, g * C j k * ((x k - x j) * x j)) +
          (∑ k : Fin N, g * C j k * ((y k - y j) * y j)) =
          ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hlocal :
          x j * ((a j - (x j ^ 2 + y j ^ 2)) * x j + g * ∑ k : Fin N, C j k * (x k - x j)) +
          y j * ((a j - (x j ^ 2 + y j ^ 2)) * y j + g * ∑ k : Fin N, C j k * (y k - y j)) =
          (a j * (x j ^ 2 + y j ^ 2) - (x j ^ 2 + y j ^ 2) ^ 2) +
          (x j * (g * ∑ k : Fin N, C j k * (x k - x j)) +
           y j * (g * ∑ k : Fin N, C j k * (y k - y j))) := by ring
      rw [hlocal, hkx, hky, hadd]
    have hcoup_le0 :
        (∑ j : Fin N, ∑ k : Fin N, g * C j k * ((x k - x j) * x j + (y k - y j) * y j)) ≤ 0 := by
      rw [hlap g C x y hCsym]
      have hsum_nonneg : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, C j k * ((x k - x j) ^ 2 + (y k - y j) ^ 2) :=
        Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
          mul_nonneg (hCnonneg j k) (by positivity)))
      nlinarith
    have hloc_le :
        (∑ j : Fin N, (a j * (x j ^ 2 + y j ^ 2) - (x j ^ 2 + y j ^ 2) ^ 2)) ≤
        aMax * (∑ j : Fin N, (x j ^ 2 + y j ^ 2)) - ∑ j : Fin N, (x j ^ 2 + y j ^ 2) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hr2 : 0 ≤ x j ^ 2 + y j ^ 2 := by positivity
      have haj := ha j
      nlinarith
    have hrhs_le0 :
        aMax * (∑ j : Fin N, (x j ^ 2 + y j ^ 2)) - ∑ j : Fin N, (x j ^ 2 + y j ^ 2) ^ 2 ≤ 0 := by
      have hs1 : 0 ≤ ∑ j : Fin N, (x j ^ 2 + y j ^ 2) :=
        Finset.sum_nonneg (fun j _ => by positivity)
      have hs2 : 0 ≤ ∑ j : Fin N, (x j ^ 2 + y j ^ 2) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · intro a ω
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew : (fun x : ℝ => hopfDx a ω x 0) = (fun x : ℝ => a * x - x ^ 3) := by
        funext x; unfold hopfDx; ring
      rw [hrew]
      have h1 : HasDerivAt (fun x : ℝ => a * x) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      have hd := h1.sub h2
      have hval : a - 0 = a := sub_zero a
      rwa [hval] at hd
    · have hrew : (fun y : ℝ => hopfDx a ω 0 y) = (fun y : ℝ => (-ω) * y) := by
        funext y; unfold hopfDx; ring
      rw [hrew]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-ω)
    · have hrew : (fun x : ℝ => hopfDy a ω x 0) = (fun x : ℝ => ω * x) := by
        funext x; unfold hopfDy; ring
      rw [hrew]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    · have hrew : (fun y : ℝ => hopfDy a ω 0 y) = (fun y : ℝ => a * y - y ^ 3) := by
        funext y; unfold hopfDy; ring
      rw [hrew]
      have h1 : HasDerivAt (fun y : ℝ => a * y) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      have h2 : HasDerivAt (fun y : ℝ => y ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      have hd := h1.sub h2
      have hval : a - 0 = a := sub_zero a
      rwa [hval] at hd

theorem solution_lyapunov_solution_and_erratum_and_psd : TargetLyapunovSolutionAndErratumAndPSD := by
  refine ⟨?_, ?_, ?_⟩
  · intro n lam Qtilde hne
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_conjTranspose, Pi.star_apply, lyapModeCorrected, Matrix.of_apply]
    have hsum_ne : lam i + star (lam j) ≠ 0 := hne i j
    field_simp [hsum_ne]
    ring
  · dsimp only
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_conjTranspose, Pi.star_apply, lyapModePrinted, Matrix.of_apply] at h01
    norm_num at h01
  · intro a ω σ ha hσ
    have ha_ne : a ≠ 0 := ne_of_lt ha
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_neg ha
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, singleNodeJac, singleNodeCov, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;>
        field_simp [ha_ne] <;> ring
    · intro ν
      have hd1_pos : 0 < a ^ 2 + (2 * Real.pi * ν - ω) ^ 2 := by positivity
      have hd2_pos : 0 < a ^ 2 + (2 * Real.pi * ν + ω) ^ 2 := by positivity
      refine ⟨?_, ?_, ?_⟩
      · unfold singleNodePSD
        exact mul_pos (by positivity) (add_pos (div_pos one_pos hd1_pos) (div_pos one_pos hd2_pos))
      · unfold singleNodePSD
        have hs1 : (2 * Real.pi * (-ν) - ω) ^ 2 = (2 * Real.pi * ν + ω) ^ 2 := by ring
        have hs2 : (2 * Real.pi * (-ν) + ω) ^ 2 = (2 * Real.pi * ν - ω) ^ 2 := by ring
        rw [hs1, hs2, add_comm]
      · unfold singleNodePSD
        have h1 : 1 / (a ^ 2 + (2 * Real.pi * ν - ω) ^ 2) ≤ 1 / a ^ 2 :=
          one_div_le_one_div_of_le ha2_pos (by linarith [sq_nonneg (2 * Real.pi * ν - ω)])
        have h2 : 1 / (a ^ 2 + (2 * Real.pi * ν + ω) ^ 2) ≤ 1 / a ^ 2 :=
          one_div_le_one_div_of_le ha2_pos (by linarith [sq_nonneg (2 * Real.pi * ν + ω)])
        have hsum : 1 / (a ^ 2 + (2 * Real.pi * ν - ω) ^ 2) +
            1 / (a ^ 2 + (2 * Real.pi * ν + ω) ^ 2) ≤ 2 / a ^ 2 := by
          have : 1 / a ^ 2 + 1 / a ^ 2 = 2 / a ^ 2 := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)
        have hrhs : σ ^ 2 / 2 * (2 / a ^ 2) = σ ^ 2 / a ^ 2 := by ring
        linarith

end BioProblems.Proofs.HopfWholeBrainLinearApprox
