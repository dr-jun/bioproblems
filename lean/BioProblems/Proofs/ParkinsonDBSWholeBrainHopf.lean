import BioProblems.Statements.ParkinsonDBSWholeBrainHopf

/-!
# Formal Proofs for Whole-Brain Supercritical Hopf Dynamics and DBS in Parkinson's Disease

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering:
1. Isolated supercritical Hopf (Stuart-Landau) normal-form amplitude dynamics, exact periodic
   limit cycle, exact closed-form Bernoulli radial flow, and bifurcation at `a = 0`;
2. Coupled whole-brain Hopf network graph-Laplacian Dirichlet energy identity, global energy
   dissipation and universal compact absorbing ball, synchronous manifold reduction, and global
   `SO(2)` phase-rotation equivariance;
3. Kuramoto order parameter bounds, `U(1)` invariance, pairwise cosine identity, exact roots-of-
   unity desynchronization for all `n >= 2` (including `n = 45`), Hilbert analytic signal envelope
   recovery, and exact Popoviciu metastability upper bound `SD(R) <= 1/2`;
4. Percolation integration bounds (`Eq. 1`), bifurcation moment concentration (`mu_2`, `thr`,
   Pearson kurtosis `k >= 1`), `in silico` DBS Euclidean metric (`Eq. 4`), and complete Tables 1-2
   quantitative audit (all 10 exact means, all 10 exact sample variances bracketed to printed 1-dp
   SDs, universal 10/10 UPDRS-III motor improvement);
5. Verbatim published errata audit directly verified against `PMC5574998.xml` (6 errata).
-/

namespace BioProblems.ParkinsonDBSWholeBrainHopf

noncomputable section

open Finset

/-! ### Helper Lemmas -/

private lemma dirichlet_inner_eq {N : ℕ} (C : Fin N → Fin N → ℝ) (hC : ∀ j k, C j k = C k j)
    (u : Fin N → ℝ) :
    (∑ j : Fin N, u j * ∑ k : Fin N, C j k * (u k - u j)) = -laplacianDirichlet C u := by
  have h1 : (∑ j : Fin N, u j * ∑ k : Fin N, C j k * (u k - u j)) =
      ∑ j : Fin N, ∑ k : Fin N, C j k * u j * (u k - u j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : (∑ j : Fin N, ∑ k : Fin N, C j k * u j * (u k - u j)) =
      ∑ j : Fin N, ∑ k : Fin N, C j k * u k * (u j - u k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hC k j]
  have hsum : 2 * (∑ j : Fin N, ∑ k : Fin N, C j k * u j * (u k - u j)) =
      -(∑ j : Fin N, ∑ k : Fin N, C j k * (u j - u k) ^ 2) := by
    have hadd : (∑ j : Fin N, ∑ k : Fin N, C j k * u j * (u k - u j)) +
        (∑ j : Fin N, ∑ k : Fin N, C j k * u k * (u j - u k)) =
        -(∑ j : Fin N, ∑ k : Fin N, C j k * (u j - u k) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  unfold laplacianDirichlet
  linarith

private lemma laplacianDirichlet_nonneg {N : ℕ} (C : Fin N → Fin N → ℝ)
    (hCnn : ∀ j k, 0 ≤ C j k) (u : Fin N → ℝ) :
    0 ≤ laplacianDirichlet C u := by
  unfold laplacianDirichlet
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (hCnn j k) (sq_nonneg _)

private lemma rot_radiusSq (ψ x y : ℝ) :
    radiusSq (rotX ψ x y) (rotY ψ x y) = radiusSq x y := by
  unfold radiusSq rotX rotY
  have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  nlinarith [hcs]

private lemma kuramoto_roots_of_unity_zero (n : ℕ) (hn : 2 ≤ n) :
    kuramotoOrder (fun k : Fin n => 2 * Real.pi * (k : ℝ) / (n : ℝ)) = 0 := by
  unfold kuramotoOrder kuramotoComplexSum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hterm : ∀ k : Fin n,
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) = ζ ^ (k : ℕ) := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast [θ]
    ring
  have hsum_eq : (∑ k : Fin n, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
      ∑ k ∈ Finset.range n, ζ ^ k := by
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) n
  have hpow : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (Complex.I * (θ : ℂ)) = 2 * Real.pi * Complex.I := by
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      push_cast [θ]
      field_simp [hn_ne]
    rw [hexp]
    exact Complex.exp_two_pi_mul_I
  have hgeom : (ζ - 1) * (∑ k ∈ Finset.range n, ζ ^ k) = 0 := by
    rw [mul_comm, geom_sum_mul, hpow, sub_self]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hre : ζ.re = 1 := by rw [h1]; simp
    have hζre : ζ.re = Real.cos θ := by
      dsimp only [ζ]
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos θ = 1 := by linarith
    have hθ_pos : 0 < θ := div_pos (mul_pos (by norm_num) Real.pi_pos) hn_pos
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ_pos, hθ_le⟩ hθ_pos
    rw [Real.cos_zero] at hcos_lt
    linarith
  have hzero : (∑ k ∈ Finset.range n, ζ ^ k) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
  rw [hsum_eq, hzero, norm_zero, zero_div]

private lemma timeVariance_expand {T : ℕ} (hT : 0 < T) (r : Fin T → ℝ) :
    timeVariance r = (∑ t : Fin T, (r t) ^ 2) / (T : ℝ) - (timeMean r) ^ 2 := by
  unfold timeVariance timeMean
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  have hsum : (∑ t : Fin T, (r t - (∑ s : Fin T, r s) / (T : ℝ)) ^ 2) =
      (∑ t : Fin T, (r t) ^ 2) - 2 * ((∑ s : Fin T, r s) / (T : ℝ)) * (∑ t : Fin T, r t) +
      (T : ℝ) * ((∑ s : Fin T, r s) / (T : ℝ)) ^ 2 := by
    have h1 : ∀ t : Fin T, (r t - (∑ s : Fin T, r s) / (T : ℝ)) ^ 2 =
        (r t) ^ 2 - 2 * ((∑ s : Fin T, r s) / (T : ℝ)) * r t +
        ((∑ s : Fin T, r s) / (T : ℝ)) ^ 2 := fun t => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hTne]
  ring

/-! ### Suite 1: Isolated Supercritical Hopf (Stuart-Landau) Normal Form & Bifurcation at `a = 0` -/

theorem solution_hopf_normal_form_supercritical_bifurcation :
    -- (1) Exact radial energy & angular velocity identities
    (∀ a ω x y : ℝ,
      x * hopfDx a ω x y + y * hopfDy a ω x y = radiusSq x y * (a - radiusSq x y) ∧
      x * hopfDy a ω x y - y * hopfDx a ω x y = ω * radiusSq x y) ∧
    -- (2) Unique equilibrium at the origin whenever omega != 0, and Jacobian Hopf-crossing criterion
    (∀ a ω x y : ℝ,
      hopfDx a ω 0 0 = 0 ∧ hopfDy a ω 0 0 = 0 ∧
      (ω ≠ 0 → hopfDx a ω x y = 0 → hopfDy a ω x y = 0 → x = 0 ∧ y = 0) ∧
      (hopfJacTrace a < 0 ↔ a < 0) ∧
      (hopfJacTrace a = 0 ↔ a = 0) ∧
      (0 < hopfJacTrace a ↔ 0 < a) ∧
      (ω ≠ 0 → 0 < hopfJacDet a ω)) ∧
    -- (3) Subcritical (DBS-OFF, a < 0) and critical (a = 0) strict Lyapunov radial dissipation
    (∀ a ω x y : ℝ, a ≤ 0 → (x ≠ 0 ∨ y ≠ 0) →
      x * hopfDx a ω x y + y * hopfDy a ω x y < 0 ∧
      x * hopfDx a ω x y + y * hopfDy a ω x y ≤ a * radiusSq x y) ∧
    -- (4) Exact supercritical periodic limit cycle solving the Hopf ODE (`HasDerivAt`) for `a > 0`
    (∀ a ω φ0 t : ℝ, 0 < a →
      radiusSq (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t) = a ∧
      HasDerivAt (hopfLimitCycleX a ω φ0)
        (hopfDx a ω (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t)) t ∧
      HasDerivAt (hopfLimitCycleY a ω φ0)
        (hopfDy a ω (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t)) t) ∧
    -- (5) Exact closed-form Bernoulli radial flow `d(rho)/dt = 2 rho (a - rho)` for `a > 0, rho_0 > 0, t >= 0`
    (∀ a ρ0 t : ℝ, 0 < a → 0 < ρ0 → 0 ≤ t →
      hopfRadialFlow a ρ0 0 = ρ0 ∧
      HasDerivAt (hopfRadialFlow a ρ0)
        (2 * hopfRadialFlow a ρ0 t * (a - hopfRadialFlow a ρ0 t)) t ∧
      (ρ0 < a → ρ0 ≤ hopfRadialFlow a ρ0 t ∧ hopfRadialFlow a ρ0 t < a) ∧
      (a < ρ0 → a < hopfRadialFlow a ρ0 t ∧ hopfRadialFlow a ρ0 t ≤ ρ0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ω x y
    unfold hopfDx hopfDy radiusSq
    constructor <;> ring
  · intro a ω x y
    refine ⟨by unfold hopfDx; ring, by unfold hopfDy; ring, ?_, ?_, ?_, ?_, ?_⟩
    · intro hω hfx hfy
      have hang : ω * radiusSq x y = 0 := by
        have h := show x * hopfDy a ω x y - y * hopfDx a ω x y = ω * radiusSq x y by
          unfold hopfDx hopfDy radiusSq; ring
        rw [hfx, hfy] at h
        linarith
      have hr : radiusSq x y = 0 := (mul_eq_zero.mp hang).resolve_left hω
      unfold radiusSq at hr
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · unfold hopfJacTrace; constructor <;> intro h <;> linarith
    · unfold hopfJacTrace; constructor <;> intro h <;> linarith
    · unfold hopfJacTrace; constructor <;> intro h <;> linarith
    · intro hω
      unfold hopfJacDet
      have hωsq : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      nlinarith [sq_nonneg a]
  · intro a ω x y ha hne
    have hrad_pos : 0 < radiusSq x y := by
      unfold radiusSq
      rcases hne with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
    have hid : x * hopfDx a ω x y + y * hopfDy a ω x y = radiusSq x y * (a - radiusSq x y) := by
      unfold hopfDx hopfDy radiusSq; ring
    rw [hid]
    constructor
    · exact mul_neg_of_pos_of_neg hrad_pos (by linarith)
    · nlinarith [sq_nonneg (radiusSq x y)]
  · intro a ω φ0 t ha
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hrad : radiusSq (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t) = a := by
      unfold radiusSq hopfLimitCycleX hopfLimitCycleY
      have hcs : Real.cos (ω * t + φ0) ^ 2 + Real.sin (ω * t + φ0) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      nlinarith [hsq, hcs]
    have hlin : HasDerivAt (fun s : ℝ => ω * s + φ0) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const φ0
    refine ⟨hrad, ?_, ?_⟩
    · have hdx : HasDerivAt (hopfLimitCycleX a ω φ0)
          (Real.sqrt a * (-Real.sin (ω * t + φ0) * ω)) t := by
        unfold hopfLimitCycleX
        exact (hlin.cos).const_mul (Real.sqrt a)
      have heq : Real.sqrt a * (-Real.sin (ω * t + φ0) * ω) =
          hopfDx a ω (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t) := by
        unfold hopfDx hopfLimitCycleX hopfLimitCycleY
        unfold radiusSq hopfLimitCycleX hopfLimitCycleY at hrad
        have hzero : a - (Real.sqrt a * Real.cos (ω * t + φ0)) ^ 2 -
            (Real.sqrt a * Real.sin (ω * t + φ0)) ^ 2 = 0 := by linarith
        rw [hzero]
        ring
      rwa [heq] at hdx
    · have hdy : HasDerivAt (hopfLimitCycleY a ω φ0)
          (Real.sqrt a * (Real.cos (ω * t + φ0) * ω)) t := by
        unfold hopfLimitCycleY
        exact (hlin.sin).const_mul (Real.sqrt a)
      have heq : Real.sqrt a * (Real.cos (ω * t + φ0) * ω) =
          hopfDy a ω (hopfLimitCycleX a ω φ0 t) (hopfLimitCycleY a ω φ0 t) := by
        unfold hopfDy hopfLimitCycleX hopfLimitCycleY
        unfold radiusSq hopfLimitCycleX hopfLimitCycleY at hrad
        have hzero : a - (Real.sqrt a * Real.cos (ω * t + φ0)) ^ 2 -
            (Real.sqrt a * Real.sin (ω * t + φ0)) ^ 2 = 0 := by linarith
        rw [hzero]
        ring
      rwa [heq] at hdy
  · intro a ρ0 t ha hρ0 ht
    set e : ℝ := Real.exp (-(2 * a) * t)
    set D : ℝ := ρ0 + (a - ρ0) * e
    have he_pos : 0 < e := Real.exp_pos _
    have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hD_pos : 0 < D := by
      have hdecomp : D = ρ0 * (1 - e) + a * e := by dsimp only [D]; ring
      rw [hdecomp]
      have h1 : 0 ≤ ρ0 * (1 - e) := mul_nonneg (le_of_lt hρ0) (by linarith)
      have h2 : 0 < a * e := mul_pos ha he_pos
      linarith
    have h0 : hopfRadialFlow a ρ0 0 = ρ0 := by
      unfold hopfRadialFlow
      have hane : a ≠ 0 := ne_of_gt ha
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hane]
      ring
    have hDderiv : HasDerivAt (fun s : ℝ => ρ0 + (a - ρ0) * Real.exp (-(2 * a) * s))
        ((a - ρ0) * (e * (-(2 * a)))) t := by
      have hlin : HasDerivAt (fun s : ℝ => -(2 * a) * s) (-(2 * a)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(2 * a))
      simpa [e] using (((hlin.exp).const_mul (a - ρ0)).const_add ρ0)
    have hFlowDeriv : HasDerivAt (hopfRadialFlow a ρ0)
        (2 * hopfRadialFlow a ρ0 t * (a - hopfRadialFlow a ρ0 t)) t := by
      have hq : HasDerivAt (hopfRadialFlow a ρ0)
          ((0 * D - a * ρ0 * ((a - ρ0) * (e * -(2 * a)))) / D ^ 2) t :=
        (hasDerivAt_const t (a * ρ0)).div hDderiv (ne_of_gt hD_pos)
      have hDne : D ≠ 0 := ne_of_gt hD_pos
      have heq : (0 * D - a * ρ0 * ((a - ρ0) * (e * -(2 * a)))) / D ^ 2 =
          2 * hopfRadialFlow a ρ0 t * (a - hopfRadialFlow a ρ0 t) := by
        unfold hopfRadialFlow
        change (0 * D - a * ρ0 * ((a - ρ0) * (e * -(2 * a)))) / D ^ 2 =
          2 * (a * ρ0 / D) * (a - a * ρ0 / D)
        have hDdef : D = ρ0 + (a - ρ0) * e := rfl
        field_simp [hDne]
        rw [hDdef]
        ring
      rwa [heq] at hq
    refine ⟨h0, hFlowDeriv, ?_, ?_⟩
    · intro hlt
      unfold hopfRadialFlow
      change ρ0 ≤ a * ρ0 / D ∧ a * ρ0 / D < a
      constructor
      · rw [le_div_iff₀ hD_pos]
        have hD_le_a : D ≤ a := by dsimp only [D]; nlinarith
        nlinarith
      · rw [div_lt_iff₀ hD_pos]
        have hρ0_lt_D : ρ0 < D := by dsimp only [D]; nlinarith
        nlinarith
    · intro hgt
      unfold hopfRadialFlow
      change a < a * ρ0 / D ∧ a * ρ0 / D ≤ ρ0
      constructor
      · rw [lt_div_iff₀ hD_pos]
        have hD_lt_ρ0 : D < ρ0 := by dsimp only [D]; nlinarith
        nlinarith
      · rw [div_le_iff₀ hD_pos]
        have ha_le_D : a ≤ D := by dsimp only [D]; nlinarith
        nlinarith

/-! ### Suite 2: Coupled Whole-Brain Hopf Network — Laplacian Energy, Absorbing Ball & `SO(2)` Symmetry -/

theorem solution_coupled_hopf_network_laplacian_and_energy :
    -- (1) Exact graph-Laplacian Dirichlet energy identity & total network energy balance
    (∀ {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
      (∀ j k, C j k = C k j) →
      networkEnergyDeriv a ω G C x y =
        (∑ j : Fin N, radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j))) -
        G * (laplacianDirichlet C x + laplacianDirichlet C y)) ∧
    -- (2) Global dissipation in subcritical DBS-OFF regime (`a_j <= 0`) and universal absorbing ball
    (∀ {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
      (∀ j k, C j k = C k j) → (∀ j k, 0 ≤ C j k) → 0 ≤ G →
      ((∀ j, a j ≤ 0) → networkEnergyDeriv a ω G C x y ≤ 0) ∧
      networkEnergyDeriv a ω G C x y + 2 * networkEnergy x y ≤
        (1 / 4 : ℝ) * ∑ j : Fin N, (a j + 1) ^ 2) ∧
    -- (3) Exact synchronous manifold reduction (`x_j = X, y_j = Y` annihilates diffusive coupling)
    (∀ {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ) (X Y : ℝ) (j : Fin N),
      coupledHopfDx a ω G C (fun _ => X) (fun _ => Y) j = hopfDx (a j) (ω j) X Y ∧
      coupledHopfDy a ω G C (fun _ => X) (fun _ => Y) j = hopfDy (a j) (ω j) X Y) ∧
    -- (4) Exact global `SO(2)` phase-rotation equivariance of the coupled whole-brain Hopf field
    (∀ {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ) (ψ : ℝ) (j : Fin N),
      coupledHopfDx a ω G C (fun i => rotX ψ (x i) (y i)) (fun i => rotY ψ (x i) (y i)) j =
        rotX ψ (coupledHopfDx a ω G C x y j) (coupledHopfDy a ω G C x y j) ∧
      coupledHopfDy a ω G C (fun i => rotX ψ (x i) (y i)) (fun i => rotY ψ (x i) (y i)) j =
        rotY ψ (coupledHopfDx a ω G C x y j) (coupledHopfDy a ω G C x y j)) := by
  have hbal : ∀ {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ) (x y : Fin N → ℝ),
      (∀ j k, C j k = C k j) →
      networkEnergyDeriv a ω G C x y =
        (∑ j : Fin N, radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j))) -
        G * (laplacianDirichlet C x + laplacianDirichlet C y) := by
    intro N a ω G C x y hCsym
    unfold networkEnergyDeriv coupledHopfDx coupledHopfDy
    have hsplit : ∀ j : Fin N,
        x j * (hopfDx (a j) (ω j) (x j) (y j) + G * ∑ k : Fin N, C j k * (x k - x j)) +
        y j * (hopfDy (a j) (ω j) (x j) (y j) + G * ∑ k : Fin N, C j k * (y k - y j)) =
        radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j)) +
        G * (x j * ∑ k : Fin N, C j k * (x k - x j)) +
        G * (y j * ∑ k : Fin N, C j k * (y k - y j)) := by
      intro j
      unfold hopfDx hopfDy radiusSq
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [dirichlet_inner_eq C hCsym x, dirichlet_inner_eq C hCsym y]
    ring
  refine ⟨hbal, ?_, ?_, ?_⟩
  · intro N a ω G C x y hCsym hCnn hG
    have hDx := laplacianDirichlet_nonneg C hCnn x
    have hDy := laplacianDirichlet_nonneg C hCnn y
    have hcoup : 0 ≤ G * (laplacianDirichlet C x + laplacianDirichlet C y) :=
      mul_nonneg hG (add_nonneg hDx hDy)
    rw [hbal a ω G C x y hCsym]
    constructor
    · intro ha
      have hloc : ∑ j : Fin N, radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j)) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ => ?_
        have hr : 0 ≤ radiusSq (x j) (y j) := by unfold radiusSq; nlinarith [sq_nonneg (x j), sq_nonneg (y j)]
        exact mul_nonpos_of_nonneg_of_nonpos hr (by linarith [ha j])
      linarith
    · unfold networkEnergy
      have hpoint : ∀ j : Fin N,
          radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j)) + radiusSq (x j) (y j) ≤
          (1 / 4 : ℝ) * (a j + 1) ^ 2 := by
        intro j
        nlinarith [sq_nonneg (radiusSq (x j) (y j) - (a j + 1) / 2)]
      have hsum : (∑ j : Fin N, radiusSq (x j) (y j) * (a j - radiusSq (x j) (y j))) +
          ∑ j : Fin N, radiusSq (x j) (y j) ≤
          (1 / 4 : ℝ) * ∑ j : Fin N, (a j + 1) ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hpoint j
      linarith
  · intro N a ω G C X Y j
    unfold coupledHopfDx coupledHopfDy
    simp
  · intro N a ω G C x y ψ j
    unfold coupledHopfDx coupledHopfDy
    have hrad := rot_radiusSq ψ (x j) (y j)
    have hsumX : (∑ k : Fin N, C j k * (rotX ψ (x k) (y k) - rotX ψ (x j) (y j))) =
        (∑ k : Fin N, C j k * (x k - x j)) * Real.cos ψ -
        (∑ k : Fin N, C j k * (y k - y j)) * Real.sin ψ := by
      have hterm : ∀ k : Fin N,
          C j k * (rotX ψ (x k) (y k) - rotX ψ (x j) (y j)) =
          C j k * (x k - x j) * Real.cos ψ - C j k * (y k - y j) * Real.sin ψ := by
        intro k; unfold rotX; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsumY : (∑ k : Fin N, C j k * (rotY ψ (x k) (y k) - rotY ψ (x j) (y j))) =
        (∑ k : Fin N, C j k * (x k - x j)) * Real.sin ψ +
        (∑ k : Fin N, C j k * (y k - y j)) * Real.cos ψ := by
      have hterm : ∀ k : Fin N,
          C j k * (rotY ψ (x k) (y k) - rotY ψ (x j) (y j)) =
          C j k * (x k - x j) * Real.sin ψ + C j k * (y k - y j) * Real.cos ψ := by
        intro k; unfold rotY; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsumX, hsumY]
    unfold hopfDx hopfDy rotX rotY
    unfold radiusSq rotX rotY at hrad
    dsimp only
    have hcoeff : a j - (x j * Real.cos ψ - y j * Real.sin ψ) ^ 2 -
        (x j * Real.sin ψ + y j * Real.cos ψ) ^ 2 = a j - x j ^ 2 - y j ^ 2 := by
      linarith [hrad]
    rw [hcoeff]
    constructor <;> ring

/-! ### Suite 3: Kuramoto Synchrony (`Eq. 2`), Hilbert Analytic Signal (`Eq. 3`) & Metastability Bounds -/

theorem solution_kuramoto_synchrony_hilbert_and_metastability :
    -- (1) Exact Kuramoto bounds `0 <= R(phi) <= 1` and global `U(1)` phase-shift invariance
    (∀ {n : ℕ} (φ : Fin n → ℝ) (ψ : ℝ), 0 < n →
      0 ≤ kuramotoOrder φ ∧ kuramotoOrder φ ≤ 1 ∧
      kuramotoOrder (fun k => φ k + ψ) = kuramotoOrder φ) ∧
    -- (2) Exact pairwise cosine expansion `(n * R(phi))^2 = sum_{j,k} cos(phi_j - phi_k)`
    (∀ {n : ℕ} (φ : Fin n → ℝ),
      ((n : ℝ) * kuramotoOrder φ) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, Real.cos (φ j - φ k)) ∧
    -- (3) Exact full synchrony (`R = 1`) and roots-of-unity desynchronization (`R = 0`, incl. `n = 45`)
    (∀ {n : ℕ} (θ : ℝ), 0 < n → kuramotoOrder (fun _ : Fin n => θ) = 1) ∧
    (∀ n : ℕ, 2 ≤ n → kuramotoOrder (fun k : Fin n => 2 * Real.pi * (k : ℝ) / (n : ℝ)) = 0) ∧
    -- (4) Hilbert analytic signal polar envelope `||z|| = A` vs `|s| <= A` (`Eq. 3`, `IEq1`)
    (∀ A φ : ℝ, 0 ≤ A →
      (analyticSignal A φ).re = narrowbandReal A φ ∧
      (analyticSignal A φ).im = narrowbandHilbert A φ ∧
      analyticSignal A φ = (A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
      ‖analyticSignal A φ‖ = A ∧
      |narrowbandReal A φ| ≤ A) ∧
    -- (5) Exact Popoviciu metastability upper bound `SD(R) <= 1/2` with sharp binary-switching witness
    (∀ {T : ℕ} (r : Fin T → ℝ), 0 < T → (∀ t, 0 ≤ r t ∧ r t ≤ 1) →
      timeVariance r ≤ 1 / 4 ∧ metastability r ≤ 1 / 2) ∧
    metastability (fun t : Fin 2 => if t.1 = 0 then (0 : ℝ) else 1) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, kuramoto_roots_of_unity_zero, ?_, ?_, ?_⟩
  · intro n φ ψ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnn : 0 ≤ kuramotoOrder φ := div_nonneg (norm_nonneg _) (le_of_lt hn_pos)
    have hle : kuramotoOrder φ ≤ 1 := by
      unfold kuramotoOrder kuramotoComplexSum
      rw [div_le_one hn_pos]
      calc ‖∑ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ))‖
          ≤ ∑ k : Fin n, ‖Complex.exp (Complex.I * (φ k : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _k : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I (φ k)
        _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hshift : kuramotoOrder (fun k => φ k + ψ) = kuramotoOrder φ := by
      unfold kuramotoOrder kuramotoComplexSum
      have hfac : (∑ k : Fin n, Complex.exp (Complex.I * ((φ k + ψ : ℝ) : ℂ))) =
          Complex.exp ((ψ : ℂ) * Complex.I) * ∑ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ⟨hnn, hle, hshift⟩
  · intro n φ
    by_cases hn : n = 0
    · subst hn; simp [kuramotoOrder, kuramotoComplexSum]
    · have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      unfold kuramotoOrder
      rw [mul_div_cancel₀ _ hn_ne]
      have hsq : ‖kuramotoComplexSum φ‖ ^ 2 =
          (kuramotoComplexSum φ).re ^ 2 + (kuramotoComplexSum φ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hre : (kuramotoComplexSum φ).re = ∑ k : Fin n, Real.cos (φ k) := by
        unfold kuramotoComplexSum
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      have him : (kuramotoComplexSum φ).im = ∑ k : Fin n, Real.sin (φ k) := by
        unfold kuramotoComplexSum
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]
      rw [hsq, hre, him]
      have hexp : (∑ k : Fin n, Real.cos (φ k)) ^ 2 + (∑ k : Fin n, Real.sin (φ k)) ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n, (Real.cos (φ j) * Real.cos (φ k) + Real.sin (φ j) * Real.sin (φ k)) := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
      rw [hexp]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (Real.cos_sub (φ j) (φ k)).symm
  · intro n θ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    unfold kuramotoOrder kuramotoComplexSum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast,
      div_self (ne_of_gt hn_pos)]
  · intro A φ hA
    have hre : (analyticSignal A φ).re = narrowbandReal A φ := by
      unfold analyticSignal
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have him : (analyticSignal A φ).im = narrowbandHilbert A φ := by
      unfold analyticSignal
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hpol : analyticSignal A φ = (A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      unfold analyticSignal narrowbandReal narrowbandHilbert
      rw [Complex.exp_mul_I]
      push_cast
      ring
    have hnorm : ‖analyticSignal A φ‖ = A := by
      rw [hpol, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hA]
    have habs : |narrowbandReal A φ| ≤ A := by
      unfold narrowbandReal
      rw [abs_mul, abs_of_nonneg hA]
      nlinarith [Real.abs_cos_le_one φ]
    exact ⟨hre, him, hpol, hnorm, habs⟩
  · intro T r hT hr
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hvar : timeVariance r ≤ 1 / 4 := by
      rw [timeVariance_expand hT r]
      have hsq_le : (∑ t : Fin T, (r t) ^ 2) ≤ ∑ t : Fin T, r t :=
        Finset.sum_le_sum fun t _ => by nlinarith [(hr t).1, (hr t).2]
      have hdiv : (∑ t : Fin T, (r t) ^ 2) / (T : ℝ) ≤ timeMean r := by
        unfold timeMean
        exact div_le_div_of_nonneg_right hsq_le (le_of_lt hT_pos)
      nlinarith [sq_nonneg (timeMean r - 1 / 2)]
    refine ⟨hvar, ?_⟩
    unfold metastability
    calc Real.sqrt (timeVariance r)
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hvar
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have hvar : timeVariance (fun t : Fin 2 => if t.1 = 0 then (0 : ℝ) else 1) = (1 / 2 : ℝ) ^ 2 := by
      unfold timeVariance timeMean
      simp [Fin.sum_univ_two]
      norm_num
    unfold metastability
    rw [hvar, Real.sqrt_sq (by norm_num)]

/-! ### Suite 4: Integration (`Eq. 1`), Bifurcation Moments (`mu_2`, `thr`, `k`), `Eq. 4` & Tables 1-2 Audit -/

theorem solution_integration_bifurcation_moments_and_tables1_2_audit :
    -- (1) Normalized percolation integration bounds `[1/N, 1]` and monotonicity
    (∀ {N M : ℕ} (L1 L2 : Fin M → ℝ), 0 < N → 0 < M →
      ((∀ k, L1 k ≤ L2 k) → integrationNormalized (N := N) L1 ≤ integrationNormalized (N := N) L2) ∧
      ((∀ k, 1 ≤ L1 k ∧ L1 k ≤ (N : ℝ)) →
        1 / (N : ℝ) ≤ integrationNormalized (N := N) L1 ∧
        integrationNormalized (N := N) L1 ≤ 1)) ∧
    -- (2) Bifurcation distribution concentration (`1 - rawSecondMoment / tau^2 <= thr`) & Pearson kurtosis `m4 >= m2^2`
    (∀ {m : ℕ} (a : Fin m → ℝ) (τ : ℝ), 0 < m → 0 < τ →
      0 ≤ rawSecondMoment a ∧
      (rawSecondMoment a = 0 ↔ ∀ j, a j = 0) ∧
      1 - rawSecondMoment a / τ ^ 2 ≤ nearCriticalFrac a τ ∧
      (timeVariance a) ^ 2 ≤ fourthCentralMoment a) ∧
    -- (3) `in silico` DBS Euclidean distance metric properties (`Eq. 4`)
    (∀ {n : ℕ} (u v w : Fin n → ℝ),
      0 ≤ euclidDist u v ∧ euclidDist u v = euclidDist v u ∧
      (euclidDist u v = 0 ↔ u = v) ∧
      euclidDist u w ≤ euclidDist u v + euclidDist v w) ∧
    -- (4) Complete Table 1 (`N = 10`) exact means, universal 10/10 UPDRS-III improvement, and symmetric R/L frequency
    (cohortMean (fun i => (table1Patients i).age) = table1PrintedMeanAge ∧
      cohortMean (fun i => (table1Patients i).monthsSinceSurgery) = table1PrintedMeanMonths ∧
      cohortMean (fun i => (table1Patients i).updrsOff) = table1PrintedMeanUpdrsOff ∧
      cohortMean (fun i => (table1Patients i).updrsOn) = table1PrintedMeanUpdrsOn ∧
      cohortMean (fun i => (table1Patients i).updrsOff - (table1Patients i).updrsOn) = 241 / 10 ∧
      cohortMean (fun i => (table1Patients i).rightVolts) = 311 / 100 ∧
      cohortMean (fun i => (table1Patients i).rightPulseWidthUs) = table1PrintedMeanRightPW ∧
      cohortMean (fun i => (table1Patients i).rightFreqHz) = table1PrintedMeanRightFreq ∧
      cohortMean (fun i => (table1Patients i).leftVolts) = table1PrintedMeanLeftVolts ∧
      cohortMean (fun i => (table1Patients i).leftPulseWidthUs) = table1PrintedMeanLeftPW ∧
      cohortMean (fun i => (table1Patients i).leftFreqHz) = table1PrintedMeanLeftFreq ∧
      (∀ i : Fin 10, (table1Patients i).updrsOn < (table1Patients i).updrsOff ∧
        (table1Patients i).rightFreqHz = (table1Patients i).leftFreqHz)) ∧
    -- (5) All 10 Table 1 exact sample variances (`ddof = 1`, `/ 9`) lie strictly within 1-dp rounding of printed SDs
    (((75 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).age) ∧
        cohortSampleVar (fun i => (table1Patients i).age) < (75 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((293 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).monthsSinceSurgery) ∧
        cohortSampleVar (fun i => (table1Patients i).monthsSinceSurgery) < (293 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((73 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).updrsOff) ∧
        cohortSampleVar (fun i => (table1Patients i).updrsOff) < (73 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((106 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).updrsOn) ∧
        cohortSampleVar (fun i => (table1Patients i).updrsOn) < (106 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((13 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).rightVolts) ∧
        cohortSampleVar (fun i => (table1Patients i).rightVolts) < (13 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((95 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).rightPulseWidthUs) ∧
        cohortSampleVar (fun i => (table1Patients i).rightPulseWidthUs) < (95 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((294 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).rightFreqHz) ∧
        cohortSampleVar (fun i => (table1Patients i).rightFreqHz) < (294 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((6 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).leftVolts) ∧
        cohortSampleVar (fun i => (table1Patients i).leftVolts) < (6 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((145 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).leftPulseWidthUs) ∧
        cohortSampleVar (fun i => (table1Patients i).leftPulseWidthUs) < (145 / 10 + 1 / 20 : ℝ) ^ 2) ∧
      ((294 / 10 - 1 / 20 : ℝ) ^ 2 < cohortSampleVar (fun i => (table1Patients i).leftFreqHz) ∧
        cohortSampleVar (fun i => (table1Patients i).leftFreqHz) < (294 / 10 + 1 / 20 : ℝ) ^ 2)) ∧
    -- (6) Cohort & Table 2 parcellation counts (`Par17`, `Par23`, `Par30`, `Par36`)
    (pdCohortN + healthyAgeMatchedN + healthyNonAgeMatchedN = 75 ∧
      2 * rightHemisphereAALN = fullNonCerebellarAALN ∧
      optimalCouplingStepsN * rightHemisphereAALN = 900 ∧
      (table1Patients ⟨8, by omega⟩).updrsOff - (table1Patients ⟨8, by omega⟩).updrsOn = 2 ∧
      (table1Patients ⟨9, by omega⟩).updrsOff - (table1Patients ⟨9, by omega⟩).updrsOn = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N M L1 L2 hN hM
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hfac : 0 ≤ (1 / (M : ℝ)) * (1 / (N : ℝ)) := by positivity
    constructor
    · intro hle
      unfold integrationNormalized
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hle k) hfac
    · intro hbnd
      unfold integrationNormalized
      have hlo : (M : ℝ) ≤ ∑ k : Fin M, L1 k := by
        calc (M : ℝ) = ∑ _k : Fin M, (1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ ≤ ∑ k : Fin M, L1 k := Finset.sum_le_sum fun k _ => (hbnd k).1
      have hhi : ∑ k : Fin M, L1 k ≤ (M : ℝ) * (N : ℝ) := by
        calc ∑ k : Fin M, L1 k ≤ ∑ _k : Fin M, (N : ℝ) := Finset.sum_le_sum fun k _ => (hbnd k).2
          _ = (M : ℝ) * (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      constructor
      · have := mul_le_mul_of_nonneg_left hlo hfac
        have heq : (1 / (M : ℝ)) * (1 / (N : ℝ)) * (M : ℝ) = 1 / (N : ℝ) := by field_simp [hMne, hNne]
        linarith
      · have := mul_le_mul_of_nonneg_left hhi hfac
        have heq : (1 / (M : ℝ)) * (1 / (N : ℝ)) * ((M : ℝ) * (N : ℝ)) = 1 := by field_simp [hMne, hNne]
        linarith
  · intro m a τ hm hτ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hnn : 0 ≤ rawSecondMoment a := by
      unfold rawSecondMoment
      exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (le_of_lt hm_pos)
    have hzero : rawSecondMoment a = 0 ↔ ∀ j, a j = 0 := by
      unfold rawSecondMoment
      rw [div_eq_zero_iff]
      constructor
      · intro h
        have hs : ∑ j : Fin m, (a j) ^ 2 = 0 := h.resolve_right hm_ne
        have hsq0 : ∀ j ∈ (Finset.univ : Finset (Fin m)), (a j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hs
        intro j
        exact sq_eq_zero_iff.mp (hsq0 j (Finset.mem_univ j))
      · intro hall
        left
        simp [hall]
    have hcheb : 1 - rawSecondMoment a / τ ^ 2 ≤ nearCriticalFrac a τ := by
      set Gset : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => |a j| ≤ τ)
      set Bset : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => ¬ (|a j| ≤ τ))
      have hcard : Gset.card + Bset.card = m := by
        have hdisj : Disjoint Gset Bset :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : Gset ∪ Bset = Finset.univ := by
          ext j
          simp [Gset, Bset]
          exact le_or_gt |a j| τ
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hB_le : (Bset.card : ℝ) * τ ^ 2 ≤ ∑ j : Fin m, (a j) ^ 2 := by
        calc (Bset.card : ℝ) * τ ^ 2
            = ∑ _j ∈ Bset, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Bset, (a j) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hgt : τ < |a j| := lt_of_not_ge (Finset.mem_filter.mp hj).2
              have hsq : τ ^ 2 ≤ |a j| ^ 2 := by nlinarith [le_of_lt hτ]
              simpa [sq_abs] using hsq
          _ ≤ ∑ j : Fin m, (a j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (a j))
      have hBfrac : (Bset.card : ℝ) / (m : ℝ) ≤ rawSecondMoment a / τ ^ 2 := by
        unfold rawSecondMoment
        rw [div_div, div_le_div_iff₀ hm_pos (mul_pos hm_pos hτ2_pos)]
        nlinarith [hm_pos]
      have hsum_cast : (Gset.card : ℝ) + (Bset.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard
      have h1 : 1 - (Bset.card : ℝ) / (m : ℝ) = nearCriticalFrac a τ := by
        unfold nearCriticalFrac
        change 1 - (Bset.card : ℝ) / (m : ℝ) = (Gset.card : ℝ) / (m : ℝ)
        field_simp [hm_ne]
        linarith
      linarith
    have hkurt : (timeVariance a) ^ 2 ≤ fourthCentralMoment a := by
      unfold timeVariance fourthCentralMoment
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j => (a j - timeMean a) ^ 2) (fun _ => (1 : ℝ))
      have hones : (∑ _j : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h4 : ∀ j : Fin m, ((a j - timeMean a) ^ 2) ^ 2 = (a j - timeMean a) ^ 4 := fun j => by ring
      simp_rw [mul_one, h4] at hcs
      rw [hones] at hcs
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
      nlinarith [hm_pos]
    exact ⟨hnn, hzero, hcheb, hkurt⟩
  · intro n u v w
    have hnn : 0 ≤ euclidDist u v := Real.sqrt_nonneg _
    have hsym : euclidDist u v = euclidDist v u := by
      unfold euclidDist euclidDistSq
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hzero : euclidDist u v = 0 ↔ u = v := by
      unfold euclidDist euclidDistSq
      have hs_nn : 0 ≤ ∑ i : Fin n, (u i - v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.sqrt_eq_zero hs_nn, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
      constructor
      · intro h
        funext i
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
      · intro h i _
        rw [h, sub_self, zero_pow two_ne_zero]
    have htri : euclidDist u w ≤ euclidDist u v + euclidDist v w := by
      have h1 : 0 ≤ euclidDist u v := Real.sqrt_nonneg _
      have h2 : 0 ≤ euclidDist v w := Real.sqrt_nonneg _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i => u i - v i) (fun i => v i - w i)
      have hinner : ∑ i : Fin n, (u i - v i) * (v i - w i) ≤ euclidDist u v * euclidDist v w := by
        have hsq : (∑ i : Fin n, (u i - v i) * (v i - w i)) ^ 2 ≤
            (euclidDist u v * euclidDist v w) ^ 2 := by
          rw [mul_pow]
          unfold euclidDist euclidDistSq
          rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          exact hcs
        nlinarith [mul_nonneg h1 h2]
      have hsq_tri : euclidDistSq u w ≤ (euclidDist u v + euclidDist v w) ^ 2 := by
        have hexp : euclidDistSq u w = euclidDistSq u v + euclidDistSq v w +
            2 * ∑ i : Fin n, (u i - v i) * (v i - w i) := by
          unfold euclidDistSq
          have ht : ∀ i : Fin n, (u i - w i) ^ 2 =
              (u i - v i) ^ 2 + (v i - w i) ^ 2 + 2 * ((u i - v i) * (v i - w i)) := fun i => by ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        have huv : euclidDist u v ^ 2 = euclidDistSq u v :=
          Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have hvw : euclidDist v w ^ 2 = euclidDistSq v w :=
          Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
        nlinarith [hexp, huv, hvw, hinner]
      unfold euclidDist
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg h1 h2, hsq_tri⟩
    exact ⟨hnn, hsym, hzero, htri⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cohortMean table1Patients table1PrintedMeanAge; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanMonths; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanUpdrsOff; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanUpdrsOn; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanRightPW; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanRightFreq; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanLeftVolts; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanLeftPW; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortMean table1Patients table1PrintedMeanLeftFreq; simp [Fin.sum_univ_succ]; norm_num
    · intro i
      fin_cases i <;> (unfold table1Patients; norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
    · unfold cohortSampleVar cohortMean table1Patients; simp [Fin.sum_univ_succ]; norm_num
  · unfold pdCohortN healthyAgeMatchedN healthyNonAgeMatchedN rightHemisphereAALN
      fullNonCerebellarAALN optimalCouplingStepsN table1Patients
    norm_num

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC5574998.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (`Equ1`, `Par32`): `c = 0..1` step `0.01` has `101 != 100` grid points,
    -- yielding `I_max = 101/100 = 1.01 > 1` on a fully connected graph (`L_c = N`), whereas
    -- trapezoidal quadrature on the same 101-point grid restores exact `[1/N, 1]` normalization.
    ((Fintype.card (Fin 101) = 101 ∧ (101 : ℕ) ≠ 100) ∧
      (∀ N : ℕ, 0 < N →
        integrationPaper101 (N := N) (fun _ => (N : ℝ)) = 101 / 100 ∧
        (1 : ℝ) < integrationPaper101 (N := N) (fun _ => (N : ℝ)) ∧
        integrationTrapezoidal101 (N := N) (fun _ => (N : ℝ)) = 1 ∧
        integrationPaper101 (N := N) (fun _ => (1 : ℝ)) = 101 / (100 * (N : ℝ)) ∧
        integrationTrapezoidal101 (N := N) (fun _ => (1 : ℝ)) = 1 / (N : ℝ))) ∧
    -- Erratum 2 (`Equ4` vs `Par40`): `Equ4` sums over all `n = 45` nodes while `Par40` excludes
    -- the fixed stimulated node `s` (`aEv_s = 0.2`), creating exact squared gap `(aHe_s - 0.2)^2`.
    (∀ (s : Fin rightHemisphereAALN) (aHe aEv : Fin rightHemisphereAALN → ℝ),
      aEv s = inSilicoFixedA →
      euclidDistSq aHe aEv - euclidDistSqExcl s aHe aEv = (aHe s - inSilicoFixedA) ^ 2 ∧
      (aHe s ≠ inSilicoFixedA → euclidDistExcl s aHe aEv < euclidDist aHe aEv) ∧
      (aHe s = 0 → euclidDistSq aHe aEv - euclidDistSqExcl s aHe aEv = 1 / 25)) ∧
    -- Erratum 3 (`Par34` vs `Par35`): Coupling `G` from `0` to `6` in steps of `0.1` has `61 != 60` grid points.
    ((Finset.range 61).card = 61 ∧ (61 : ℕ) ≠ 60 ∧ (60 : ℝ) * (1 / 10 : ℝ) = 6) ∧
    -- Erratum 4 (`Par35`, `Equ3`, `IEq1`): `s(t) = A cos(phi)` is the real signal `Re(z)`, NOT the
    -- complex analytic signal `z = s + i H[s]`, and `i` is the imaginary unit (`I^2 = -1`), not `Im(z)`.
    ((∀ A φ : ℝ, ‖analyticSignal A φ‖ ^ 2 - (narrowbandReal A φ) ^ 2 = (narrowbandHilbert A φ) ^ 2 ∧
        (A ≠ 0 → Real.sin φ ≠ 0 → (narrowbandReal A φ) ^ 2 < ‖analyticSignal A φ‖ ^ 2)) ∧
      Complex.I ^ 2 = -1 ∧ (analyticSignal 1 (Real.pi / 2)).re = 0 ∧
      (analyticSignal 1 (Real.pi / 2)).im = 1) ∧
    -- Erratum 5 (`Fig. 1` caption vs `Par31`): One-sided vs two-tailed unpaired t-test contradicts
    -- significance at `alpha = 0.05` on the entire interval `p_one_sided in (0.025, 0.05)`.
    (∀ p1 : ℝ, 1 / 40 < p1 → p1 < 1 / 20 → p1 < 1 / 20 ∧ 1 / 20 < 2 * p1) ∧
    -- Erratum 6 (`Tab1` XML header colspan `4 + 2` vs `3 + 3`, `R_Volts` mean `3.11 != 3.1`,
    -- and `Par28` H-AM `FoV = 1344 mm = 6 * 64 * 3.5 mm` Siemens 6x6 mosaic artifact vs `Par26` `64` px).
    ((4 + 2 = 3 + 3 ∧ (4 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 3) ∧
      cohortMean (fun i => (table1Patients i).rightVolts) - table1PrintedMeanRightVolts = 1 / 100 ∧
      (1344 : ℝ) / (35 / 10 : ℝ) = 384 ∧ (192 : ℝ) / (3 : ℝ) = 64 ∧
      (384 : ℝ) = 6 * 64 ∧ (1344 : ℝ) = 6 * (64 * (35 / 10 : ℝ))) := by
  refine ⟨⟨⟨by simp, by omega⟩, ?_⟩, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro N hN
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    unfold integrationPaper101 integrationTrapezoidal101
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hNne]
    · have h1 : (1 / 100 : ℝ) * (1 / (N : ℝ)) * (101 * (N : ℝ)) = 101 / 100 := by
        field_simp [hNne]
      linarith
    · have h3 : (101 : ℝ) * (N : ℝ) - ((N : ℝ) + (N : ℝ)) / 2 = 100 * (N : ℝ) := by ring
      rw [h3]
      field_simp [hNne]
    · field_simp [hNne]
    · have h5 : (101 : ℝ) * (1 : ℝ) - ((1 : ℝ) + (1 : ℝ)) / 2 = 100 := by norm_num
      rw [h5]
      field_simp [hNne]
  · intro s aHe aEv hs
    have hdiff : euclidDistSq aHe aEv - euclidDistSqExcl s aHe aEv = (aHe s - inSilicoFixedA) ^ 2 := by
      unfold euclidDistSq euclidDistSqExcl
      have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin rightHemisphereAALN => (aHe i - aEv i) ^ 2)
        (Finset.mem_univ s)
      rw [hs] at hadd
      linarith
    refine ⟨hdiff, ?_, ?_⟩
    · intro hne
      have hgap : 0 < (aHe s - inSilicoFixedA) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hexcl_nn : 0 ≤ euclidDistSqExcl s aHe aEv :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      unfold euclidDist euclidDistExcl
      exact Real.sqrt_lt_sqrt hexcl_nn (by linarith)
    · intro h0
      rw [hdiff, h0]
      unfold inSilicoFixedA
      norm_num
  · refine ⟨?_, Complex.I_sq, ?_, ?_⟩
    · intro A φ
      have hnormsq : ‖analyticSignal A φ‖ ^ 2 =
          (narrowbandReal A φ) ^ 2 + (narrowbandHilbert A φ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        unfold analyticSignal
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          one_mul, sub_zero, add_zero, zero_add]
        ring
      refine ⟨by linarith, ?_⟩
      intro hA hsin
      have hpos : 0 < (narrowbandHilbert A φ) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hA hsin)
      linarith
    · unfold analyticSignal narrowbandReal narrowbandHilbert; simp [Real.cos_pi_div_two]
    · unfold analyticSignal narrowbandReal narrowbandHilbert; simp [Real.sin_pi_div_two]
  · intro p1 hlo hhi
    exact ⟨hhi, by linarith⟩
  · refine ⟨by omega, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
    unfold cohortMean table1Patients table1PrintedMeanRightVolts
    simp [Fin.sum_univ_succ]
    norm_num

end

end BioProblems.ParkinsonDBSWholeBrainHopf
