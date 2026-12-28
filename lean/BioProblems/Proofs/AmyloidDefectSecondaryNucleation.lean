import BioProblems.Statements.AmyloidDefectSecondaryNucleation

/-!
# Formal Proofs for Structural Defects in Amyloid-beta Fibrils Drive Secondary Nucleation

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and 5 verbatim-verified published mathematical/scientific errata (audited directly against
`PMC12923811.xml`) for:

Jing Hu et al. (2026), *Structural defects in amyloid-beta fibrils drive secondary nucleation*,
*Nature Communications*, DOI:10.1038/s41467-026-69377-1, PMID:41708600, PMCID:PMC12923811.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AmyloidDefectSecondaryNucleation

noncomputable section

/-! ### Auxiliary Analytical Helpers -/

private lemma exp_one_gt_short : (271828 : ℝ) / 100000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_short : Real.exp 1 < (271829 : ℝ) / 100000 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_nat_gt_short (n : ℕ) (hn : 1 ≤ n) :
    ((271828 : ℝ) / 100000) ^ n < Real.exp (n : ℝ) := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact pow_lt_pow_left₀ exp_one_gt_short (by norm_num) (by omega)

private lemma exp_nat_lt_short (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (n : ℝ) < ((271829 : ℝ) / 100000) ^ n := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact pow_lt_pow_left₀ exp_one_lt_short (le_of_lt (Real.exp_pos 1)) (by omega)

private lemma proliferationRate_pos {kp k2 m0 n2 : ℝ}
    (hkp : 0 < kp) (hk2 : 0 < k2) (hm0 : 0 < m0) :
    0 < proliferationRate kp k2 m0 n2 := by
  unfold proliferationRate
  have hm : 0 < m0 ^ (n2 + 1) := Real.rpow_pos_of_pos hm0 _
  exact Real.sqrt_pos.mpr (by positivity)

private lemma proliferationRate_sq {kp k2 m0 n2 : ℝ}
    (hkp : 0 < kp) (hk2 : 0 < k2) (hm0 : 0 < m0) :
    (proliferationRate kp k2 m0 n2) ^ 2 = 2 * kp * k2 * m0 ^ (n2 + 1) := by
  unfold proliferationRate
  have hm : 0 ≤ m0 ^ (n2 + 1) := le_of_lt (Real.rpow_pos_of_pos hm0 _)
  exact Real.sq_sqrt (by positivity)

private lemma hasDerivAt_cosh_mul (κ t : ℝ) :
    HasDerivAt (fun s => Real.cosh (κ * s)) (Real.sinh (κ * t) * κ) t := by
  have harg : HasDerivAt (fun s => κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hpos : HasDerivAt (fun s => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := harg.exp
  have hneg : HasDerivAt (fun s => Real.exp (-(κ * s))) (Real.exp (-(κ * t)) * (-κ)) t :=
    harg.neg.exp
  have hsum := (hpos.fun_add hneg).div_const 2
  have hfun : (fun s => (Real.exp (κ * s) + Real.exp (-(κ * s))) / 2) =
      (fun s => Real.cosh (κ * s)) := funext fun s => (Real.cosh_eq (κ * s)).symm
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [Real.sinh_eq]; ring

private lemma hasDerivAt_sinh_mul (κ t : ℝ) :
    HasDerivAt (fun s => Real.sinh (κ * s)) (Real.cosh (κ * t) * κ) t := by
  have harg : HasDerivAt (fun s => κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hpos : HasDerivAt (fun s => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := harg.exp
  have hneg : HasDerivAt (fun s => Real.exp (-(κ * s))) (Real.exp (-(κ * t)) * (-κ)) t :=
    harg.neg.exp
  have hsub := (hpos.fun_sub hneg).div_const 2
  have hfun : (fun s => (Real.exp (κ * s) - Real.exp (-(κ * s))) / 2) =
      (fun s => Real.sinh (κ * s)) := funext fun s => (Real.sinh_eq (κ * s)).symm
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma fcsSingleMode_pos {τ S X : ℝ} (hτ : 0 < τ) (hS : 0 < S) (hX : 0 ≤ X) :
    0 < fcsSingleMode τ S X := by
  unfold fcsSingleMode
  have h1 : 0 < 1 + X / τ := by
    have : 0 ≤ X / τ := div_nonneg hX (le_of_lt hτ)
    linarith
  have h2 : 0 < 1 + X / (τ * S ^ 2) := by
    have : 0 ≤ X / (τ * S ^ 2) := div_nonneg hX (by positivity)
    linarith
  have hs : 0 < Real.sqrt (1 + X / (τ * S ^ 2)) := Real.sqrt_pos.mpr h2
  positivity

private lemma fcsSingleMode_strictAnti {τ S X1 X2 : ℝ}
    (hτ : 0 < τ) (hS : 0 < S) (hX1 : 0 ≤ X1) (hX12 : X1 < X2) :
    fcsSingleMode τ S X2 < fcsSingleMode τ S X1 := by
  unfold fcsSingleMode
  have hX2 : 0 ≤ X2 := le_of_lt (lt_of_le_of_lt hX1 hX12)
  have hS2 : 0 < τ * S ^ 2 := by positivity
  have ha1 : 0 < 1 + X1 / τ := by
    have : 0 ≤ X1 / τ := div_nonneg hX1 (le_of_lt hτ); linarith
  have ha12 : 1 + X1 / τ < 1 + X2 / τ := by
    linarith [div_lt_div_of_pos_right hX12 hτ]
  have hb1 : 0 < 1 + X1 / (τ * S ^ 2) := by
    have : 0 ≤ X1 / (τ * S ^ 2) := div_nonneg hX1 (le_of_lt hS2); linarith
  have hb12 : 1 + X1 / (τ * S ^ 2) < 1 + X2 / (τ * S ^ 2) := by
    linarith [div_lt_div_of_pos_right hX12 hS2]
  have hs1 : 0 < Real.sqrt (1 + X1 / (τ * S ^ 2)) := Real.sqrt_pos.mpr hb1
  have hs12 : Real.sqrt (1 + X1 / (τ * S ^ 2)) < Real.sqrt (1 + X2 / (τ * S ^ 2)) :=
    Real.sqrt_lt_sqrt (le_of_lt hb1) hb12
  have hden_pos : 0 < (1 + X1 / τ) * Real.sqrt (1 + X1 / (τ * S ^ 2)) := mul_pos ha1 hs1
  have hden_lt : (1 + X1 / τ) * Real.sqrt (1 + X1 / (τ * S ^ 2)) <
      (1 + X2 / τ) * Real.sqrt (1 + X2 / (τ * S ^ 2)) :=
    mul_lt_mul'' ha12 hs12 (le_of_lt ha1) (le_of_lt hs1)
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

private lemma totalLigandOfFree_strictMono {cP KD L1 L2 : ℝ}
    (hcP : 0 ≤ cP) (hKD : 0 < KD) (hL1 : 0 ≤ L1) (hL12 : L1 < L2) :
    totalLigandOfFree cP KD L1 < totalLigandOfFree cP KD L2 := by
  unfold totalLigandOfFree
  have hd1 : 0 < L1 + KD := by linarith
  have hd2 : 0 < L2 + KD := by linarith
  have hdiff : cP * L2 / (L2 + KD) - cP * L1 / (L1 + KD) =
      cP * KD * (L2 - L1) / ((L2 + KD) * (L1 + KD)) := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
    ring
  have hnonneg : 0 ≤ cP * L2 / (L2 + KD) - cP * L1 / (L1 + KD) := by
    rw [hdiff]
    have hsub : 0 < L2 - L1 := by linarith
    positivity
  linarith

private lemma freeLigand_pos_and_lt {cP KD cL : ℝ}
    (hcP : 0 < cP) (hKD : 0 < KD) (hcL : 0 < cL) :
    0 < freeLigand cP KD cL ∧ freeLigand cP KD cL < cL := by
  unfold freeLigand
  set B : ℝ := KD + cP - cL
  have hrad_gt : ((1 : ℝ) / 4) * B ^ 2 < ((1 : ℝ) / 4) * B ^ 2 + cL * KD := by
    nlinarith
  have hpos : 0 < -((1 : ℝ) / 2) * B + Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD) := by
    have hsq : |((1 : ℝ) / 2) * B| < Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      linarith
    have habs : ((1 : ℝ) / 2) * B ≤ |((1 : ℝ) / 2) * B| := le_abs_self _
    linarith
  have hlt : -((1 : ℝ) / 2) * B + Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD) < cL := by
    have hrhs_pos : 0 < cL + ((1 : ℝ) / 2) * B := by
      dsimp only [B]; linarith
    have hsqrt_lt : Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD) < cL + ((1 : ℝ) / 2) * B := by
      rw [Real.sqrt_lt' hrhs_pos]
      dsimp only [B]
      nlinarith
    linarith
  exact ⟨hpos, hlt⟩

private lemma freeLigand_solves_quad {cP KD cL : ℝ}
    (hKD : 0 ≤ KD) (hcL : 0 ≤ cL) :
    bindingQuad cP KD cL (freeLigand cP KD cL) = 0 := by
  unfold bindingQuad freeLigand
  set B : ℝ := KD + cP - cL
  have hrad : 0 ≤ ((1 : ℝ) / 4) * B ^ 2 + cL * KD := by positivity
  have hsq : (Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD)) ^ 2 =
      ((1 : ℝ) / 4) * B ^ 2 + cL * KD := Real.sq_sqrt hrad
  set S : ℝ := Real.sqrt (((1 : ℝ) / 4) * B ^ 2 + cL * KD)
  calc
    (-((1 : ℝ) / 2) * B + S) ^ 2 + (-((1 : ℝ) / 2) * B + S) * B - cL * KD
      = S ^ 2 - (((1 : ℝ) / 4) * B ^ 2 + cL * KD) := by ring
    _ = 0 := by linarith

private lemma freeLigand_solves_balance {cP KD cL : ℝ}
    (hcP : 0 < cP) (hKD : 0 < KD) (hcL : 0 < cL) :
    totalLigandOfFree cP KD (freeLigand cP KD cL) = cL := by
  have hLpos : 0 < freeLigand cP KD cL := (freeLigand_pos_and_lt hcP hKD hcL).1
  have hquad : bindingQuad cP KD cL (freeLigand cP KD cL) = 0 :=
    freeLigand_solves_quad (le_of_lt hKD) (le_of_lt hcL)
  have hden : freeLigand cP KD cL + KD ≠ 0 := by linarith
  unfold totalLigandOfFree
  unfold bindingQuad at hquad
  field_simp [hden]
  linarith

/-! ### Suite 1: Master Amyloid-beta Secondary Nucleation ODEs, Conservation & Catalytic Mass -/

/-- **Suite 1 (`Equ1`-`Equ2`, Eqs. 1a-1b)**:
    Complete analytical characterization of Hu et al. (2026)'s master amyloid-beta secondary
    nucleation ODE system:
    1. Exact global monomer-plus-fibril mass conservation `m(t) + M(t) = m(0) + M(0)` for any
       solution `(P, M, m)` of Eq. (1b);
    2. Exact annealed catalytic-mass vs. physical-mass decomposition `M_phys(t) = M_eff(t) + (1 - r) M_0`
       satisfying `M_phys(0) = M_0`, `dM_phys/dt = 2 k_+ m P`, `m(t) + M_eff(t) = m(0) + r M_0`,
       and `m(t) + M_phys(t) = m(0) + M_0`;
    3. Strict positivity and monotonicity (`dP/dt > 0`, `dM/dt > 0`, `dm/dt < 0`) on the active
       polymerization domain `m > 0, P > 0, M >= 0`, plus primary-nucleation initiation at `P = M = 0`;
    4. Exact characterization of the equilibrium manifold `m = 0` in the nonnegative orthant;
    5. Exact `HasDerivAt` evolution law for mean fibril length `L(t) = M(t) / P(t)`. -/
theorem solution_master_ode_conservation_and_catalytic_mass :
    (∀ (kp : ℝ) (P M m : ℝ → ℝ),
      (∀ t, HasDerivAt M (amyloidMRHS kp (m t) (P t)) t) →
      (∀ t, HasDerivAt m (amyloidmRHS kp (m t) (P t)) t) →
      ∀ t, m t + M t = m 0 + M 0) ∧
    (∀ (kp r M0 : ℝ) (P Meff m : ℝ → ℝ),
      Meff 0 = r * M0 →
      (∀ t, HasDerivAt Meff (amyloidMRHS kp (m t) (P t)) t) →
      (∀ t, HasDerivAt m (amyloidmRHS kp (m t) (P t)) t) →
      annealedPhysicalMass (Meff 0) r M0 = M0 ∧
      (∀ t, HasDerivAt (fun s => annealedPhysicalMass (Meff s) r M0)
        (amyloidMRHS kp (m t) (P t)) t) ∧
      (∀ t, m t + Meff t = m 0 + r * M0) ∧
      (∀ t, m t + annealedPhysicalMass (Meff t) r M0 = m 0 + M0)) ∧
    (∀ (k1 k2 kp n1 n2 m P M : ℝ),
      0 < k1 → 0 < k2 → 0 < kp → 0 < m → 0 < P → 0 ≤ M →
      0 < amyloidPRHS k1 k2 n1 n2 m M ∧
      0 < amyloidMRHS kp m P ∧
      amyloidmRHS kp m P < 0 ∧
      0 < amyloidPRHS k1 k2 n1 n2 m 0) ∧
    (∀ (k1 k2 kp n1 n2 m P M : ℝ),
      0 < k1 → 0 < k2 → 0 < kp → 0 < n1 → 0 < n2 → 0 ≤ m → 0 ≤ P → 0 ≤ M →
      (amyloidPRHS k1 k2 n1 n2 0 M = 0 ∧ amyloidMRHS kp 0 P = 0 ∧ amyloidmRHS kp 0 P = 0) ∧
      (amyloidPRHS k1 k2 n1 n2 m M = 0 ↔ m = 0)) ∧
    (∀ (k1 k2 kp n1 n2 t : ℝ) (P M m : ℝ → ℝ),
      0 < P t →
      HasDerivAt P (amyloidPRHS k1 k2 n1 n2 (m t) (M t)) t →
      HasDerivAt M (amyloidMRHS kp (m t) (P t)) t →
      HasDerivAt (fun s => meanFibrilLength (M s) (P s))
        (2 * kp * m t - meanFibrilLength (M t) (P t) *
          (k1 * (m t) ^ n1 / P t + k2 * (m t) ^ n2 * meanFibrilLength (M t) (P t))) t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Global mass conservation
    intro kp P M m hM hm t
    have hsum : ∀ s, HasDerivAt (fun u => m u + M u) 0 s := by
      intro s
      have h := (hm s).add (hM s)
      refine h.congr_deriv ?_
      unfold amyloidMRHS amyloidmRHS
      ring
    exact is_const_of_deriv_eq_zero
      (fun s => (hsum s).differentiableAt)
      (fun s => (hsum s).deriv) t 0
  · -- 2. Annealed catalytic-mass vs physical-mass decomposition
    intro kp r M0 P Meff m hMeff0 hMeff hm
    have hsumEff : ∀ s, HasDerivAt (fun u => m u + Meff u) 0 s := by
      intro s
      have h := (hm s).add (hMeff s)
      refine h.congr_deriv ?_
      unfold amyloidMRHS amyloidmRHS
      ring
    have hconsEff : ∀ t, m t + Meff t = m 0 + Meff 0 := fun t =>
      is_const_of_deriv_eq_zero
        (fun s => (hsumEff s).differentiableAt)
        (fun s => (hsumEff s).deriv) t 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold annealedPhysicalMass; rw [hMeff0]; ring
    · intro t
      have h := (hMeff t).add_const ((1 - r) * M0)
      simpa [annealedPhysicalMass] using h
    · intro t
      rw [hconsEff t, hMeff0]
    · intro t
      unfold annealedPhysicalMass
      have h := hconsEff t
      rw [hMeff0] at h
      linarith
  · -- 3. Strict positivity and monotonicity on active polymerization domain
    intro k1 k2 kp n1 n2 m P M hk1 hk2 hkp hm hP hM
    have hmn1 : 0 < m ^ n1 := Real.rpow_pos_of_pos hm n1
    have hmn2 : 0 < m ^ n2 := Real.rpow_pos_of_pos hm n2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold amyloidPRHS
      have h1 : 0 < k1 * m ^ n1 := mul_pos hk1 hmn1
      have h2 : 0 ≤ k2 * m ^ n2 * M := by positivity
      linarith
    · unfold amyloidMRHS; positivity
    · unfold amyloidmRHS; nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hkp) (mul_pos hm hP)]
    · unfold amyloidPRHS
      have h1 : 0 < k1 * m ^ n1 := mul_pos hk1 hmn1
      linarith
  · -- 4. Equilibrium manifold characterization m = 0
    intro k1 k2 kp n1 n2 m P M hk1 hk2 hkp hn1 hn2 hm hP hM
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · unfold amyloidPRHS
      rw [Real.zero_rpow (ne_of_gt hn1), Real.zero_rpow (ne_of_gt hn2)]
      ring
    · unfold amyloidMRHS; ring
    · unfold amyloidmRHS; ring
    · constructor
      · intro hzero
        by_contra hne
        have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
        have h1 : 0 < k1 * m ^ n1 := mul_pos hk1 (Real.rpow_pos_of_pos hmpos n1)
        have h2 : 0 ≤ k2 * m ^ n2 * M := by
          have : 0 < m ^ n2 := Real.rpow_pos_of_pos hmpos n2
          positivity
        unfold amyloidPRHS at hzero
        linarith
      · intro hm0
        rw [hm0]
        unfold amyloidPRHS
        rw [Real.zero_rpow (ne_of_gt hn1), Real.zero_rpow (ne_of_gt hn2)]
        ring
  · -- 5. Mean fibril length evolution law
    intro k1 k2 kp n1 n2 t P M m hPt hP hM
    have hdiv := hM.div hP (ne_of_gt hPt)
    refine hdiv.congr_deriv ?_
    unfold meanFibrilLength amyloidMRHS amyloidPRHS
    field_simp [ne_of_gt hPt]

/-! ### Suite 2: Early-Time Linearized Proliferation, Hyperbolic Solution & Scaling -/

/-- **Suite 2 (Early-Time Linearized Proliferation, `HasDerivAt` Hyperbolic Solution & Scaling)**:
    1. Exact `HasDerivAt` proof that `(linearizedP, linearizedM)` solves the coupled constant-monomer
       (`m = m_0`) linearized ODEs with exact initial conditions `(P_0, M_0)` and second-order
       proliferation ODE `d^2 M_lin / dt^2 = kappa^2 (M_lin + M_*)`;
    2. Exact characteristic rate factorization `kappa = sqrt(2 k_+ k_2) * m_0^{(n_2 + 1)/2}` and
       monomer-concentration half-time prefactor scaling `1 / kappa(c m_0) = c^{-(n_2 + 1)/2} / kappa(m_0)`;
    3. Exact unseeded linearized half-time inversion `M_lin(t_{1/2}) = m_0 / 2` with `t_{1/2} > 0`;
    4. Exact defect-density modulation `kappa(r k_2) = sqrt(r) kappa(k_2)`, strict early-time
       suppression under annealed seeding `0 < r < 1` (`M_lin(t; r M_0) < M_lin(t; M_0)` for all `t >= 0`),
       and cube-root half-time scaling bounds (`10^3 = 1000`, `1000/12 > 50`, `6.5^3 > 250`). -/
theorem solution_early_time_linearized_proliferation_and_scaling :
    (∀ (k1 k2 kp n1 n2 m0 P0 M0 : ℝ),
      0 < k1 → 0 < k2 → 0 < kp → 0 < m0 →
      linearizedP k1 k2 kp n1 n2 m0 P0 M0 0 = P0 ∧
      linearizedM k1 k2 kp n1 n2 m0 P0 M0 0 = M0 ∧
      (∀ t, HasDerivAt (linearizedP k1 k2 kp n1 n2 m0 P0 M0)
        (amyloidPRHS k1 k2 n1 n2 m0 (linearizedM k1 k2 kp n1 n2 m0 P0 M0 t)) t) ∧
      (∀ t, HasDerivAt (linearizedM k1 k2 kp n1 n2 m0 P0 M0)
        (amyloidMRHS kp m0 (linearizedP k1 k2 kp n1 n2 m0 P0 M0 t)) t) ∧
      (∀ t, HasDerivAt (fun s => amyloidMRHS kp m0 (linearizedP k1 k2 kp n1 n2 m0 P0 M0 s))
        ((proliferationRate kp k2 m0 n2) ^ 2 *
          (linearizedM k1 k2 kp n1 n2 m0 P0 M0 t + primaryMassOffset k1 k2 m0 n1 n2)) t)) ∧
    (∀ (kp k2 m0 n2 c : ℝ),
      0 < kp → 0 < k2 → 0 < m0 → 0 < c →
      proliferationRate kp k2 m0 n2 = Real.sqrt (2 * kp * k2) * m0 ^ ((n2 + 1) / 2) ∧
      proliferationRate kp k2 (c * m0) n2 = c ^ ((n2 + 1) / 2) * proliferationRate kp k2 m0 n2 ∧
      1 / proliferationRate kp k2 (c * m0) n2 =
        c ^ (-((n2 + 1) / 2)) * (1 / proliferationRate kp k2 m0 n2)) ∧
    (∀ (k1 k2 kp n1 n2 m0 : ℝ),
      0 < k1 → 0 < k2 → 0 < kp → 0 < m0 →
      0 < linearizedHalfTime k1 k2 kp n1 n2 m0 ∧
      linearizedM k1 k2 kp n1 n2 m0 0 0 (linearizedHalfTime k1 k2 kp n1 n2 m0) = m0 / 2) ∧
    (∀ (k1 k2 kp n1 n2 m0 P0 M0 r t : ℝ),
      0 < k1 → 0 < k2 → 0 < kp → 0 < m0 → 0 < M0 → 0 < r → r < 1 → 0 ≤ t →
      proliferationRate kp (defectModulatedK2 k2 r) m0 n2 =
        Real.sqrt r * proliferationRate kp k2 m0 n2 ∧
      linearizedM k1 k2 kp n1 n2 m0 P0 (r * M0) t <
        linearizedM k1 k2 kp n1 n2 m0 P0 M0 t) ∧
    ((10 : ℝ) ^ 3 = 1000 ∧ (1000 : ℝ) / 12 > 50 ∧ ((13 : ℝ) / 2) ^ 3 > 250) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · -- 1. Exact HasDerivAt solution of linearized ODEs
    intro k1 k2 kp n1 n2 m0 P0 M0 hk1 hk2 hkp hm0
    set κ : ℝ := proliferationRate kp k2 m0 n2
    set Mstar : ℝ := primaryMassOffset k1 k2 m0 n1 n2
    have hκpos : 0 < κ := proliferationRate_pos hkp hk2 hm0
    have hκne : κ ≠ 0 := ne_of_gt hκpos
    have hκsq : κ ^ 2 = 2 * kp * k2 * m0 ^ (n2 + 1) := proliferationRate_sq hkp hk2 hm0
    have hm0pow : m0 ^ (n2 + 1) = m0 ^ n2 * m0 := by
      rw [Real.rpow_add hm0, Real.rpow_one]
    have hmn12 : m0 ^ n2 * m0 ^ (n1 - n2) = m0 ^ n1 := by
      rw [← Real.rpow_add hm0]
      congr 1; ring
    have hMstar_id : k2 * m0 ^ n2 * Mstar = k1 * m0 ^ n1 := by
      dsimp only [Mstar]; unfold primaryMassOffset
      have hk2ne : k2 ≠ 0 := ne_of_gt hk2
      calc
        k2 * m0 ^ n2 * (k1 / k2 * m0 ^ (n1 - n2))
          = k1 * (m0 ^ n2 * m0 ^ (n1 - n2)) := by field_simp [hk2ne]
        _ = k1 * m0 ^ n1 := by rw [hmn12]
    have hκ_link : 2 * kp * m0 * (k2 * m0 ^ n2) = κ ^ 2 := by
      rw [hκsq, hm0pow]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold linearizedP; simp
    · unfold linearizedM; simp
    · -- HasDerivAt linearizedP
      intro t
      have hcosh := hasDerivAt_cosh_mul κ t
      have hsinh := hasDerivAt_sinh_mul κ t
      have hPderiv : HasDerivAt (linearizedP k1 k2 kp n1 n2 m0 P0 M0)
          (P0 * (Real.sinh (κ * t) * κ) +
            ((k1 * m0 ^ n1 + k2 * m0 ^ n2 * M0) / κ) * (Real.cosh (κ * t) * κ)) t := by
        unfold linearizedP
        exact (hcosh.const_mul P0).add (hsinh.const_mul _)
      refine hPderiv.congr_deriv ?_
      unfold amyloidPRHS linearizedM
      change P0 * (Real.sinh (κ * t) * κ) +
          (k1 * m0 ^ n1 + k2 * m0 ^ n2 * M0) / κ * (Real.cosh (κ * t) * κ) =
        k1 * m0 ^ n1 + k2 * m0 ^ n2 *
          ((M0 + Mstar) * Real.cosh (κ * t) + 2 * kp * m0 * P0 / κ * Real.sinh (κ * t) - Mstar)
      have h1 : k1 * m0 ^ n1 + k2 * m0 ^ n2 *
          ((M0 + Mstar) * Real.cosh (κ * t) + 2 * kp * m0 * P0 / κ * Real.sinh (κ * t) - Mstar) =
          (k2 * m0 ^ n2 * M0 + k2 * m0 ^ n2 * Mstar) * Real.cosh (κ * t) +
          (2 * kp * m0 * (k2 * m0 ^ n2)) / κ * P0 * Real.sinh (κ * t) +
          (k1 * m0 ^ n1 - k2 * m0 ^ n2 * Mstar) := by
        ring
      rw [h1, hMstar_id, hκ_link]
      field_simp [hκne]
      ring
    · -- HasDerivAt linearizedM
      intro t
      have hcosh := hasDerivAt_cosh_mul κ t
      have hsinh := hasDerivAt_sinh_mul κ t
      have hMderiv : HasDerivAt (linearizedM k1 k2 kp n1 n2 m0 P0 M0)
          ((M0 + Mstar) * (Real.sinh (κ * t) * κ) +
            (2 * kp * m0 * P0 / κ) * (Real.cosh (κ * t) * κ)) t := by
        unfold linearizedM
        exact ((hcosh.const_mul (M0 + Mstar)).add (hsinh.const_mul _)).sub_const Mstar
      refine hMderiv.congr_deriv ?_
      unfold amyloidMRHS linearizedP
      change (M0 + Mstar) * (Real.sinh (κ * t) * κ) +
          2 * kp * m0 * P0 / κ * (Real.cosh (κ * t) * κ) =
        2 * kp * m0 * (P0 * Real.cosh (κ * t) +
          (k1 * m0 ^ n1 + k2 * m0 ^ n2 * M0) / κ * Real.sinh (κ * t))
      rw [← hMstar_id]
      have hcoeff : 2 * kp * m0 * (k2 * m0 ^ n2 * Mstar + k2 * m0 ^ n2 * M0) =
          (2 * kp * m0 * (k2 * m0 ^ n2)) * (M0 + Mstar) := by ring
      calc
        (M0 + Mstar) * (Real.sinh (κ * t) * κ) + 2 * kp * m0 * P0 / κ * (Real.cosh (κ * t) * κ)
          = 2 * kp * m0 * P0 * Real.cosh (κ * t) + κ ^ 2 * (M0 + Mstar) / κ * Real.sinh (κ * t) := by
              field_simp [hκne]; ring
        _ = 2 * kp * m0 * P0 * Real.cosh (κ * t) +
            (2 * kp * m0 * (k2 * m0 ^ n2)) * (M0 + Mstar) / κ * Real.sinh (κ * t) := by
              rw [hκ_link]
        _ = 2 * kp * m0 * (P0 * Real.cosh (κ * t) +
            (k2 * m0 ^ n2 * Mstar + k2 * m0 ^ n2 * M0) / κ * Real.sinh (κ * t)) := by
              rw [← hcoeff]; ring
    · -- Second-order proliferation ODE d^2 M_lin / dt^2 = kappa^2 (M_lin + M_*)
      intro t
      have hcosh := hasDerivAt_cosh_mul κ t
      have hsinh := hasDerivAt_sinh_mul κ t
      have hPderiv : HasDerivAt (linearizedP k1 k2 kp n1 n2 m0 P0 M0)
          (P0 * (Real.sinh (κ * t) * κ) +
            ((k1 * m0 ^ n1 + k2 * m0 ^ n2 * M0) / κ) * (Real.cosh (κ * t) * κ)) t := by
        unfold linearizedP
        exact (hcosh.const_mul P0).add (hsinh.const_mul _)
      have h2 := hPderiv.const_mul (2 * kp * m0)
      refine h2.congr_deriv ?_
      unfold linearizedM
      change 2 * kp * m0 * (P0 * (Real.sinh (κ * t) * κ) +
          (k1 * m0 ^ n1 + k2 * m0 ^ n2 * M0) / κ * (Real.cosh (κ * t) * κ)) =
        κ ^ 2 * ((M0 + Mstar) * Real.cosh (κ * t) +
          2 * kp * m0 * P0 / κ * Real.sinh (κ * t) - Mstar + Mstar)
      rw [← hMstar_id]
      calc
        2 * kp * m0 * (P0 * (Real.sinh (κ * t) * κ) +
            (k2 * m0 ^ n2 * Mstar + k2 * m0 ^ n2 * M0) / κ * (Real.cosh (κ * t) * κ))
          = (2 * kp * m0 * (k2 * m0 ^ n2)) * (M0 + Mstar) * Real.cosh (κ * t) +
            2 * kp * m0 * P0 * κ * Real.sinh (κ * t) := by
              field_simp [hκne]; ring
        _ = κ ^ 2 * (M0 + Mstar) * Real.cosh (κ * t) +
            κ ^ 2 * (2 * kp * m0 * P0 / κ) * Real.sinh (κ * t) := by
              rw [hκ_link]; field_simp [hκne]
        _ = κ ^ 2 * ((M0 + Mstar) * Real.cosh (κ * t) +
            2 * kp * m0 * P0 / κ * Real.sinh (κ * t) - Mstar + Mstar) := by ring
  · -- 2. Characteristic rate scaling
    intro kp k2 m0 n2 c hkp hk2 hm0 hc
    have h1 : proliferationRate kp k2 m0 n2 = Real.sqrt (2 * kp * k2) * m0 ^ ((n2 + 1) / 2) := by
      unfold proliferationRate
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hm0)]
      congr 1; ring
    have h2 : proliferationRate kp k2 (c * m0) n2 =
        c ^ ((n2 + 1) / 2) * proliferationRate kp k2 m0 n2 := by
      have hcm : 0 < c * m0 := mul_pos hc hm0
      unfold proliferationRate
      rw [Real.mul_rpow (le_of_lt hc) (le_of_lt hm0)]
      have hrew : 2 * kp * k2 * (c ^ (n2 + 1) * m0 ^ (n2 + 1)) =
          c ^ (n2 + 1) * (2 * kp * k2 * m0 ^ (n2 + 1)) := by ring
      rw [hrew, Real.sqrt_mul (le_of_lt (Real.rpow_pos_of_pos hc _)),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hc)]
      congr 2; ring
    have h3 : 1 / proliferationRate kp k2 (c * m0) n2 =
        c ^ (-((n2 + 1) / 2)) * (1 / proliferationRate kp k2 m0 n2) := by
      rw [h2, Real.rpow_neg (le_of_lt hc)]
      have hcpos : (c ^ ((n2 + 1) / 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      have hκne : proliferationRate kp k2 m0 n2 ≠ 0 := ne_of_gt (proliferationRate_pos hkp hk2 hm0)
      field_simp [hcpos, hκne]
    exact ⟨h1, h2, h3⟩
  · -- 3. Exact unseeded linearized half-time inversion
    intro k1 k2 kp n1 n2 m0 hk1 hk2 hkp hm0
    set κ : ℝ := proliferationRate kp k2 m0 n2
    set Mstar : ℝ := primaryMassOffset k1 k2 m0 n1 n2
    have hκpos : 0 < κ := proliferationRate_pos hkp hk2 hm0
    have hMstar_pos : 0 < Mstar := by
      dsimp only [Mstar]; unfold primaryMassOffset
      have : 0 < m0 ^ (n1 - n2) := Real.rpow_pos_of_pos hm0 _
      positivity
    set u : ℝ := 1 + m0 / (2 * Mstar)
    have hu1 : 1 < u := by
      dsimp only [u]
      have : 0 < m0 / (2 * Mstar) := by positivity
      linarith
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    set s : ℝ := Real.sqrt (u ^ 2 - 1)
    have hspos : 0 < s := Real.sqrt_pos.mpr hu2
    have hssq : s ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu2)
    have hus1 : 1 < u + s := by linarith
    have huspos : 0 < u + s := by linarith
    refine ⟨?_, ?_⟩
    · unfold linearizedHalfTime
      exact div_pos (Real.log_pos hus1) hκpos
    · unfold linearizedM linearizedHalfTime
      have hκt : κ * (Real.log (u + s) / κ) = Real.log (u + s) :=
        mul_div_cancel₀ _ (ne_of_gt hκpos)
      change (0 + Mstar) * Real.cosh (κ * (Real.log (u + s) / κ)) +
          2 * kp * m0 * 0 / κ * Real.sinh (κ * (Real.log (u + s) / κ)) - Mstar = m0 / 2
      rw [hκt, Real.cosh_eq, Real.exp_log huspos, Real.exp_neg, Real.exp_log huspos]
      have hinv : (u + s)⁻¹ = u - s := by
        have hmul : (u + s) * (u - s) = 1 := by nlinarith
        exact inv_eq_of_mul_eq_one_right hmul
      rw [hinv]
      have hmid : (u + s + (u - s)) / 2 = u := by ring
      rw [hmid]
      dsimp only [u]
      field_simp [ne_of_gt hMstar_pos]
      ring
  · -- 4. Defect-density modulation & strict annealed early-time suppression
    intro k1 k2 kp n1 n2 m0 P0 M0 r t hk1 hk2 hkp hm0 hM0 hr0 hr1 ht
    constructor
    · unfold proliferationRate defectModulatedK2
      have hrew : 2 * kp * (k2 * r) * m0 ^ (n2 + 1) = r * (2 * kp * k2 * m0 ^ (n2 + 1)) := by ring
      rw [hrew, Real.sqrt_mul (le_of_lt hr0)]
    · unfold linearizedM
      have hcosh : 0 < Real.cosh (proliferationRate kp k2 m0 n2 * t) := Real.cosh_pos _
      have hrM : r * M0 < M0 := by nlinarith
      nlinarith

/-! ### Suite 3: Two-Component 3D Gaussian FCS Autocorrelation (`Equ3`) & Verbatim Erratum 1 -/

/-- **Suite 3 (`Equ3`, Two-Component 3D Gaussian FCS & Verbatim Published Erratum 1)**:
    1. Exact zero-lag amplitude `Y_exact(0) = Y_printed(0) = 1 + 1 / N`;
    2. Strict baseline positivity `1 < Y_exact(X) <= 1 + 1 / N`, strict decrease in lag time `X >= 0`,
       and exact asymptotic upper envelope `Y_exact(X) - 1 <= (1/N)/(1 + X / max tau_1 tau_2)`;
    3. **Verbatim Erratum 1 (`Equ3`)**: exact closed-form gap identity, strict sign dichotomy
       (`Y_printed < Y_exact` for `tau_1 < tau_2`, `Y_exact < Y_printed` for `tau_2 < tau_1`,
       and equality iff `tau_1 = tau_2`), proving the printed `tau_D1 S^2` axial factor creates a
       strict systematic bias at every `X > 0` whenever `tau_D1 != tau_D2`;
    4. Exact sharp axial-ratio bounds `sqrt(tau_1 / tau_2) < R_2(X) < 1` for `0 < tau_1 < tau_2`
       and concrete Hu et al. (2026) bounds (`tau_1 = 27 us`, `tau_2 = 126 us`, `S = 5`):
       asymptotic tail ratio `sqrt(27/126) = sqrt(3/14) < 47/100` (`>53%` underestimate) and
       at `X = 3150 us = tau_2 S^2`, `R_2(3150) = sqrt(6/17) < 6/10` (`>40%` underestimate). -/
theorem solution_fcs_autocorrelation_and_erratum1 :
    (∀ (N f2 τ1 τ2 S : ℝ), N ≠ 0 → τ1 ≠ 0 → τ2 ≠ 0 → S ≠ 0 →
      fcsExact N f2 τ1 τ2 S 0 = 1 + 1 / N ∧
      fcsPublishedErratum N f2 τ1 τ2 S 0 = 1 + 1 / N) ∧
    (∀ (N f2 τ1 τ2 S X : ℝ),
      0 < N → 0 ≤ f2 → f2 ≤ 1 → 0 < τ1 → 0 < τ2 → 0 < S → 0 ≤ X →
      1 < fcsExact N f2 τ1 τ2 S X ∧
      fcsExact N f2 τ1 τ2 S X ≤ 1 + 1 / N ∧
      fcsExact N f2 τ1 τ2 S X - 1 ≤ (1 / N) * (1 / (1 + X / max τ1 τ2))) ∧
    (∀ (N f2 τ1 τ2 S X1 X2 : ℝ),
      0 < N → 0 ≤ f2 → f2 ≤ 1 → 0 < τ1 → 0 < τ2 → 0 < S → 0 ≤ X1 → X1 < X2 →
      fcsExact N f2 τ1 τ2 S X2 < fcsExact N f2 τ1 τ2 S X1) ∧
    (∀ (N f2 τ1 τ2 S X : ℝ),
      0 < N → 0 < f2 → 0 < τ1 → 0 < τ2 → 0 < S → 0 < X →
      fcsExact N f2 τ1 τ2 S X - fcsPublishedErratum N f2 τ1 τ2 S X =
        (f2 / (N * (1 + X / τ2))) *
          (1 / Real.sqrt (1 + X / (τ2 * S ^ 2)) - 1 / Real.sqrt (1 + X / (τ1 * S ^ 2))) ∧
      (τ1 < τ2 → fcsPublishedErratum N f2 τ1 τ2 S X < fcsExact N f2 τ1 τ2 S X) ∧
      (τ2 < τ1 → fcsExact N f2 τ1 τ2 S X < fcsPublishedErratum N f2 τ1 τ2 S X) ∧
      (fcsExact N f2 τ1 τ2 S X = fcsPublishedErratum N f2 τ1 τ2 S X ↔ τ1 = τ2)) ∧
    (∀ (τ1 τ2 S X : ℝ), 0 < τ1 → τ1 < τ2 → 0 < S → 0 < X →
      Real.sqrt (τ1 / τ2) < fcsSecondAxialRatio τ1 τ2 S X ∧
      fcsSecondAxialRatio τ1 τ2 S X < 1) ∧
    (Real.sqrt (witnessHu2026.fcsTauD1_us / witnessHu2026.fcsTauD2_us) < (47 : ℝ) / 100 ∧
      fcsSecondAxialRatio witnessHu2026.fcsTauD1_us witnessHu2026.fcsTauD2_us
        witnessHu2026.fcsS (witnessHu2026.fcsTauD2_us * witnessHu2026.fcsS ^ 2) < (6 : ℝ) / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Exact zero-lag amplitude
    intro N f2 τ1 τ2 S hN _ _ _
    constructor
    · unfold fcsExact fcsSingleMode; simp; ring
    · unfold fcsPublishedErratum; simp; ring
  · -- 2. Baseline positivity, upper bound & asymptotic envelope
    intro N f2 τ1 τ2 S X hN hf0 hf1 hτ1 hτ2 hS hX
    have hm1 : 0 < fcsSingleMode τ1 S X := fcsSingleMode_pos hτ1 hS hX
    have hm2 : 0 < fcsSingleMode τ2 S X := fcsSingleMode_pos hτ2 hS hX
    have hle1 : ∀ τ : ℝ, 0 < τ → fcsSingleMode τ S X ≤ 1 / (1 + X / max τ1 τ2) →
        fcsSingleMode τ S X ≤ 1 := by
      intro τ _ hle
      have hmax : 0 < max τ1 τ2 := lt_of_lt_of_le hτ1 (le_max_left τ1 τ2)
      have hden : 1 ≤ 1 + X / max τ1 τ2 := by
        have : 0 ≤ X / max τ1 τ2 := div_nonneg hX (le_of_lt hmax); linarith
      exact le_trans hle (div_le_one_of_le₀ hden (by linarith))
    have hbound : ∀ τ : ℝ, 0 < τ → τ ≤ max τ1 τ2 →
        fcsSingleMode τ S X ≤ 1 / (1 + X / max τ1 τ2) := by
      intro τ hτ hτmax
      unfold fcsSingleMode
      have hmax : 0 < max τ1 τ2 := lt_of_lt_of_le hτ hτmax
      have hdenM : 0 < 1 + X / max τ1 τ2 := by
        have : 0 ≤ X / max τ1 τ2 := div_nonneg hX (le_of_lt hmax); linarith
      have hdiv_le : X / max τ1 τ2 ≤ X / τ :=
        div_le_div_of_nonneg_left hX hτ hτmax
      have hlat : 1 + X / max τ1 τ2 ≤ 1 + X / τ := by linarith
      have hax : 1 ≤ Real.sqrt (1 + X / (τ * S ^ 2)) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have : 0 ≤ X / (τ * S ^ 2) := div_nonneg hX (by positivity)
        linarith
      have hprod : 1 + X / max τ1 τ2 ≤ (1 + X / τ) * Real.sqrt (1 + X / (τ * S ^ 2)) := by
        calc
          1 + X / max τ1 τ2 ≤ 1 + X / τ := hlat
          _ = (1 + X / τ) * 1 := by ring
          _ ≤ (1 + X / τ) * Real.sqrt (1 + X / (τ * S ^ 2)) :=
            mul_le_mul_of_nonneg_left hax (by linarith)
      exact one_div_le_one_div_of_le hdenM hprod
    have hb1 := hbound τ1 hτ1 (le_max_left τ1 τ2)
    have hb2 := hbound τ2 hτ2 (le_max_right τ1 τ2)
    have hm1_le1 := hle1 τ1 hτ1 hb1
    have hm2_le1 := hle1 τ2 hτ2 hb2
    have hcomb_pos : 0 < (1 - f2) * fcsSingleMode τ1 S X + f2 * fcsSingleMode τ2 S X := by
      by_cases hf : f2 = 0
      · rw [hf]; linarith
      · have hfpos : 0 < f2 := lt_of_le_of_ne hf0 (Ne.symm hf)
        have h1 : 0 ≤ (1 - f2) * fcsSingleMode τ1 S X := mul_nonneg (by linarith) (le_of_lt hm1)
        have h2 : 0 < f2 * fcsSingleMode τ2 S X := mul_pos hfpos hm2
        linarith
    have hcomb_le1 : (1 - f2) * fcsSingleMode τ1 S X + f2 * fcsSingleMode τ2 S X ≤ 1 := by
      nlinarith
    have hcomb_env : (1 - f2) * fcsSingleMode τ1 S X + f2 * fcsSingleMode τ2 S X ≤
        1 / (1 + X / max τ1 τ2) := by
      nlinarith
    unfold fcsExact
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < (1 / N) * ((1 - f2) * fcsSingleMode τ1 S X + f2 * fcsSingleMode τ2 S X) :=
        mul_pos (one_div_pos.mpr hN) hcomb_pos
      linarith
    · have : (1 / N) * ((1 - f2) * fcsSingleMode τ1 S X + f2 * fcsSingleMode τ2 S X) ≤ 1 / N := by
        nlinarith [one_div_pos.mpr hN]
      linarith
    · have := mul_le_mul_of_nonneg_left hcomb_env (le_of_lt (one_div_pos.mpr hN))
      linarith
  · -- 3. Strict decrease in X >= 0
    intro N f2 τ1 τ2 S X1 X2 hN hf0 hf1 hτ1 hτ2 hS hX1 hX12
    have hd1 : fcsSingleMode τ1 S X2 < fcsSingleMode τ1 S X1 :=
      fcsSingleMode_strictAnti hτ1 hS hX1 hX12
    have hd2 : fcsSingleMode τ2 S X2 < fcsSingleMode τ2 S X1 :=
      fcsSingleMode_strictAnti hτ2 hS hX1 hX12
    have hcomb : (1 - f2) * fcsSingleMode τ1 S X2 + f2 * fcsSingleMode τ2 S X2 <
        (1 - f2) * fcsSingleMode τ1 S X1 + f2 * fcsSingleMode τ2 S X1 := by
      by_cases hf : f2 = 0
      · rw [hf]; linarith
      · have hfpos : 0 < f2 := lt_of_le_of_ne hf0 (Ne.symm hf)
        nlinarith
    unfold fcsExact
    have hinvN : 0 < 1 / N := one_div_pos.mpr hN
    nlinarith
  · -- 4. Exact closed-form gap & sign dichotomy (Verbatim Erratum 1)
    intro N f2 τ1 τ2 S X hN hf2 hτ1 hτ2 hS hX
    have h12pos : 0 < 1 + X / τ2 := by
      have : 0 < X / τ2 := div_pos hX hτ2; linarith
    have hs1pos : 0 < Real.sqrt (1 + X / (τ1 * S ^ 2)) :=
      Real.sqrt_pos.mpr (by have : 0 < X / (τ1 * S ^ 2) := div_pos hX (by positivity); linarith)
    have hs2pos : 0 < Real.sqrt (1 + X / (τ2 * S ^ 2)) :=
      Real.sqrt_pos.mpr (by have : 0 < X / (τ2 * S ^ 2) := div_pos hX (by positivity); linarith)
    have hgap : fcsExact N f2 τ1 τ2 S X - fcsPublishedErratum N f2 τ1 τ2 S X =
        (f2 / (N * (1 + X / τ2))) *
          (1 / Real.sqrt (1 + X / (τ2 * S ^ 2)) - 1 / Real.sqrt (1 + X / (τ1 * S ^ 2))) := by
      unfold fcsExact fcsPublishedErratum fcsSingleMode
      field_simp [ne_of_gt hN, ne_of_gt h12pos, ne_of_gt hs1pos, ne_of_gt hs2pos]
      ring
    have hpref : 0 < f2 / (N * (1 + X / τ2)) := div_pos hf2 (mul_pos hN h12pos)
    have hlt_dir : ∀ a b : ℝ, 0 < a → a < b →
        0 < 1 / Real.sqrt (1 + X / (b * S ^ 2)) - 1 / Real.sqrt (1 + X / (a * S ^ 2)) := by
      intro a b ha hab
      have hb : 0 < b := lt_trans ha hab
      have hba : a * S ^ 2 < b * S ^ 2 := mul_lt_mul_of_pos_right hab (sq_pos_of_pos hS)
      have hdiv : X / (b * S ^ 2) < X / (a * S ^ 2) := div_lt_div_of_pos_left hX (by positivity) hba
      have harg_pos : 0 < 1 + X / (b * S ^ 2) := by
        have : 0 < X / (b * S ^ 2) := div_pos hX (by positivity); linarith
      have hsqrt_lt : Real.sqrt (1 + X / (b * S ^ 2)) < Real.sqrt (1 + X / (a * S ^ 2)) :=
        Real.sqrt_lt_sqrt (le_of_lt harg_pos) (by linarith)
      have hinv := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr harg_pos) hsqrt_lt
      linarith
    refine ⟨hgap, ?_, ?_, ?_⟩
    · intro h12
      have hd := hlt_dir τ1 τ2 hτ1 h12
      linarith [mul_pos hpref hd]
    · intro h21
      have hd := hlt_dir τ2 τ1 hτ2 h21
      have hneg : fcsExact N f2 τ1 τ2 S X - fcsPublishedErratum N f2 τ1 τ2 S X < 0 := by
        rw [hgap]
        nlinarith
      linarith
    · constructor
      · intro heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · have hd := hlt_dir τ1 τ2 hτ1 h12
          linarith [mul_pos hpref hd]
        · have hd := hlt_dir τ2 τ1 hτ2 h21
          have hneg : fcsExact N f2 τ1 τ2 S X - fcsPublishedErratum N f2 τ1 τ2 S X < 0 := by
            rw [hgap]; nlinarith
          linarith
      · intro heq
        subst heq
        simp at hgap
        linarith
  · -- 5. Sharp second-species axial bias bounds
    intro τ1 τ2 S X hτ1 h12 hS hX
    have hτ2 : 0 < τ2 := lt_trans hτ1 h12
    have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
    have ha1 : 0 < 1 + X / (τ1 * S ^ 2) := by
      have : 0 < X / (τ1 * S ^ 2) := div_pos hX (mul_pos hτ1 hS2); linarith
    have ha2 : 0 < 1 + X / (τ2 * S ^ 2) := by
      have : 0 < X / (τ2 * S ^ 2) := div_pos hX (mul_pos hτ2 hS2); linarith
    unfold fcsSecondAxialRatio
    rw [← Real.sqrt_div (le_of_lt ha2)]
    constructor
    · apply Real.sqrt_lt_sqrt (le_of_lt (div_pos hτ1 hτ2))
      rw [div_lt_div_iff₀ hτ2 ha1]
      have hrew : τ2 * (1 + X / (τ2 * S ^ 2)) - τ1 * (1 + X / (τ1 * S ^ 2)) = τ2 - τ1 := by
        field_simp [ne_of_gt hτ1, ne_of_gt hτ2, ne_of_gt hS2]
        ring
      linarith
    · calc
        Real.sqrt ((1 + X / (τ2 * S ^ 2)) / (1 + X / (τ1 * S ^ 2)))
          < Real.sqrt 1 := by
              apply Real.sqrt_lt_sqrt (div_nonneg (le_of_lt ha2) (le_of_lt ha1))
              rw [div_lt_one ha1]
              have hdiv : X / (τ2 * S ^ 2) < X / (τ1 * S ^ 2) :=
                div_lt_div_of_pos_left hX (mul_pos hτ1 hS2) (mul_lt_mul_of_pos_right h12 hS2)
              linarith
        _ = 1 := Real.sqrt_one
  · -- 6. Concrete Hu et al. (2026) parameter witness bounds
    unfold fcsSecondAxialRatio witnessHu2026
    constructor
    · rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    · rw [← Real.sqrt_div (by norm_num), Real.sqrt_lt' (by norm_num)]
      norm_num

/-! ### Suite 4: Exact 1:1 Equilibrium Ligand-Defect Binding Isotherm (`Equ4`-`Equ8`, Eqs. 2-5b) -/

/-- **Suite 4 (`Equ4`-`Equ8`, Eqs. 2-5b, Exact 1:1 Ligand-Defect Binding Isotherm)**:
    1. Exact algebraic equivalence between mass-balance Eq. (2) and quadratic Eq. (3) on `L + K_D > 0`;
    2. Existence, strict physical bounds `0 < [L] < c_L`, and uniqueness of the positive root
       Eq. (4), exact stoichiometry/fitting reduction `bindingFitY = a * freeLigand (s * M_0) K_D x`,
       and exact boundary limits (`c_L = 0 -> 0`, `c_P = 0 -> c_L`);
    3. Exact strict monotonicity in ALL four physical parameters: strictly increasing in `c_L` with
       incremental slope strictly inside `(0, 1)`, strictly increasing in `K_D`, and strictly
       decreasing in `c_P = s M_0` (hence in both `s` and `M_0`);
    4. Exact bound-complex identity `[PL] = c_P [L] / ([L] + K_D) in (0, min c_P c_L)` and exact
       low-ligand (`c_L K_D / (K_D + c_P) < [L]`) and high-ligand
       (`[L] - (c_L - c_P) = c_P K_D / ([L] + K_D)`) asymptotic envelopes. -/
theorem solution_ligand_defect_binding_isotherm_and_monotonicity :
    (∀ (cP KD cL L : ℝ), 0 < L + KD →
      (totalLigandOfFree cP KD L = cL ↔ bindingQuad cP KD cL L = 0)) ∧
    (∀ (cP KD cL : ℝ), 0 < cP → 0 < KD → 0 < cL →
      0 < freeLigand cP KD cL ∧
      freeLigand cP KD cL < cL ∧
      totalLigandOfFree cP KD (freeLigand cP KD cL) = cL ∧
      bindingQuad cP KD cL (freeLigand cP KD cL) = 0 ∧
      (∀ L : ℝ, 0 ≤ L → totalLigandOfFree cP KD L = cL → L = freeLigand cP KD cL) ∧
      (∀ L : ℝ, 0 ≤ L → bindingQuad cP KD cL L = 0 → L = freeLigand cP KD cL)) ∧
    (∀ (a KD s M0 x cP : ℝ), 0 ≤ KD → 0 ≤ cP → 0 ≤ x →
      bindingFitY a KD s M0 x = a * freeLigand (s * M0) KD x ∧
      freeLigand cP KD 0 = 0 ∧
      freeLigand 0 KD x = x) ∧
    (∀ (cP KD cL1 cL2 : ℝ), 0 < cP → 0 < KD → 0 < cL1 → cL1 < cL2 →
      0 < freeLigand cP KD cL2 - freeLigand cP KD cL1 ∧
      freeLigand cP KD cL2 - freeLigand cP KD cL1 < cL2 - cL1) ∧
    (∀ (cP KD1 KD2 cL : ℝ), 0 < cP → 0 < KD1 → KD1 < KD2 → 0 < cL →
      freeLigand cP KD1 cL < freeLigand cP KD2 cL) ∧
    (∀ (cP1 cP2 KD cL : ℝ), 0 < cP1 → cP1 < cP2 → 0 < KD → 0 < cL →
      freeLigand cP2 KD cL < freeLigand cP1 KD cL) ∧
    (∀ (cP KD cL : ℝ), 0 < cP → 0 < KD → 0 < cL →
      boundLigand cP KD cL = cP * freeLigand cP KD cL / (freeLigand cP KD cL + KD) ∧
      0 < boundLigand cP KD cL ∧
      boundLigand cP KD cL < cP ∧
      boundLigand cP KD cL < cL ∧
      cL * KD / (KD + cP) < freeLigand cP KD cL ∧
      freeLigand cP KD cL - (cL - cP) = cP * KD / (freeLigand cP KD cL + KD)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Mass balance <-> quadratic
    intro cP KD cL L hden
    have hne : L + KD ≠ 0 := ne_of_gt hden
    unfold totalLigandOfFree bindingQuad
    constructor
    · intro h
      have hmul : (L + cP * L / (L + KD)) * (L + KD) = cL * (L + KD) := by rw [h]
      have hsimp : (L + cP * L / (L + KD)) * (L + KD) = L * (L + KD) + cP * L := by
        field_simp [hne]
      linarith
    · intro h
      field_simp [hne]
      linarith
  · -- 2. Existence, bounds, uniqueness of physical root
    intro cP KD cL hcP hKD hcL
    obtain ⟨hpos, hlt⟩ := freeLigand_pos_and_lt hcP hKD hcL
    have hbal := freeLigand_solves_balance hcP hKD hcL
    have hquad : bindingQuad cP KD cL (freeLigand cP KD cL) = 0 :=
      freeLigand_solves_quad (le_of_lt hKD) (le_of_lt hcL)
    have huniq_bal : ∀ L : ℝ, 0 ≤ L → totalLigandOfFree cP KD L = cL → L = freeLigand cP KD cL := by
      intro L hL hLb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := totalLigandOfFree_strictMono (le_of_lt hcP) hKD hL h1
        linarith
      · have := totalLigandOfFree_strictMono (le_of_lt hcP) hKD (le_of_lt hpos) h2
        linarith
    refine ⟨hpos, hlt, hbal, hquad, huniq_bal, ?_⟩
    intro L hL hLq
    apply huniq_bal L hL
    have hden : L + KD ≠ 0 := by linarith
    unfold totalLigandOfFree
    unfold bindingQuad at hLq
    field_simp [hden]
    linarith
  · -- 3. Stoichiometry/fitting reduction & boundary limits
    intro a KD s M0 x cP hKD hcP hx
    refine ⟨?_, ?_, ?_⟩
    · unfold bindingFitY bindingFitB freeLigand; rfl
    · unfold freeLigand
      have hsq : ((1 : ℝ) / 4) * (KD + cP - 0) ^ 2 + 0 * KD =
          (((1 : ℝ) / 2) * (KD + cP)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      ring
    · unfold freeLigand
      have hsq : ((1 : ℝ) / 4) * (KD + 0 - x) ^ 2 + x * KD =
          (((1 : ℝ) / 2) * (KD + x)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      ring
  · -- 4. Strict increase in cL with slope in (0, 1)
    intro cP KD cL1 cL2 hcP hKD hcL1 hcL12
    have hcL2 : 0 < cL2 := lt_trans hcL1 hcL12
    set L1 := freeLigand cP KD cL1
    set L2 := freeLigand cP KD cL2
    have hL1pos : 0 < L1 := (freeLigand_pos_and_lt hcP hKD hcL1).1
    have hL2pos : 0 < L2 := (freeLigand_pos_and_lt hcP hKD hcL2).1
    have hb1 : totalLigandOfFree cP KD L1 = cL1 := freeLigand_solves_balance hcP hKD hcL1
    have hb2 : totalLigandOfFree cP KD L2 = cL2 := freeLigand_solves_balance hcP hKD hcL2
    have hL12 : L1 < L2 := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [heq] at hb2; linarith
      · have := totalLigandOfFree_strictMono (le_of_lt hcP) hKD (le_of_lt hL2pos) hgt
        linarith
    have hbound_inc : cP * L1 / (L1 + KD) < cP * L2 / (L2 + KD) := by
      have hd1 : 0 < L1 + KD := by linarith
      have hd2 : 0 < L2 + KD := by linarith
      have hdiff : cP * L2 / (L2 + KD) - cP * L1 / (L1 + KD) =
          cP * KD * (L2 - L1) / ((L2 + KD) * (L1 + KD)) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
      have hsub : 0 < L2 - L1 := by linarith
      have : 0 < cP * L2 / (L2 + KD) - cP * L1 / (L1 + KD) := by
        rw [hdiff]; positivity
      linarith
    unfold totalLigandOfFree at hb1 hb2
    exact ⟨by linarith, by linarith⟩
  · -- 5. Strict increase in KD
    intro cP KD1 KD2 cL hcP hKD1 hKD12 hcL
    have hKD2 : 0 < KD2 := lt_trans hKD1 hKD12
    set L1 := freeLigand cP KD1 cL
    set L2 := freeLigand cP KD2 cL
    have hL1pos : 0 < L1 := (freeLigand_pos_and_lt hcP hKD1 hcL).1
    have hL2pos : 0 < L2 := (freeLigand_pos_and_lt hcP hKD2 hcL).1
    have hb1 : totalLigandOfFree cP KD1 L1 = cL := freeLigand_solves_balance hcP hKD1 hcL
    have hb2 : totalLigandOfFree cP KD2 L2 = cL := freeLigand_solves_balance hcP hKD2 hcL
    by_contra hle
    push Not at hle
    have hstep1 : totalLigandOfFree cP KD2 L2 ≤ totalLigandOfFree cP KD2 L1 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact le_of_lt (totalLigandOfFree_strictMono (le_of_lt hcP) hKD2 (le_of_lt hL2pos) hlt)
    have hstep2 : totalLigandOfFree cP KD2 L1 < totalLigandOfFree cP KD1 L1 := by
      unfold totalLigandOfFree
      have hdiv : cP * L1 / (L1 + KD2) < cP * L1 / (L1 + KD1) :=
        div_lt_div_of_pos_left (mul_pos hcP hL1pos) (by linarith) (by linarith)
      linarith
    linarith
  · -- 6. Strict decrease in cP
    intro cP1 cP2 KD cL hcP1 hcP12 hKD hcL
    have hcP2 : 0 < cP2 := lt_trans hcP1 hcP12
    set L1 := freeLigand cP1 KD cL
    set L2 := freeLigand cP2 KD cL
    have hL1pos : 0 < L1 := (freeLigand_pos_and_lt hcP1 hKD hcL).1
    have hL2pos : 0 < L2 := (freeLigand_pos_and_lt hcP2 hKD hcL).1
    have hb1 : totalLigandOfFree cP1 KD L1 = cL := freeLigand_solves_balance hcP1 hKD hcL
    have hb2 : totalLigandOfFree cP2 KD L2 = cL := freeLigand_solves_balance hcP2 hKD hcL
    by_contra hle
    push Not at hle
    have hstep1 : totalLigandOfFree cP2 KD L1 ≤ totalLigandOfFree cP2 KD L2 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact le_of_lt (totalLigandOfFree_strictMono (le_of_lt hcP2) hKD (le_of_lt hL1pos) hlt)
    have hstep2 : totalLigandOfFree cP1 KD L1 < totalLigandOfFree cP2 KD L1 := by
      unfold totalLigandOfFree
      have hd : 0 < L1 + KD := by linarith
      have hmul : cP1 * L1 < cP2 * L1 := mul_lt_mul_of_pos_right hcP12 hL1pos
      linarith [div_lt_div_of_pos_right hmul hd]
    linarith
  · -- 7. Bound complex identity & low-/high-ligand asymptotic envelopes
    intro cP KD cL hcP hKD hcL
    set L := freeLigand cP KD cL
    obtain ⟨hLpos, hLlt⟩ := freeLigand_pos_and_lt hcP hKD hcL
    have hbal : L + cP * L / (L + KD) = cL := freeLigand_solves_balance hcP hKD hcL
    have hden : 0 < L + KD := by linarith
    have hPL_eq : boundLigand cP KD cL = cP * L / (L + KD) := by
      unfold boundLigand; linarith
    have hPL_pos : 0 < boundLigand cP KD cL := by
      rw [hPL_eq]; positivity
    have hPL_lt_cP : boundLigand cP KD cL < cP := by
      rw [hPL_eq, div_lt_iff₀ hden]; nlinarith
    have hPL_lt_cL : boundLigand cP KD cL < cL := by
      unfold boundLigand; linarith
    have hlow : cL * KD / (KD + cP) < L := by
      set L0 : ℝ := cL * KD / (KD + cP)
      have hL0pos : 0 < L0 := by dsimp only [L0]; positivity
      have hbal0 : totalLigandOfFree cP KD L0 < cL := by
        unfold totalLigandOfFree
        have hlt_frac : cP * L0 / (L0 + KD) < cP * L0 / KD :=
          div_lt_div_of_pos_left (mul_pos hcP hL0pos) hKD (by linarith)
        have hsum_eq : L0 + cP * L0 / KD = cL := by
          dsimp only [L0]
          field_simp [ne_of_gt hKD, ne_of_gt (show 0 < KD + cP by linarith)]
        linarith
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at hbal0; linarith [freeLigand_solves_balance hcP hKD hcL]
      · have := totalLigandOfFree_strictMono (le_of_lt hcP) hKD (le_of_lt hLpos) hlt
        linarith [freeLigand_solves_balance hcP hKD hcL]
    have hhigh : L - (cL - cP) = cP * KD / (L + KD) := by
      have h1 : cP - cP * L / (L + KD) = cP * KD / (L + KD) := by
        field_simp [ne_of_gt hden]; ring
      linarith
    exact ⟨hPL_eq, hPL_pos, hPL_lt_cP, hPL_lt_cL, hlow, hhigh⟩

/-! ### Suite 5: Brichos Langmuir Adsorption, Inhibition & Ligand-Depletion Bounds (`Fig. 2`) -/

/-- **Suite 5 (`Fig. 2c, e`, Brichos Langmuir Adsorption & Ligand-Depletion Audit)**:
    1. Exact complementarity `langmuirOccupancy + activeSiteFraction = 1`, exact identity
       `activeSiteFraction = 1 / (1 + L / K_D)`, strict monotonicity, and half-saturation at `L = K_D`;
    2. Exact sub-stoichiometric coverage theorem: for Hu et al.'s `Abeta42` stoichiometry
       `s = 168 / 24000 = 7 / 1000`, fibril monomer coverage `s * langmuirOccupancy` is strictly
       `< 1%` at EVERY Brichos concentration `L >= 0`;
    3. Exact 90% inhibition threshold `1 - fig2eInhibitionApprox K_D C > 9/10 <-> C > 9 K_D`, showing
       at `K_D = 314 nM` that `2 uM` gives `86.43% < 90%` while `3 uM` gives `90.53% > 90%`;
    4. Exact ligand-depletion inequality `fig2eInhibitionApprox < exactInhibitionRatio` with sharp
       ratio envelope `1 < exactInhibitionRatio / fig2eInhibitionApprox < 1 + c_P / K_D`, proving
       `<7%` distortion in the `3 uM` kinetic assay vs. `>53%` depletion ratio in the `24 uM` MDS assay. -/
theorem solution_brichos_inhibition_depletion_and_langmuir :
    (∀ (KD L : ℝ), 0 < KD → 0 ≤ L →
      langmuirOccupancy KD L + activeSiteFraction KD L = 1 ∧
      activeSiteFraction KD L = 1 / (1 + L / KD) ∧
      0 ≤ langmuirOccupancy KD L ∧
      langmuirOccupancy KD L < 1 ∧
      langmuirOccupancy KD KD = (1 : ℝ) / 2 ∧
      activeSiteFraction KD KD = (1 : ℝ) / 2) ∧
    (∀ (L : ℝ), 0 ≤ L →
      (witnessHu2026.ab42Stot_nM / witnessHu2026.ab42FibrilConc_nM) *
        langmuirOccupancy witnessHu2026.ab42KD_nM L < (1 : ℝ) / 100) ∧
    (∀ (KD C : ℝ), 0 < KD → 0 < C →
      (1 - fig2eInhibitionApprox KD C > (9 : ℝ) / 10 ↔ C > 9 * KD)) ∧
    (1 - fig2eInhibitionApprox witnessHu2026.ab42KD_nM 2000 < (9 : ℝ) / 10 ∧
      (9 : ℝ) / 10 < 1 - fig2eInhibitionApprox witnessHu2026.ab42KD_nM 3000) ∧
    (∀ (cP KD C : ℝ), 0 < cP → 0 < KD → 0 < C →
      fig2eInhibitionApprox KD C < exactInhibitionRatio cP KD C ∧
      exactInhibitionRatio cP KD C / fig2eInhibitionApprox KD C =
        (KD + C) / (KD + freeLigand cP KD C) ∧
      1 < exactInhibitionRatio cP KD C / fig2eInhibitionApprox KD C ∧
      exactInhibitionRatio cP KD C / fig2eInhibitionApprox KD C < 1 + cP / KD) ∧
    ((witnessHu2026.ab42Stot_nM / witnessHu2026.ab42FibrilConc_nM) *
        witnessHu2026.ab42KineticMonomer_nM / witnessHu2026.ab42KD_nM < (7 : ℝ) / 100 ∧
      (1 : ℝ) / 2 < witnessHu2026.ab42Stot_nM / witnessHu2026.ab42KD_nM) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Complementarity & half-saturation
    intro KD L hKD hL
    have hden : 0 < KD + L := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold langmuirOccupancy activeSiteFraction
      field_simp [ne_of_gt hden]; ring
    · unfold activeSiteFraction
      field_simp [ne_of_gt hKD, ne_of_gt hden]
    · unfold langmuirOccupancy; positivity
    · unfold langmuirOccupancy; rw [div_lt_one hden]; linarith
    · unfold langmuirOccupancy; field_simp [ne_of_gt hKD]; ring
    · unfold activeSiteFraction; field_simp [ne_of_gt hKD]; ring
  · -- 2. Sub-stoichiometric <1% fibril coverage for all L >= 0
    intro L hL
    unfold langmuirOccupancy witnessHu2026
    have hocc : L / (314 + L) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hs : (168 : ℝ) / 24000 = (7 : ℝ) / 1000 := by norm_num
    rw [hs]
    nlinarith
  · -- 3. Exact 90% inhibition threshold C > 9 K_D
    intro KD C hKD hC
    unfold fig2eInhibitionApprox
    have hden : 0 < 1 + C / KD := by
      have : 0 < C / KD := div_pos hC hKD; linarith
    have hrew : 1 - 1 / (1 + C / KD) = C / (KD + C) := by
      field_simp [ne_of_gt hKD, ne_of_gt hden]; ring
    rw [hrew, gt_iff_lt, lt_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  · -- 4. Fig. 2e 2 uM vs 3 uM threshold audit
    unfold fig2eInhibitionApprox witnessHu2026
    constructor <;> norm_num
  · -- 5. Exact ligand-depletion inequality & ratio bound
    intro cP KD C hcP hKD hC
    set L := freeLigand cP KD C
    obtain ⟨hLpos, hLlt⟩ := freeLigand_pos_and_lt hcP hKD hC
    have hbal : L + cP * L / (L + KD) = C := freeLigand_solves_balance hcP hKD hC
    have hdL : 0 < KD + L := by linarith
    have hdC : 0 < KD + C := by linarith
    have hfig_eq : fig2eInhibitionApprox KD C = KD / (KD + C) := by
      unfold fig2eInhibitionApprox
      field_simp [ne_of_gt hKD, ne_of_gt hdC]
    have hexact_eq : exactInhibitionRatio cP KD C = KD / (KD + L) := rfl
    have hlt_ratio : fig2eInhibitionApprox KD C < exactInhibitionRatio cP KD C := by
      rw [hfig_eq, hexact_eq]
      exact div_lt_div_of_pos_left hKD hdL (by linarith)
    have hquot : exactInhibitionRatio cP KD C / fig2eInhibitionApprox KD C = (KD + C) / (KD + L) := by
      rw [hfig_eq, hexact_eq]
      field_simp [ne_of_gt hKD, ne_of_gt hdL, ne_of_gt hdC]
    have hgt1 : 1 < (KD + C) / (KD + L) := by
      rw [one_lt_div hdL]; linarith
    have hup : (KD + C) / (KD + L) < 1 + cP / KD := by
      have hC_sub : C - L = cP * L / (L + KD) := by linarith
      have hdiff : (KD + C) / (KD + L) = 1 + (C - L) / (KD + L) := by
        field_simp [ne_of_gt hdL]; ring
      rw [hdiff, hC_sub]
      have hstep : cP * L / (L + KD) / (KD + L) < cP / KD := by
        have hdL' : 0 < L + KD := by linarith
        have hrew : cP * L / (L + KD) / (KD + L) = cP * (L / (KD + L) ^ 2) := by
          field_simp [ne_of_gt hdL, ne_of_gt hdL']; ring
        rw [hrew]
        have hL_bound : L / (KD + L) ^ 2 < 1 / KD := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hdL) hKD]
          nlinarith
        have hmul := mul_lt_mul_of_pos_left hL_bound hcP
        rw [mul_one_div] at hmul
        exact hmul
      linarith
    exact ⟨hlt_ratio, hquot, by rw [hquot]; exact hgt1, by rw [hquot]; exact hup⟩
  · -- 6. Concrete 3 uM kinetic vs 24 uM MDS depletion ratios
    unfold witnessHu2026
    constructor <;> norm_num

/-! ### Suite 6: Boltzmann Defect Thermodynamics & Verbatim Erratum 2 (Sign Inversion) -/

/-- **Suite 6 (Boltzmann Defect Thermodynamics & Verbatim Published Erratum 2)**:
    1. Exact equivalence `-R T ln(p_eq) = Delta G_def <-> p_eq = exp(-Delta G_def / (R T))` and
       exact stoichiometry-plane fraction bijection `s_eq = n_def p_eq / x`;
    2. **Verbatim Erratum 2 (Sign Inversion Theorem)**: For EVERY `R > 0, T > 0` and rare defect
       fraction `0 < p_eq < 1`, `-R T ln(p_eq) > 0` STRICTLY; conversely, any negative printed
       `Delta G_def < 0` forces `p_eq = exp(-Delta G_def / (R T)) > 1` (impossible for a fraction
       of fibril planes);
    3. Strict monotonicity of defect penalty in `p_eq` (rarer defects -> higher penalty) and of
       equilibrium defect fraction in temperature `T` (for `Delta G_def > 0`);
    4. Exact quantitative bounds at Hu et al.'s `T = 45 C = 318.15 K` and `s_eq = 1/834`:
       `boltzmannDefectPenalty(4/834) in (14.1, 14.3)` kJ/mol (exact `+14.13`),
       `boltzmannDefectPenalty(1/834) in (17.6, 17.9)` kJ/mol (exact `+17.79`) — opposite in sign
       to verbatim `-14.1 to -17.8 kJ/mol`, and plugging `-14.1 kJ/mol` yields `p_eq > 200 >> 1`. -/
theorem solution_boltzmann_defect_thermodynamics_and_erratum2 :
    (∀ (R T peq dG : ℝ), 0 < R → 0 < T → 0 < peq →
      (boltzmannDefectPenalty R T peq = dG ↔ peq = boltzmannPlaneFrac R T dG)) ∧
    (∀ (ndef x seq : ℝ), 0 < ndef → 0 < x →
      defectStoich ndef x (defectPlaneFrac ndef x seq) = seq ∧
      (0 < seq → seq < ndef / x →
        0 < defectPlaneFrac ndef x seq ∧ defectPlaneFrac ndef x seq < 1)) ∧
    (∀ (R T peq : ℝ), 0 < R → 0 < T → 0 < peq → peq < 1 →
      0 < boltzmannDefectPenalty R T peq) ∧
    (∀ (R T dG : ℝ), 0 < R → 0 < T → dG < 0 →
      1 < boltzmannPlaneFrac R T dG) ∧
    (∀ (R T p1 p2 T1 T2 dG : ℝ),
      0 < R → 0 < T → 0 < p1 → p1 < p2 → 0 < T1 → T1 < T2 → 0 < dG →
      boltzmannDefectPenalty R T p2 < boltzmannDefectPenalty R T p1 ∧
      boltzmannPlaneFrac R T1 dG < boltzmannPlaneFrac R T2 dG) ∧
    ((141 : ℝ) / 10 < boltzmannDefectPenalty witnessHu2026.gasConst_kJ_molK witnessHu2026.temp45_K
        (defectPlaneFrac 1 4 witnessHu2026.ab40AnnealedStoich) ∧
      boltzmannDefectPenalty witnessHu2026.gasConst_kJ_molK witnessHu2026.temp45_K
        (defectPlaneFrac 1 4 witnessHu2026.ab40AnnealedStoich) < (143 : ℝ) / 10 ∧
      (176 : ℝ) / 10 < boltzmannDefectPenalty witnessHu2026.gasConst_kJ_molK witnessHu2026.temp45_K
        (defectPlaneFrac 2 2 witnessHu2026.ab40AnnealedStoich) ∧
      boltzmannDefectPenalty witnessHu2026.gasConst_kJ_molK witnessHu2026.temp45_K
        (defectPlaneFrac 2 2 witnessHu2026.ab40AnnealedStoich) < (179 : ℝ) / 10 ∧
      200 < boltzmannPlaneFrac witnessHu2026.gasConst_kJ_molK witnessHu2026.temp45_K
        witnessHu2026.dGdefPrintedLow_kJ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Exact inverse equivalence
    intro R T peq dG hR hT hpeq
    have hRT : 0 < R * T := mul_pos hR hT
    unfold boltzmannDefectPenalty boltzmannPlaneFrac
    constructor
    · intro h
      have hlog : Real.log peq = -(dG / (R * T)) := by
        field_simp [ne_of_gt hRT]
        linarith
      rw [← Real.exp_log hpeq, hlog]
    · intro h
      rw [h, Real.log_exp]
      field_simp [ne_of_gt hRT]
  · -- 2. Stoichiometry-plane fraction bijection
    intro ndef x seq hndef hx
    refine ⟨?_, ?_⟩
    · unfold defectStoich defectPlaneFrac
      field_simp [ne_of_gt hndef, ne_of_gt hx]
    · intro hseq0 hseq1
      unfold defectPlaneFrac
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hndef]
      have := (lt_div_iff₀ hx).mp hseq1
      linarith
  · -- 3. Strict positivity of -RT ln(p_eq) for 0 < p_eq < 1 (Erratum 2)
    intro R T peq hR hT hpeq0 hpeq1
    unfold boltzmannDefectPenalty
    have hlog : Real.log peq < 0 := Real.log_neg hpeq0 hpeq1
    have hRT : 0 < R * T := mul_pos hR hT
    nlinarith
  · -- 4. Negative dG forces p_eq > 1 (Erratum 2)
    intro R T dG hR hT hdG
    unfold boltzmannPlaneFrac
    rw [Real.one_lt_exp_iff]
    have hRT : 0 < R * T := mul_pos hR hT
    have hneg : dG / (R * T) < 0 := div_neg_of_neg_of_pos hdG hRT
    linarith
  · -- 5. Monotonicity in p_eq and T
    intro R T p1 p2 T1 T2 dG hR hT hp1 hp12 hT1 hT12 hdG
    constructor
    · unfold boltzmannDefectPenalty
      have hlog : Real.log p1 < Real.log p2 := Real.log_lt_log hp1 hp12
      have hRT : 0 < R * T := mul_pos hR hT
      nlinarith
    · unfold boltzmannPlaneFrac
      apply Real.exp_lt_exp.mpr
      have hdiv : dG / (R * T2) < dG / (R * T1) :=
        div_lt_div_of_pos_left hdG (mul_pos hR hT1) (mul_lt_mul_of_pos_left hT12 hR)
      linarith
  · -- 6. Exact numerical bounds at Hu et al. (2026) T = 45 C, s_eq = 1/834
    unfold boltzmannDefectPenalty boltzmannPlaneFrac defectPlaneFrac witnessHu2026
    set R : ℝ := (8314462618 : ℝ) / 1000000000000
    set T : ℝ := (31815 : ℝ) / 100
    have hRT_pos : 0 < R * T := by dsimp only [R, T]; norm_num
    -- Helper: log (1 / y) = -log y, so -(R * T * log (1 / y)) = R * T * log y
    have hlog4_lo : (16 : ℝ) / 3 < Real.log ((834 : ℝ) / 4) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hpow : (Real.exp ((16 : ℝ) / 3)) ^ (3 : ℕ) < ((834 : ℝ) / 4) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h16 : (3 : ℕ) * ((16 : ℝ) / 3) = (16 : ℕ) := by norm_num
        rw [h16]
        calc
          Real.exp ((16 : ℕ) : ℝ) < ((271829 : ℝ) / 100000) ^ (16 : ℕ) :=
            exp_nat_lt_short 16 (by omega)
          _ < ((834 : ℝ) / 4) ^ (3 : ℕ) := by norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
    have hlog4_hi : Real.log ((834 : ℝ) / 4) < (27 : ℝ) / 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : ((834 : ℝ) / 4) ^ (5 : ℕ) < (Real.exp ((27 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h27 : (5 : ℕ) * ((27 : ℝ) / 5) = (27 : ℕ) := by norm_num
        rw [h27]
        calc
          ((834 : ℝ) / 4) ^ (5 : ℕ) < ((271828 : ℝ) / 100000) ^ (27 : ℕ) := by norm_num
          _ < Real.exp ((27 : ℕ) : ℝ) := exp_nat_gt_short 27 (by omega)
      exact lt_of_pow_lt_pow_left₀ 5 (le_of_lt (Real.exp_pos _)) hpow
    have hlog1_lo : (20 : ℝ) / 3 < Real.log (834 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hpow : (Real.exp ((20 : ℝ) / 3)) ^ (3 : ℕ) < (834 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h20 : (3 : ℕ) * ((20 : ℝ) / 3) = (20 : ℕ) := by norm_num
        rw [h20]
        calc
          Real.exp ((20 : ℕ) : ℝ) < ((271829 : ℝ) / 100000) ^ (20 : ℕ) :=
            exp_nat_lt_short 20 (by omega)
          _ < (834 : ℝ) ^ (3 : ℕ) := by norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
    have hlog1_hi : Real.log (834 : ℝ) < (27 : ℝ) / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : (834 : ℝ) ^ (4 : ℕ) < (Real.exp ((27 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]
        have h27 : (4 : ℕ) * ((27 : ℝ) / 4) = (27 : ℕ) := by norm_num
        rw [h27]
        calc
          (834 : ℝ) ^ (4 : ℕ) < ((271828 : ℝ) / 100000) ^ (27 : ℕ) := by norm_num
          _ < Real.exp ((27 : ℕ) : ℝ) := exp_nat_gt_short 27 (by omega)
      exact lt_of_pow_lt_pow_left₀ 4 (le_of_lt (Real.exp_pos _)) hpow
    have hp4_eq : (4 : ℝ) * ((1 : ℝ) / 834) / 1 = ((834 : ℝ) / 4)⁻¹ := by norm_num
    have hp1_eq : (2 : ℝ) * ((1 : ℝ) / 834) / 2 = (834 : ℝ)⁻¹ := by norm_num
    rw [hp4_eq, hp1_eq, Real.log_inv, Real.log_inv]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hmul : (141 : ℝ) / 10 < R * T * ((16 : ℝ) / 3) := by dsimp only [R, T]; norm_num
      nlinarith
    · have hmul : R * T * ((27 : ℝ) / 5) < (143 : ℝ) / 10 := by dsimp only [R, T]; norm_num
      nlinarith
    · have hmul : (176 : ℝ) / 10 < R * T * ((20 : ℝ) / 3) := by dsimp only [R, T]; norm_num
      nlinarith
    · have hmul : R * T * ((27 : ℝ) / 4) < (179 : ℝ) / 10 := by dsimp only [R, T]; norm_num
      nlinarith
    · -- 200 < exp(14.1 / (R * T))
      have harg_gt : (53 : ℝ) / 10 < -(-(141 : ℝ) / 10 / (R * T)) := by
        dsimp only [R, T]; norm_num
      have hexp5 : ((271828 : ℝ) / 100000) ^ (5 : ℕ) < Real.exp ((5 : ℕ) : ℝ) :=
        exp_nat_gt_short 5 (by omega)
      have hexp03 : (1 : ℝ) + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2 + ((3 : ℝ) / 10) ^ 3 / 6 ≤
          Real.exp ((3 : ℝ) / 10) := by
        have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (3 : ℝ) / 10 by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hexp53 : (200 : ℝ) < Real.exp ((53 : ℝ) / 10) := by
        have hsplit : (53 : ℝ) / 10 = ((5 : ℕ) : ℝ) + (3 : ℝ) / 10 := by norm_num
        rw [hsplit, Real.exp_add]
        have hnum : (200 : ℝ) < ((271828 : ℝ) / 100000) ^ (5 : ℕ) *
            ((1 : ℝ) + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2 + ((3 : ℝ) / 10) ^ 3 / 6) := by
          norm_num
        have hprod : ((271828 : ℝ) / 100000) ^ (5 : ℕ) *
            ((1 : ℝ) + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2 + ((3 : ℝ) / 10) ^ 3 / 6) <
            Real.exp ((5 : ℕ) : ℝ) * Real.exp ((3 : ℝ) / 10) := by
          calc
            ((271828 : ℝ) / 100000) ^ (5 : ℕ) *
                ((1 : ℝ) + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2 + ((3 : ℝ) / 10) ^ 3 / 6)
              < Real.exp ((5 : ℕ) : ℝ) *
                ((1 : ℝ) + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2 + ((3 : ℝ) / 10) ^ 3 / 6) :=
                mul_lt_mul_of_pos_right hexp5 (by norm_num)
            _ ≤ Real.exp ((5 : ℕ) : ℝ) * Real.exp ((3 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_left hexp03 (le_of_lt (Real.exp_pos _))
        linarith
      exact lt_trans hexp53 (Real.exp_lt_exp.mpr harg_gt)

/-! ### Suite 7: Published Experimental Witnesses & Verbatim Errata 3, 4, 5 (`Figs. 2, 5`, `Methods`) -/

/-- **Suite 7 (Published Experimental Witnesses & Verbatim Errata 3, 4, 5)**:
    1. `Abeta42` stoichiometry & plane-density witness (`24000/168 = 1000/7 in (142.8, 143)`,
       `1000/(7*4) = 250/7 in (35.7, 36)`) and half-time scaling (`6.5^3 = 274.625 > 250`,
       `6.5^2 = 42.25 > 20`);
    2. `Abeta40` stoichiometry reduction (`(1/99 - 1/834)/(1/99) = 245/278 in (0.88, 0.89)`),
       annealing fold ratio `834/99 = 278/33 in (8, 9)`, kinetic fit reduction `1 - 0.08 = 0.92`
       (`1 / 0.08 = 12.5`), and cube-root defect dominance `10^3 / 12.5 = 80 > 50`;
    3. **Verbatim Erratum 3 (Fig. 5a-b Caption Stoichiometry Swap)**: swapping `s = 1/99` and
       `s = 1/834` turns the `+88.13%` reduction into a `-742.4%` (`-245/33 < -7`) increase and
       strictly reverses the free-Brichos binding curve ordering across all `K_D, M_0, c_L > 0`
       (including both `M_0 = 4500 nM` FCS and `M_0 = 5000 nM` MDS);
    4. **Verbatim Erratum 4 (Methods `r` Definition Inversion)**: interpreting `r` in `M(0) = r M_0`
       as fractional reduction (`0.92`) instead of remaining fraction (`0.08`) inflates initial
       catalytic seed mass by the exact factor `23/2 = 11.5`;
    5. **Verbatim Erratum 5 (`Abeta42` Kinetic Assay Temperature Contradiction)**: `21 C` (Results
       and Fig. 2 caption) vs. `37 C` (Methods) is a `16 K` gap shifting thermal energy `R T` by
       factor `6203 / 5883 > 1054 / 1000` (`>5.4%`). -/
theorem solution_experimental_witnesses_and_errata3_4_5 :
    -- 1. Abeta42 stoichiometry, planes & half-time scaling
    ((1428 : ℝ) / 10 < witnessHu2026.ab42FibrilConc_nM / witnessHu2026.ab42Stot_nM ∧
      witnessHu2026.ab42FibrilConc_nM / witnessHu2026.ab42Stot_nM < 143 ∧
      (357 : ℝ) / 10 < witnessHu2026.ab42FibrilConc_nM /
        (witnessHu2026.ab42Stot_nM * witnessHu2026.ab42MonomersPerPlane) ∧
      witnessHu2026.ab42FibrilConc_nM /
        (witnessHu2026.ab42Stot_nM * witnessHu2026.ab42MonomersPerPlane) < 36 ∧
      250 < witnessHu2026.ab42HalfTimeFold ^ 3 ∧
      20 < witnessHu2026.ab42HalfTimeFold ^ 2) ∧
    -- 2. Abeta40 reduction, kinetic concordance & cube-root dominance
    ((witnessHu2026.ab40ControlStoich - witnessHu2026.ab40AnnealedStoich) /
        witnessHu2026.ab40ControlStoich = (245 : ℝ) / 278 ∧
      (88 : ℝ) / 100 < (witnessHu2026.ab40ControlStoich - witnessHu2026.ab40AnnealedStoich) /
        witnessHu2026.ab40ControlStoich ∧
      (witnessHu2026.ab40ControlStoich - witnessHu2026.ab40AnnealedStoich) /
        witnessHu2026.ab40ControlStoich < (89 : ℝ) / 100 ∧
      1 - witnessHu2026.ab40KineticRemainingR = (92 : ℝ) / 100 ∧
      1 / witnessHu2026.ab40KineticRemainingR = (25 : ℝ) / 2 ∧
      50 < witnessHu2026.ab40HalfTimeFold ^ 3 / (1 / witnessHu2026.ab40KineticRemainingR)) ∧
    -- 3. Verbatim Erratum 3: Fig. 5a-b caption swap & functional binding-curve order reversal
    ((witnessHu2026.ab40Fig5CaptionControlVerbatim - witnessHu2026.ab40Fig5CaptionAnnealedVerbatim) /
        witnessHu2026.ab40Fig5CaptionControlVerbatim = -(245 : ℝ) / 33 ∧
      ∀ (KD M0 cL : ℝ), 0 < KD → 0 < M0 → 0 < cL →
        freeLigand (witnessHu2026.ab40ControlStoich * M0) KD cL <
          freeLigand (witnessHu2026.ab40AnnealedStoich * M0) KD cL ∧
        freeLigand (witnessHu2026.ab40Fig5CaptionAnnealedVerbatim * M0) KD cL <
          freeLigand (witnessHu2026.ab40Fig5CaptionControlVerbatim * M0) KD cL) ∧
    -- 4. Verbatim Erratum 4: Methods r definition inversion (11.5x factor)
    ((1 - witnessHu2026.ab40KineticRemainingR) / witnessHu2026.ab40KineticRemainingR = (23 : ℝ) / 2 ∧
      ∀ (r M0 : ℝ), 0 < r → r < (1 : ℝ) / 2 → 0 < M0 →
        r * M0 < (1 - r) * M0) ∧
    -- 5. Verbatim Erratum 5: Abeta42 21 C vs 37 C thermal contradiction
    (witnessHu2026.ab42TempMethods_K - witnessHu2026.ab42TempResults_K = 16 ∧
      (1054 : ℝ) / 1000 < witnessHu2026.ab42TempMethods_K / witnessHu2026.ab42TempResults_K) := by
  have hmono_cP := solution_ligand_defect_binding_isotherm_and_monotonicity.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Abeta42 numerical witnesses
    unfold witnessHu2026; norm_num
  · -- 2. Abeta40 reduction & kinetic concordance
    unfold witnessHu2026; norm_num
  · -- 3. Verbatim Erratum 3
    refine ⟨by unfold witnessHu2026; norm_num, ?_⟩
    intro KD M0 cL hKD hM0 hcL
    have hlt_s : witnessHu2026.ab40AnnealedStoich * M0 < witnessHu2026.ab40ControlStoich * M0 := by
      unfold witnessHu2026; nlinarith
    have hpos_s : 0 < witnessHu2026.ab40AnnealedStoich * M0 := by
      unfold witnessHu2026; positivity
    have htrue := hmono_cP _ _ KD cL hpos_s hlt_s hKD hcL
    have hswap : freeLigand (witnessHu2026.ab40Fig5CaptionAnnealedVerbatim * M0) KD cL <
        freeLigand (witnessHu2026.ab40Fig5CaptionControlVerbatim * M0) KD cL := by
      simpa [witnessHu2026] using htrue
    exact ⟨htrue, hswap⟩
  · -- 4. Verbatim Erratum 4
    refine ⟨by unfold witnessHu2026; norm_num, ?_⟩
    intro r M0 _ hr hM0
    nlinarith
  · -- 5. Verbatim Erratum 5
    unfold witnessHu2026; norm_num

end

end BioProblems.AmyloidDefectSecondaryNucleation
