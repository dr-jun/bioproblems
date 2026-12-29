import BioProblems.Statements.AlzheimerFractionalPINNModel

/-!
# Formal Proofs for the Fractional-Order Alzheimer's Disease PINN Model

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites:
1. Core 5-compartment model equilibria, next-generation matrix `R_0`, exact threshold `R_0 > 1`
   for microglia-free endemic equilibrium, and Table 1 vs Section 3.9 regime evaluations.
2. Boundary quasi-positivity, exact total-mass dissipation and invariant simplex, corrected
   comparison lower bounds, and Schauder/Banach contraction criteria (`Secs. 3.1-3.3`).
3. Controlled DFE Jacobian block-triangular factorization, Routh-Hurwitz stability criterion,
   and sharp linear-feedback stabilization thresholds (`Secs. 3.7, 3.9`).
4. PINN composite loss, Grunwald-Letnikov fractional weight negativity/collapse/partial-sum
   laws, and Tables 3-4 benchmark audit (`Secs. 2, 5, 6`).
5. Complete audit of 6 verbatim published errata verified directly against `PMC12957160.xml`
   (Corrected Version of Record, 2026-03-19) for Mehmood et al. (2026,
   *Frontiers in Neuroinformatics* 20:1748481).
-/

namespace BioProblems.AlzheimerFractionalPINNModel

noncomputable section

open Finset

/-! ### Helper Lemmas -/

private lemma endemicLossDenom_pos (p : ModelParams) (hp : p.Pos) :
    0 < endemicLossDenom p := by
  rcases hp with ⟨_, hrho, _, _, _, hgam, hphi2, _, hdB, hkap, _, hdM, _⟩
  unfold endemicLossDenom
  nlinarith [mul_pos hdB hdM, mul_pos hdB hrho, mul_pos hkap hdM,
    mul_pos hphi2 (mul_pos hkap hrho)]

private lemma glWeight_succ_eq_neg_sigma_div (sigma : ℝ) :
    ∀ n : ℕ, glWeight sigma (n + 1) = (-sigma / ((n : ℝ) + 1)) * glPartialSum sigma n
  | 0 => by
    simp [glWeight, glPartialSum]
  | n + 1 => by
    have ih := glWeight_succ_eq_neg_sigma_div sigma n
    have hsum : glPartialSum sigma (n + 1) = glPartialSum sigma n + glWeight sigma (n + 1) := by
      unfold glPartialSum
      rw [Finset.sum_range_succ]
    rw [hsum, ih]
    have hstep : glWeight sigma (n + 2) =
        glWeight sigma (n + 1) * (((n + 1 : ℕ) : ℝ) - sigma) / (((n + 1 : ℕ) : ℝ) + 1) := rfl
    rw [hstep, ih]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn1, hn2]
    ring

private lemma glPartialSum_succ (sigma : ℝ) (n : ℕ) :
    glPartialSum sigma (n + 1) =
      glPartialSum sigma n * (((n : ℝ) + 1 - sigma) / ((n : ℝ) + 1)) := by
  have hsum : glPartialSum sigma (n + 1) = glPartialSum sigma n + glWeight sigma (n + 1) := by
    unfold glPartialSum
    rw [Finset.sum_range_succ]
  rw [hsum, glWeight_succ_eq_neg_sigma_div]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  ring

private lemma glPartialSum_pos {sigma : ℝ} (hs1 : sigma < 1) :
    ∀ n : ℕ, 0 < glPartialSum sigma n
  | 0 => by
    unfold glPartialSum glWeight
    simp
  | n + 1 => by
    rw [glPartialSum_succ]
    have ih := glPartialSum_pos hs1 n
    have hnum : 0 < (n : ℝ) + 1 - sigma := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hden : 0 < (n : ℝ) + 1 := by positivity
    exact mul_pos ih (div_pos hnum hden)

/-! ### Suite 1: Core Model Equilibria, Next-Generation Matrix & `R_0` Threshold (`Secs. 3.4-3.5`) -/

theorem solution_core_model_equilibria_and_reproduction_number :
    -- (1) Disease-free equilibrium is an exact steady state for all positive parameters
    (∀ p : ModelParams, p.Pos → alzheimerRhs p (dfeState p) = zeroState) ∧
    -- (2) Next-generation matrix characteristic polynomial factors with roots 0 and +- R_0
    (∀ p : ModelParams, p.Pos → ∀ lam : ℝ,
      ngmCharPoly p lam = -lam * (lam ^ 2 - r0Sq p) ∧
      ngmCharPoly p 0 = 0 ∧
      ngmCharPoly p (r0 p) = 0 ∧
      ngmCharPoly p (-(r0 p)) = 0) ∧
    -- (3) Exact microglia-free endemic equilibrium satisfies rhs = 0 and positivity iff R_0 > 1
    (∀ p : ModelParams, p.Pos →
      0 < endemicLossDenom p ∧
      endemicFN p = (dfeState p).fn / r0Sq p ∧
      alzheimerRhs p (endemicFreeState p) = zeroState ∧
      (0 < (endemicFreeState p).infN ↔ 1 < r0 p) ∧
      (0 < (endemicFreeState p).ab ↔ 1 < r0 p) ∧
      (0 < (endemicFreeState p).tm ↔ 1 < r0 p) ∧
      ((endemicFreeState p).fn < (dfeState p).fn ↔ 1 < r0 p)) ∧
    -- (4) Exact Table 1 (sub-threshold) vs Section 3.9 (supercritical) regime evaluations
    ((dfeState table1Params).fn = 50 ∧
      r0Sq table1Params = 3400 / 17163 ∧
      r0 table1Params < 1 ∧
      (endemicFreeState table1Params).infN < 0 ∧
      (dfeState sec39Params).fn = 70000000 / 3 ∧
      r0Sq sec39Params = 4760000000 / 51489 ∧
      304 < r0 sec39Params ∧
      0 < (endemicFreeState sec39Params).infN) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hphi1 : p.phi1 ≠ 0 := ne_of_gt hp.2.2.2.1
    ext
    · simp only [alzheimerRhs, dfeState, zeroState]; field_simp [hphi1]; ring
    · simp [alzheimerRhs, dfeState, zeroState]
    · simp [alzheimerRhs, dfeState, zeroState]
    · simp [alzheimerRhs, dfeState, zeroState]
    · simp [alzheimerRhs, dfeState, zeroState]
  · intro p hp lam
    rcases hp with ⟨hpiN, _, halp, hphi1, _, hgam, hphi2, _, hdB, hkap, _, _, _⟩
    have hr0sq_nonneg : 0 ≤ r0Sq p := by
      unfold r0Sq
      positivity
    have hfact : ∀ x : ℝ, ngmCharPoly p x = -x * (x ^ 2 - r0Sq p) := by
      intro x
      unfold ngmCharPoly r0Sq
      have h1 : p.phi1 ≠ 0 := ne_of_gt hphi1
      have h2 : p.dBeta + p.kappa ≠ 0 := ne_of_gt (add_pos hdB hkap)
      have h3 : p.gamma + p.phi2 ≠ 0 := ne_of_gt (add_pos hgam hphi2)
      field_simp [h1, h2, h3]
    refine ⟨hfact lam, ?_, ?_, ?_⟩
    · rw [hfact 0]; ring
    · rw [hfact (r0 p)]; unfold r0; rw [Real.sq_sqrt hr0sq_nonneg]; ring
    · rw [hfact (-(r0 p))]; unfold r0; rw [neg_sq, Real.sq_sqrt hr0sq_nonneg]; ring
  · intro p hp
    have hden_pos : 0 < endemicLossDenom p := endemicLossDenom_pos p hp
    rcases hp with ⟨hpiN, hrho, halp, hphi1, _, hgam, hphi2, _, hdB, hkap, _, hdM, _⟩
    have h1 : p.phi1 ≠ 0 := ne_of_gt hphi1
    have h2 : p.alpha ≠ 0 := ne_of_gt halp
    have h3 : p.gamma ≠ 0 := ne_of_gt hgam
    have h4 : p.dBeta + p.kappa ≠ 0 := ne_of_gt (add_pos hdB hkap)
    have h5 : p.dMu + p.rho ≠ 0 := ne_of_gt (add_pos hdM hrho)
    have h6 : p.gamma + p.phi2 ≠ 0 := ne_of_gt (add_pos hgam hphi2)
    have h7 : endemicLossDenom p ≠ 0 := ne_of_gt hden_pos
    have hfn_eq : endemicFN p = (dfeState p).fn / r0Sq p := by
      unfold endemicFN dfeState r0Sq
      have hpiN_ne : p.piN ≠ 0 := ne_of_gt hpiN
      field_simp [h1, h2, h3, h4, h6, hpiN_ne]
    have hrhs : alzheimerRhs p (endemicFreeState p) = zeroState := by
      ext
      · unfold alzheimerRhs endemicFreeState endemicIN
        unfold endemicFN zeroState
        dsimp only
        field_simp [h2, h3, h4, h5, h7]
        unfold endemicLossDenom
        ring
      · unfold alzheimerRhs endemicFreeState endemicFN zeroState
        dsimp only
        field_simp [h2, h3, h4]
        ring
      · unfold alzheimerRhs endemicFreeState zeroState
        dsimp only
        field_simp [h4]
        ring
      · unfold alzheimerRhs endemicFreeState zeroState
        dsimp only
        field_simp [h4, h5]
        ring
      · unfold alzheimerRhs endemicFreeState zeroState
        simp
    have hr0sq_pos : 0 < r0Sq p := by unfold r0Sq; positivity
    have hr0_iff : 1 < r0 p ↔ 1 < r0Sq p := by
      unfold r0
      constructor
      · intro h
        have hsq := mul_lt_mul h (le_of_lt h) zero_lt_one (le_of_lt (lt_trans zero_lt_one h))
        rwa [one_mul, Real.mul_self_sqrt (le_of_lt hr0sq_pos)] at hsq
      · intro h
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (r0Sq p) := Real.sqrt_lt_sqrt zero_le_one h
    have hdiff_eq : p.piN - p.phi1 * endemicFN p = p.piN * (1 - 1 / r0Sq p) := by
      rw [hfn_eq]
      unfold dfeState
      dsimp only
      have hr0ne : r0Sq p ≠ 0 := ne_of_gt hr0sq_pos
      field_simp [h1, hr0ne]
    have hin_iff : 0 < (endemicFreeState p).infN ↔ 1 < r0 p := by
      rw [hr0_iff]
      unfold endemicFreeState endemicIN
      dsimp only
      rw [hdiff_eq]
      have hfac : 0 < (p.dBeta + p.kappa) * (p.dMu + p.rho) * p.piN / endemicLossDenom p := by
        positivity
      have hrew : (p.dBeta + p.kappa) * (p.dMu + p.rho) * (p.piN * (1 - 1 / r0Sq p)) /
          endemicLossDenom p =
          ((p.dBeta + p.kappa) * (p.dMu + p.rho) * p.piN / endemicLossDenom p) *
            (1 - 1 / r0Sq p) := by ring
      rw [hrew, mul_pos_iff_of_pos_left hfac]
      constructor
      · intro h
        have h1lt : 1 / r0Sq p < 1 := by linarith
        rwa [div_lt_one hr0sq_pos] at h1lt
      · intro h
        have h1lt : 1 / r0Sq p < 1 := (div_lt_one hr0sq_pos).mpr h
        linarith
    have hab_iff : 0 < (endemicFreeState p).ab ↔ 1 < r0 p := by
      rw [← hin_iff]
      unfold endemicFreeState
      dsimp only
      have hc : 0 < p.gamma / (p.dBeta + p.kappa) := div_pos hgam (add_pos hdB hkap)
      have hrew : p.gamma * endemicIN p / (p.dBeta + p.kappa) =
          (p.gamma / (p.dBeta + p.kappa)) * endemicIN p := by ring
      rw [hrew, mul_pos_iff_of_pos_left hc]
    have htm_iff : 0 < (endemicFreeState p).tm ↔ 1 < r0 p := by
      rw [← hin_iff]
      unfold endemicFreeState
      dsimp only
      have hc : 0 < p.kappa * p.gamma / ((p.dBeta + p.kappa) * (p.dMu + p.rho)) := by positivity
      have hrew : p.kappa * p.gamma * endemicIN p / ((p.dBeta + p.kappa) * (p.dMu + p.rho)) =
          (p.kappa * p.gamma / ((p.dBeta + p.kappa) * (p.dMu + p.rho))) * endemicIN p := by ring
      rw [hrew, mul_pos_iff_of_pos_left hc]
    have hfn_lt_iff : (endemicFreeState p).fn < (dfeState p).fn ↔ 1 < r0 p := by
      rw [hr0_iff]
      change endemicFN p < (dfeState p).fn ↔ 1 < r0Sq p
      rw [hfn_eq]
      have hdfe_pos : 0 < (dfeState p).fn := by unfold dfeState; dsimp only; positivity
      constructor
      · intro h
        have h1 := (div_lt_iff₀ hr0sq_pos).mp h
        nlinarith
      · intro h
        exact (div_lt_iff₀ hr0sq_pos).mpr (by nlinarith)
    exact ⟨hden_pos, hfn_eq, hrhs, hin_iff, hab_iff, htm_iff, hfn_lt_iff⟩
  · refine ⟨by unfold dfeState table1Params; norm_num,
      by unfold r0Sq table1Params; norm_num, ?_, ?_,
      by unfold dfeState sec39Params; norm_num,
      by unfold r0Sq sec39Params; norm_num, ?_, ?_⟩
    · unfold r0 r0Sq table1Params
      calc Real.sqrt (8 / 100 * (17 / 100000) * 1 /
              (2 / 100 * (951 / 100 + 25 / 1000) * (17 / 100000 + 19 / 100000)))
          < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    · unfold endemicFreeState endemicIN endemicFN endemicLossDenom table1Params; norm_num
    · unfold r0 r0Sq sec39Params
      have h1 : (304 : ℝ) = Real.sqrt (304 ^ 2) := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 304)]
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · unfold endemicFreeState endemicIN endemicFN endemicLossDenom sec39Params; norm_num

/-! ### Suite 2: Positivity, Exact Total-Mass Dissipation, Invariant Simplex & Contraction (`Secs. 3.1-3.3`) -/

theorem solution_positivity_invariant_region_and_contraction :
    -- (1) Boundary inward-pointing (quasi-positivity) on R_>=0^5
    (∀ p : ModelParams, p.Pos → ∀ s : State5, s.Nonneg →
      (s.fn = 0 → p.piN ≤ (alzheimerRhs p s).fn) ∧
      (s.infN = 0 → 0 ≤ (alzheimerRhs p s).infN) ∧
      (s.ab = 0 → 0 ≤ (alzheimerRhs p s).ab) ∧
      (s.tm = 0 → 0 ≤ (alzheimerRhs p s).tm) ∧
      (s.mp = 0 → (alzheimerRhs p s).mp = 0)) ∧
    -- (2) Exact total-mass dissipation identity (all nonlinear & transfer terms cancel) & invariant simplex
    (∀ p : ModelParams, p.Pos → ∀ s : State5, s.Nonneg →
      (alzheimerRhs p s).totalMass =
        p.piN - (p.phi1 * s.fn + p.phi2 * s.infN + p.dBeta * s.ab + p.dMu * s.tm + p.phi3 * s.mp) ∧
      0 < minClearanceRate p ∧
      (alzheimerRhs p s).totalMass ≤ p.piN - minClearanceRate p * s.totalMass ∧
      (p.piN / minClearanceRate p ≤ s.totalMass → (alzheimerRhs p s).totalMass ≤ 0)) ∧
    -- (3) Exact corrected pointwise comparison lower bounds on R_>=0^5 (with required +gamma and -phi3)
    (∀ p : ModelParams, p.Pos → ∀ s : State5, s.Nonneg → ∀ mAb mMp : ℝ,
      s.ab ≤ mAb → s.mp ≤ mMp →
      -(p.alpha * mAb + p.phi1) * s.fn ≤ (alzheimerRhs p s).fn ∧
      -(p.beta1 * mMp + p.gamma + p.phi2) * s.infN ≤ (alzheimerRhs p s).infN ∧
      -(p.beta2 * mMp + p.dBeta + p.kappa) * s.ab ≤ (alzheimerRhs p s).ab ∧
      -(p.beta3 * mMp + p.dMu + p.rho) * s.tm ≤ (alzheimerRhs p s).tm ∧
      -p.phi3 * s.mp ≤ (alzheimerRhs p s).mp) ∧
    -- (4) Schauder invariant ball closure (`EQ30 (26)`) & necessity of q < 1, plus Table 1 invariant bound
    ((∀ theta0 psim c psi : ℝ, 0 < theta0 → 0 < psim → 0 < c →
        psim * c < 1 →
        (theta0 + psim * c) / (1 - psim * c) ≤ psi →
        theta0 + (psim * psi + psim) * c ≤ psi) ∧
      (∀ theta0 q : ℝ, 0 < theta0 → 1 ≤ q → ∀ psi : ℝ, 0 ≤ psi →
        ¬ (theta0 + q * (psi + 1) ≤ psi)) ∧
      minClearanceRate table1Params = 19 / 100000 ∧
      table1Params.piN / minClearanceRate table1Params = 100000 / 19 ∧
      table1Init.totalMass < table1Params.piN / minClearanceRate table1Params) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp s hs
    rcases hp with ⟨hpiN, hrho, halp, _, _, hgam, _, _, _, hkap, _, _, _⟩
    rcases hs with ⟨hfn, hinf, hab, htm, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; unfold alzheimerRhs; rw [h0]; dsimp only; nlinarith
    · intro h0; unfold alzheimerRhs; rw [h0]; dsimp only; nlinarith [mul_nonneg hfn hab]
    · intro h0; unfold alzheimerRhs; rw [h0]; dsimp only; nlinarith
    · intro h0; unfold alzheimerRhs; rw [h0]; dsimp only; nlinarith
    · intro h0; unfold alzheimerRhs; rw [h0]; dsimp only; ring
  · intro p hp s hs
    rcases hp with ⟨_, _, _, hphi1, _, _, hphi2, _, hdB, _, _, hdM, hphi3⟩
    rcases hs with ⟨hfn, hinf, hab, htm, hmp⟩
    have hid : (alzheimerRhs p s).totalMass =
        p.piN - (p.phi1 * s.fn + p.phi2 * s.infN + p.dBeta * s.ab + p.dMu * s.tm + p.phi3 * s.mp) := by
      unfold State5.totalMass alzheimerRhs
      ring
    have hmu_pos : 0 < minClearanceRate p := by
      unfold minClearanceRate
      exact lt_min hphi1 (lt_min hphi2 (lt_min hdB (lt_min hdM hphi3)))
    have h1 : minClearanceRate p ≤ p.phi1 := min_le_left _ _
    have h2 : minClearanceRate p ≤ p.phi2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : minClearanceRate p ≤ p.dBeta :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h4 : minClearanceRate p ≤ p.dMu :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h5 : minClearanceRate p ≤ p.phi3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hdiss : (alzheimerRhs p s).totalMass ≤ p.piN - minClearanceRate p * s.totalMass := by
      rw [hid]
      unfold State5.totalMass
      nlinarith
    refine ⟨hid, hmu_pos, hdiss, ?_⟩
    intro hge
    have hmul : p.piN ≤ minClearanceRate p * s.totalMass := by
      have := (div_le_iff₀ hmu_pos).mp hge
      linarith
    linarith
  · intro p hp s hs mAb mMp hmAb hmMp
    rcases hp with ⟨hpiN, hrho, halp, _, hb1, hgam, _, hb2, _, hkap, hb3, _, _⟩
    rcases hs with ⟨hfn, hinf, hab, htm, hmp⟩
    unfold alzheimerRhs
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (le_of_lt halp) (mul_nonneg hfn (sub_nonneg.mpr hmAb))]
    · nlinarith [mul_nonneg (le_of_lt halp) (mul_nonneg hfn hab),
        mul_nonneg (le_of_lt hb1) (mul_nonneg hinf (sub_nonneg.mpr hmMp))]
    · nlinarith [mul_nonneg (le_of_lt hb2) (mul_nonneg hab (sub_nonneg.mpr hmMp))]
    · nlinarith [mul_nonneg (le_of_lt hb3) (mul_nonneg htm (sub_nonneg.mpr hmMp))]
    · nlinarith [mul_nonneg (le_of_lt hb1) (mul_nonneg hinf hmp),
        mul_nonneg (le_of_lt hb2) (mul_nonneg hab hmp),
        mul_nonneg (le_of_lt hb3) (mul_nonneg htm hmp)]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro theta0 psim c psi _ _ _ hq hpsi
      have h1mq : 0 < 1 - psim * c := by linarith
      have hmul : theta0 + psim * c ≤ psi * (1 - psim * c) := (div_le_iff₀ h1mq).mp hpsi
      linarith
    · intro theta0 q hth hq psi hpsi hle
      nlinarith
    · unfold minClearanceRate table1Params; norm_num
    · unfold minClearanceRate table1Params; norm_num
    · unfold State5.totalMass table1Init minClearanceRate table1Params; norm_num

/-! ### Suite 3: DFE Jacobian Factorization & Feedback Stabilization Thresholds (`Secs. 3.7, 3.9`) -/

theorem solution_dfe_jacobian_and_feedback_stabilization :
    -- (1) Exact factorization of the 4x4 controlled Jacobian characteristic polynomial (`EQ90`, `EQ77`)
    (∀ p : ModelParams, p.Pos → ∀ w1 w2 w3 w4 lam : ℝ,
      ctrlJacCharPoly p w1 w2 w3 w4 lam =
        (-(p.phi1 + w1) - lam) * (-(p.dMu + p.rho + w4) - lam) *
          (lam ^ 2 - ctrlMiddleTrace p w2 w3 * lam + ctrlMiddleDet p w2 w3)) ∧
    -- (2) Uncontrolled DFE (`w = 0`, `EQ77`): det_M = (gamma+phi2)(d_beta+kappa)(1 - R_0^2)
    (∀ p : ModelParams, p.Pos →
      ctrlMiddleDet p 0 0 = (p.gamma + p.phi2) * (p.dBeta + p.kappa) * (1 - r0Sq p) ∧
      (0 < ctrlMiddleDet p 0 0 ↔ r0Sq p < 1) ∧
      (ctrlMiddleDet p 0 0 < 0 ↔ 1 < r0Sq p)) ∧
    -- (3) Exact Routh-Hurwitz / real-spectrum dichotomy for the controlled 2x2 block (`w2, w3 >= 0`)
    (∀ p : ModelParams, p.Pos → ∀ w2 w3 : ℝ, 0 ≤ w2 → 0 ≤ w3 →
      ctrlMiddleTrace p w2 w3 < 0 ∧
      0 < ctrlMiddleDisc p w2 w3 ∧
      ctrlMiddleEigMinus p w2 w3 < 0 ∧
      (ctrlMiddleEigPlus p w2 w3 < 0 ↔ 0 < ctrlMiddleDet p w2 w3) ∧
      (0 < ctrlMiddleEigPlus p w2 w3 ↔ ctrlMiddleDet p w2 w3 < 0)) ∧
    -- (4) Concrete Table 1 stability vs Section 3.9 sharp feedback threshold (w = 13 fails, w = 14 stabilizes)
    (0 < ctrlMiddleDet table1Params 0 0 ∧
      ctrlMiddleEigPlus table1Params 0 0 < 0 ∧
      ctrlMiddleDet sec39Params 0 0 < 0 ∧
      ctrlMiddleDet sec39Params 13 13 < 0 ∧
      0 < ctrlMiddleEigPlus sec39Params 13 13 ∧
      0 < ctrlMiddleDet sec39Params 14 14 ∧
      ctrlMiddleEigPlus sec39Params 14 14 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ w1 w2 w3 w4 lam
    unfold ctrlJacCharPoly ctrlMiddleTrace ctrlMiddleDet
    ring
  · intro p hp
    rcases hp with ⟨_, _, _, hphi1, _, hgam, hphi2, _, hdB, hkap, _, _, _⟩
    have hfac_pos : 0 < (p.gamma + p.phi2) * (p.dBeta + p.kappa) := by positivity
    have hdet : ctrlMiddleDet p 0 0 = (p.gamma + p.phi2) * (p.dBeta + p.kappa) * (1 - r0Sq p) := by
      unfold ctrlMiddleDet r0Sq
      have h1 : p.phi1 ≠ 0 := ne_of_gt hphi1
      have h2 : p.dBeta + p.kappa ≠ 0 := ne_of_gt (add_pos hdB hkap)
      have h3 : p.gamma + p.phi2 ≠ 0 := ne_of_gt (add_pos hgam hphi2)
      field_simp [h1, h2, h3]
      ring
    refine ⟨hdet, ?_, ?_⟩
    · rw [hdet, mul_pos_iff_of_pos_left hfac_pos]; constructor <;> intro h <;> linarith
    · rw [hdet, mul_neg_iff]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
      · intro h; left; exact ⟨hfac_pos, by linarith⟩
  · intro p hp w2 w3 hw2 hw3
    rcases hp with ⟨hpiN, _, halp, hphi1, _, hgam, hphi2, _, hdB, hkap, _, _, _⟩
    have htr_neg : ctrlMiddleTrace p w2 w3 < 0 := by
      unfold ctrlMiddleTrace; linarith
    have hdisc_pos : 0 < ctrlMiddleDisc p w2 w3 := by
      unfold ctrlMiddleDisc ctrlMiddleTrace ctrlMiddleDet
      have hbc : 0 < p.alpha * p.gamma * p.piN / p.phi1 := by positivity
      have hid : (-(p.gamma + p.phi2 + w2) - (p.dBeta + p.kappa + w3)) ^ 2 -
          4 * ((p.gamma + p.phi2 + w2) * (p.dBeta + p.kappa + w3) -
            p.alpha * p.gamma * p.piN / p.phi1) =
          ((p.gamma + p.phi2 + w2) - (p.dBeta + p.kappa + w3)) ^ 2 +
            4 * (p.alpha * p.gamma * p.piN / p.phi1) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((p.gamma + p.phi2 + w2) - (p.dBeta + p.kappa + w3))]
    have hsqrt_pos : 0 < Real.sqrt (ctrlMiddleDisc p w2 w3) := Real.sqrt_pos.mpr hdisc_pos
    have hminus_neg : ctrlMiddleEigMinus p w2 w3 < 0 := by
      unfold ctrlMiddleEigMinus; linarith
    have hplus_neg_iff : ctrlMiddleEigPlus p w2 w3 < 0 ↔ 0 < ctrlMiddleDet p w2 w3 := by
      unfold ctrlMiddleEigPlus
      have htr_abs : Real.sqrt ((ctrlMiddleTrace p w2 w3) ^ 2) = -(ctrlMiddleTrace p w2 w3) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg htr_neg]
      constructor
      · intro h
        have hlt : Real.sqrt (ctrlMiddleDisc p w2 w3) < -(ctrlMiddleTrace p w2 w3) := by linarith
        have hsq : ctrlMiddleDisc p w2 w3 < (ctrlMiddleTrace p w2 w3) ^ 2 := by
          have := mul_lt_mul hlt (le_of_lt hlt) hsqrt_pos (by linarith)
          rw [Real.mul_self_sqrt (le_of_lt hdisc_pos)] at this
          nlinarith
        unfold ctrlMiddleDisc at hsq; linarith
      · intro hdet
        have hlt : ctrlMiddleDisc p w2 w3 < (ctrlMiddleTrace p w2 w3) ^ 2 := by
          unfold ctrlMiddleDisc; linarith
        have hsqrt_lt : Real.sqrt (ctrlMiddleDisc p w2 w3) < -(ctrlMiddleTrace p w2 w3) := by
          rw [← htr_abs]
          exact Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hlt
        linarith
    have hplus_pos_iff : 0 < ctrlMiddleEigPlus p w2 w3 ↔ ctrlMiddleDet p w2 w3 < 0 := by
      unfold ctrlMiddleEigPlus
      have htr_abs : Real.sqrt ((ctrlMiddleTrace p w2 w3) ^ 2) = -(ctrlMiddleTrace p w2 w3) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg htr_neg]
      constructor
      · intro h
        have hgt : -(ctrlMiddleTrace p w2 w3) < Real.sqrt (ctrlMiddleDisc p w2 w3) := by linarith
        have hsq : (ctrlMiddleTrace p w2 w3) ^ 2 < ctrlMiddleDisc p w2 w3 := by
          have := mul_lt_mul hgt (le_of_lt hgt) (by linarith) (le_of_lt hsqrt_pos)
          rw [Real.mul_self_sqrt (le_of_lt hdisc_pos)] at this
          nlinarith
        unfold ctrlMiddleDisc at hsq; linarith
      · intro hdet
        have hgt : (ctrlMiddleTrace p w2 w3) ^ 2 < ctrlMiddleDisc p w2 w3 := by
          unfold ctrlMiddleDisc; linarith
        have hsqrt_gt : -(ctrlMiddleTrace p w2 w3) < Real.sqrt (ctrlMiddleDisc p w2 w3) := by
          rw [← htr_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
        linarith
    exact ⟨htr_neg, hdisc_pos, hminus_neg, hplus_neg_iff, hplus_pos_iff⟩
  · have h_t1_det : 0 < ctrlMiddleDet table1Params 0 0 := by
      unfold ctrlMiddleDet table1Params; norm_num
    have h_s39_det0 : ctrlMiddleDet sec39Params 0 0 < 0 := by
      unfold ctrlMiddleDet sec39Params; norm_num
    have h_s39_det13 : ctrlMiddleDet sec39Params 13 13 < 0 := by
      unfold ctrlMiddleDet sec39Params; norm_num
    have h_s39_det14 : 0 < ctrlMiddleDet sec39Params 14 14 := by
      unfold ctrlMiddleDet sec39Params; norm_num
    have h_t1_eig : ctrlMiddleEigPlus table1Params 0 0 < 0 := by
      have htr : ctrlMiddleTrace table1Params 0 0 = -953536 / 100000 := by
        unfold ctrlMiddleTrace table1Params; norm_num
      have hdisc : ctrlMiddleDisc table1Params 0 0 =
          (-953536 / 100000) ^ 2 - 4 * ctrlMiddleDet table1Params 0 0 := by
        unfold ctrlMiddleDisc; rw [htr]
      unfold ctrlMiddleEigPlus
      rw [htr, hdisc]
      have hdet_eq : ctrlMiddleDet table1Params 0 0 = 27526 / 10000000 := by
        unfold ctrlMiddleDet table1Params; norm_num
      rw [hdet_eq]
      have hlt : Real.sqrt ((-953536 / 100000) ^ 2 - 4 * (27526 / 10000000)) < 953536 / 100000 := by
        rw [show (953536 / 100000 : ℝ) = Real.sqrt ((953536 / 100000) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have h_s39_eig13 : 0 < ctrlMiddleEigPlus sec39Params 13 13 := by
      have htr : ctrlMiddleTrace sec39Params 13 13 = -3553536 / 100000 := by
        unfold ctrlMiddleTrace sec39Params; norm_num
      have hdet_eq : ctrlMiddleDet sec39Params 13 13 = -731106622 / 30000000 := by
        unfold ctrlMiddleDet sec39Params; norm_num
      unfold ctrlMiddleEigPlus ctrlMiddleDisc
      rw [htr, hdet_eq]
      have hgt : (3553536 / 100000 : ℝ) <
          Real.sqrt ((-3553536 / 100000) ^ 2 - 4 * (-731106622 / 30000000)) := by
        rw [show (3553536 / 100000 : ℝ) = Real.sqrt ((3553536 / 100000) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have h_s39_eig14 : ctrlMiddleEigPlus sec39Params 14 14 < 0 := by
      have htr : ctrlMiddleTrace sec39Params 14 14 = -3753536 / 100000 := by
        unfold ctrlMiddleTrace sec39Params; norm_num
      have hdet_eq : ctrlMiddleDet sec39Params 14 14 = 364954178 / 30000000 := by
        unfold ctrlMiddleDet sec39Params; norm_num
      unfold ctrlMiddleEigPlus ctrlMiddleDisc
      rw [htr, hdet_eq]
      have hlt : Real.sqrt ((-3753536 / 100000) ^ 2 - 4 * (364954178 / 30000000)) <
          3753536 / 100000 := by
        rw [show (3753536 / 100000 : ℝ) = Real.sqrt ((3753536 / 100000) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact ⟨h_t1_det, h_t1_eig, h_s39_det0, h_s39_det13, h_s39_eig13, h_s39_det14, h_s39_eig14⟩

/-! ### Suite 4: PINN Composite Loss, Grunwald-Letnikov Weights & Tables 3-4 Audit (`Secs. 2, 5, 6`) -/

theorem solution_pinn_loss_gl_weights_and_tables_audit :
    -- (1) PINN composite loss nonnegativity, exact-zero characterization, and weight monotonicity
    (∀ {Nd Nc : ℕ} (lamPhys : ℝ) (uPred uObs : Fin Nd → ℝ) (res : Fin Nc → ℝ),
      0 < Nd → 0 < Nc → 0 < lamPhys →
      0 ≤ pinnDataLoss uPred uObs ∧
      0 ≤ pinnPhysLoss res ∧
      0 ≤ pinnTotalLoss lamPhys uPred uObs res ∧
      (pinnTotalLoss lamPhys uPred uObs res = 0 ↔
        (∀ i : Fin Nd, uPred i = uObs i) ∧ (∀ j : Fin Nc, res j = 0))) ∧
    -- (2) Grunwald-Letnikov weights: first 3 values, strict memory-tail negativity, integer-order collapse
    ((∀ sigma : ℝ,
        glWeight sigma 0 = 1 ∧
        glWeight sigma 1 = -sigma ∧
        glWeight sigma 2 = sigma * (sigma - 1) / 2) ∧
      (∀ sigma : ℝ, 0 < sigma → sigma < 1 → ∀ k : ℕ, glWeight sigma (k + 1) < 0) ∧
      (∀ k : ℕ, glWeight 1 (k + 2) = 0) ∧
      (∀ sigma : ℝ, 0 < sigma → sigma < 1 → ∀ n : ℕ, 0 < glPartialSum sigma n) ∧
      (∀ n : ℕ, glPartialSum 1 (n + 1) = 0) ∧
      (∀ sigma invScale c : ℝ, ∀ n : ℕ,
        glCaputoShiftedApprox sigma invScale (fun _ => c) n = 0)) ∧
    -- (3) Tables 3-4 quantitative benchmark audit (`PMC12957160.xml`)
    ((632 : ℝ) < (table3Data .integerPINN).lossMean / (table3Data .fractionalPINN).lossMean ∧
      (131 : ℝ) < (table4Data .integerPINN).mseFNMean / (table4Data .fractionalPINN).mseFNMean ∧
      (table4Data .fractionalPINN).mseAbMean < (table4Data .integerPINN).mseAbMean ∧
      (table4Data .integerPINN).mseAbMean < (table4Data .baseline).mseAbMean ∧
      (table3Data .fractionalPINN).timeMean - (table3Data .integerPINN).timeMean = 47 / 100 ∧
      (37 : ℝ) / 10 < (table3Data .fractionalPINN).timeMean / (table3Data .baseline).timeMean ∧
      (table4Data .fractionalPINN).mseFNMean / (table4Data .baseline).mseFNMean = 3700 ∧
      (992 : ℝ) < (table3Data .integerPINN).lossMax / (table3Data .integerPINN).lossMin) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Nd Nc lamPhys uPred uObs res hNd hNc hlam
    have hNd_pos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
    have hNc_pos : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr hNc
    have hdata_nn : 0 ≤ pinnDataLoss uPred uObs := by
      unfold pinnDataLoss
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hphys_nn : 0 ≤ pinnPhysLoss res := by
      unfold pinnPhysLoss
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htot_nn : 0 ≤ pinnTotalLoss lamPhys uPred uObs res := by
      unfold pinnTotalLoss
      nlinarith
    refine ⟨hdata_nn, hphys_nn, htot_nn, ?_⟩
    constructor
    · intro hzero
      unfold pinnTotalLoss at hzero
      have hdata0 : pinnDataLoss uPred uObs = 0 := by nlinarith
      have hphys0 : pinnPhysLoss res = 0 := by nlinarith
      unfold pinnDataLoss at hdata0
      unfold pinnPhysLoss at hphys0
      have hs1 : ∑ i : Fin Nd, (uPred i - uObs i) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hdata0 with hinv | hsum
        · exact absurd hinv (ne_of_gt (by positivity))
        · exact hsum
      have hs2 : ∑ j : Fin Nc, (res j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hphys0 with hinv | hsum
        · exact absurd hinv (ne_of_gt (by positivity))
        · exact hsum
      constructor
      · intro i
        have hsq : (uPred i - uObs i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs1 i (Finset.mem_univ i)
        linarith [sq_eq_zero_iff.mp hsq]
      · intro j
        have hsq : (res j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs2 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq
    · rintro ⟨hu, hr⟩
      unfold pinnTotalLoss pinnDataLoss pinnPhysLoss
      have hs1 : ∑ i : Fin Nd, (uPred i - uObs i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hu i, sub_self, zero_pow two_ne_zero]
      have hs2 : ∑ j : Fin Nc, (res j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hr j, zero_pow two_ne_zero]
      rw [hs1, hs2]; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro sigma
      refine ⟨rfl, ?_, ?_⟩
      · simp [glWeight]
      · simp [glWeight]; ring
    · intro sigma hs0 hs1 k
      rw [glWeight_succ_eq_neg_sigma_div]
      have hps : 0 < glPartialSum sigma k := glPartialSum_pos hs1 k
      have hfac : -sigma / ((k : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hs0) (by positivity)
      exact mul_neg_of_neg_of_pos hfac hps
    · intro k
      induction k with
      | zero => unfold glWeight; simp
      | succ k ih =>
        have hstep : glWeight 1 (k + 3) =
            glWeight 1 (k + 2) * (((k + 2 : ℕ) : ℝ) - 1) / (((k + 2 : ℕ) : ℝ) + 1) := rfl
        rw [hstep, ih]; ring
    · intro sigma _ hs1 n
      exact glPartialSum_pos hs1 n
    · intro n
      induction n with
      | zero =>
        unfold glPartialSum
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [glWeight]
      | succ n ih =>
        rw [glPartialSum_succ, ih, zero_mul]
    · intro sigma invScale c n
      unfold glCaputoShiftedApprox
      simp
  · unfold table3Data table4Data
    norm_num

/-! ### Suite 5: Complete Audit of 6 Verbatim Published Errata (`PMC12957160.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Sec 3.9, EQ90 (63) & EQ91 (64)): Controlled Jacobian is UNSTABLE (det < 0, eig4 > 11.3),
    -- and printed EQ91 flips the sign of the positive eigenvalue +11.3265... to -11.3265... while also using
    -- flipped +kappa (-12.485 vs -12.535, trace gap 2*kappa = 0.05)
    (ctrlMiddleTrace sec39Params 2 3 = -363384 / 25000 ∧
      ctrlMiddleDet sec39Params 2 3 = -8767764622 / 30000000 ∧
      ctrlMiddleDet sec39Params 2 3 < 0 ∧
      11308 / 1000 < ctrlMiddleEigPlus sec39Params 2 3 ∧
      eq91Lam3 + eq91Lam4 ≠ ctrlMiddleTrace sec39Params 2 3 ∧
      0 < eq91Lam3 * eq91Lam4 ∧
      eq91Lam3 + (-eq91Lam4) - ctrlMiddleTrace sec39Params 2 3 = 2 * sec39Params.kappa) ∧
    -- Erratum 2 (Sec 3.4, EQ42 (38)): Missing factor rho on Pi_N * d_beta in F_N^* numerator
    (∀ p : ModelParams, ∀ inVal : ℝ,
      eq42ExactNum p inVal - eq42PrintedNum p inVal = p.piN * p.dBeta * (p.rho - 1)) ∧
    (eq42ExactNum table1Params 0 / eq42Denom table1Params 0 = (dfeState table1Params).fn ∧
      eq42PrintedNum table1Params 0 ≠ eq42ExactNum table1Params 0 ∧
      table1Params.piN * table1Params.dBeta = 40 * (table1Params.piN * table1Params.dBeta * table1Params.rho)) ∧
    -- Erratum 3 (Sec 2, EQ9 Def 2.3 & EQ6/EQ94): Wrong kernel exponent (1 - sigma) gives 1/(2-sigma) != 1/sigma
    -- on g = 1, AND raw GL scheme does not annihilate nonzero constants for 0 < sigma < 1
    ((∀ sigma : ℝ, 0 < sigma → sigma < 1 → 1 / (2 - sigma) < 1 ∧ 1 < 1 / sigma) ∧
      (∀ sigma invScale c : ℝ, 0 < sigma → sigma < 1 → 0 < invScale → c ≠ 0 → ∀ n : ℕ,
        glRawApprox sigma invScale (fun _ => c) n ≠ 0)) ∧
    -- Erratum 4 (Sec 3.1-3.2, EQ17-EQ19): Dropping +gamma reverses the I_N lower bound,
    -- and replacing I_N, A_beta, T_mu by suprema gives an UPPER bound (not lower bound) on M_rho
    ((∀ p : ModelParams, p.Pos → ∀ infN mMp : ℝ, 0 < infN → 0 ≤ mMp →
        -(p.beta1 * mMp + p.gamma + p.phi2) * infN < -(p.beta1 * mMp + p.phi2) * infN) ∧
      (∀ p : ModelParams, p.Pos → ∀ mp mIn mAb mTm : ℝ,
        0 < mp → 0 < mIn → 0 ≤ mAb → 0 ≤ mTm →
        (alzheimerRhs p ⟨0, 0, 0, 0, mp⟩).mp <
          (p.beta1 * mIn + p.beta2 * mAb + p.beta3 * mTm - p.phi3) * mp)) ∧
    -- Erratum 5 (Sec 3.8, EQ83-EQ87): Exact algebraic mismatch between EQ83/EQ84 and printed Upsilon_1 - Upsilon_2
    (∀ p : ModelParams, ∀ s star : State5,
      s.fn ≠ 0 → s.infN ≠ 0 → s.ab ≠ 0 → s.tm ≠ 0 → s.mp ≠ 0 →
      lyapEq83Rhs p s star - (lyapUpsilon1 p s star - lyapUpsilon2 p s star) =
        -p.phi2 * (s.infN - star.infN) ^ 2 / s.infN +
          p.beta2 * (star.mp - s.mp) * (s.ab - star.ab) ^ 2 / s.ab) ∧
    -- Erratum 6 (Sec 3.10, EQ92 (65)): Printed 2*ln(1+delta) is strictly smaller than exact ln((1+delta)/(1-delta))
    -- for all delta in (0, 1), creating an upward sensitivity bias (+5.27% at delta = 0.1)
    ((∀ delta : ℝ, 0 < delta → delta < 1 →
        0 < logSensPrintedDenom delta ∧ logSensPrintedDenom delta < logSensExactDenom delta) ∧
      (121 : ℝ) / 100 < 11 / 9 ∧ (11 : ℝ) / 9 - 121 / 100 = 11 / 900) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold ctrlMiddleTrace sec39Params; norm_num,
      by unfold ctrlMiddleDet sec39Params; norm_num,
      by unfold ctrlMiddleDet sec39Params; norm_num, ?_,
      by unfold eq91Lam3 eq91Lam4 ctrlMiddleTrace sec39Params; norm_num,
      by unfold eq91Lam3 eq91Lam4; norm_num,
      by unfold eq91Lam3 eq91Lam4 ctrlMiddleTrace sec39Params; norm_num⟩
    have htr : ctrlMiddleTrace sec39Params 2 3 = -363384 / 25000 := by
      unfold ctrlMiddleTrace sec39Params; norm_num
    have hdet : ctrlMiddleDet sec39Params 2 3 = -8767764622 / 30000000 := by
      unfold ctrlMiddleDet sec39Params; norm_num
    unfold ctrlMiddleEigPlus ctrlMiddleDisc
    rw [htr, hdet]
    have hgt : (3715136 / 100000 : ℝ) <
        Real.sqrt ((-363384 / 25000) ^ 2 - 4 * (-8767764622 / 30000000)) := by
      rw [show (3715136 / 100000 : ℝ) = Real.sqrt ((3715136 / 100000) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · intro p inVal
    unfold eq42ExactNum eq42PrintedNum
    ring
  · unfold eq42ExactNum eq42PrintedNum eq42Denom dfeState table1Params
    norm_num
  · refine ⟨?_, ?_⟩
    · intro sigma hs0 hs1
      constructor
      · exact (div_lt_one (by linarith)).mpr (by linarith)
      · exact (one_lt_div hs0).mpr hs1
    · intro sigma invScale c _ hs1 hinv hc n
      unfold glRawApprox
      have hfactor : ∑ k ∈ Finset.range (n + 1), glWeight sigma k * c =
          glPartialSum sigma n * c := by
        unfold glPartialSum
        rw [Finset.sum_mul]
      rw [hfactor]
      exact mul_ne_zero (ne_of_gt hinv) (mul_ne_zero (ne_of_gt (glPartialSum_pos hs1 n)) hc)
  · refine ⟨?_, ?_⟩
    · intro p hp infN _ hinf _
      have hgam : 0 < p.gamma := hp.2.2.2.2.2.1
      nlinarith
    · intro p hp mp mIn mAb mTm hmp hmIn hmAb hmTm
      rcases hp with ⟨_, _, _, _, hb1, _, _, hb2, _, _, hb3, _, _⟩
      unfold alzheimerRhs
      dsimp only
      nlinarith [mul_pos hb1 hmIn, mul_nonneg (le_of_lt hb2) hmAb, mul_nonneg (le_of_lt hb3) hmTm]
  · intro p s star hfn hinf hab htm hmp
    unfold lyapEq83Rhs lyapUpsilon1 lyapUpsilon2
    field_simp [hfn, hinf, hab, htm, hmp]
    ring
  · refine ⟨?_, by norm_num, by norm_num⟩
    intro delta hd0 hd1
    have h1pd : 0 < 1 + delta := by linarith
    have h1md : 0 < 1 - delta := by linarith
    refine ⟨?_, ?_⟩
    · unfold logSensPrintedDenom
      exact mul_pos two_pos (Real.log_pos (by linarith))
    · unfold logSensPrintedDenom logSensExactDenom
      have hrew : 2 * Real.log (1 + delta) = Real.log ((1 + delta) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [hrew]
      apply Real.log_lt_log (by positivity)
      rw [lt_div_iff₀ h1md]
      nlinarith [sq_pos_of_pos hd0]

end

end BioProblems.AlzheimerFractionalPINNModel
