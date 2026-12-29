import BioProblems.Statements.HomeostaticNeuralChaosDynamics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Chaos in Homeostatically Regulated Neural Systems

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering logistic activation calculus and logit inverse, single-node homeostatic equilibrium
existence and global uniqueness, 3D Jacobian determinant / Hopf bifurcation curve / `theta = 0`
supercritical first Lyapunov coefficient, dual-node and `N`-node synchronous manifold and
eigenmode reductions, and 5 verbatim published errata audited directly against
`CHAOS_MANUSCRIPT.tex` for Nicola, Hellyer, Campbell, and Clopath (2018, *Chaos* 28(8):083104,
arXiv:1801.09997, DOI:10.1063/1.5026489).
-/

namespace BioProblems.HomeostaticNeuralChaosDynamics

noncomputable section

open Finset

/-! ### Helper Lemmas -/

private lemma logistic_pos (a x : ℝ) : 0 < logistic a x := by
  unfold logistic
  have hexp : 0 < Real.exp (-(a * x)) := Real.exp_pos _
  positivity

private lemma logistic_lt_one (a x : ℝ) : logistic a x < 1 := by
  unfold logistic
  have hexp : 0 < Real.exp (-(a * x)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

private lemma logistic_one_sub (a x : ℝ) : 1 - logistic a x = 1 / (1 + Real.exp (a * x)) := by
  unfold logistic
  have h1 : 0 < Real.exp (-(a * x)) := Real.exp_pos _
  have h2 : 0 < Real.exp (a * x) := Real.exp_pos _
  have hprod : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  nlinarith

private lemma logistic_logit (a p : ℝ) (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    logistic a (logit a p) = p := by
  unfold logistic logit
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hne : a ≠ 0 := ne_of_gt ha
  have hmul : -(a * (Real.log (p / (1 - p)) / a)) = Real.log ((1 - p) / p) := by
    have hsimp : a * (Real.log (p / (1 - p)) / a) = Real.log (p / (1 - p)) := by
      field_simp [hne]
    rw [hsimp, ← Real.log_inv, inv_div]
  rw [hmul, Real.exp_log (div_pos h1p hp0)]
  field_simp [ne_of_gt hp0]
  ring

private lemma logit_logistic (a x : ℝ) (ha : 0 < a) :
    logit a (logistic a x) = x := by
  unfold logit
  have hratio : logistic a x / (1 - logistic a x) = Real.exp (a * x) := by
    rw [logistic_one_sub]
    unfold logistic
    have he1 : 0 < Real.exp (-(a * x)) := Real.exp_pos _
    have he2 : 0 < Real.exp (a * x) := Real.exp_pos _
    have hprod : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp
    nlinarith
  rw [hratio, Real.log_exp]
  field_simp [ne_of_gt ha]

private lemma logistic_kappa_lt_half (a theta p : ℝ) (ha : 0 < a) (hth : 0 ≤ theta) (hp : 0 ≤ p) :
    logisticKappa a theta p < 1 / 2 := by
  unfold logisticKappa
  rw [logistic_one_sub]
  set u : ℝ := a * theta * p
  have hu : 0 ≤ u := by positivity
  have hexp_u : 0 < Real.exp u := Real.exp_pos u
  have hstep : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2u : 2 * u ≤ Real.exp u := by
    have hprod : Real.exp 1 * Real.exp (u - 1) = Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * u ≤ Real.exp 1 * u := by nlinarith
      _ ≤ Real.exp 1 * Real.exp (u - 1) :=
          mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos 1))
      _ = Real.exp u := hprod
  have hring : a * (theta * p) = u := by ring
  rw [hring]
  have hdenom : 0 < 1 + Real.exp u := by linarith
  have hlt : 2 * u < 1 + Real.exp u := by linarith
  rw [mul_one_div, div_lt_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ### Suite 1: Logistic Activation Calculus & Logit Inverse (`Section 2`) -/

theorem solution_logistic_activation_and_logit_inverse :
    (∀ a x : ℝ, 0 < logistic a x ∧ logistic a x < 1 ∧ logistic a (-x) = 1 - logistic a x) ∧
    (∀ a x : ℝ, HasDerivAt (logistic a) (logisticDeriv a x) x) ∧
    (∀ a x : ℝ, 0 < a → 0 < logisticDeriv a x) ∧
    (∀ a p : ℝ, 0 < a → 0 < p → p < 1 →
      logistic a (logit a p) = p ∧
      logisticDeriv a (logit a p) = a * p * (1 - p) ∧
      (logit a p < 0 ↔ p < 1 / 2) ∧
      logit a (1 / 2) = 0) ∧
    (∀ a x : ℝ, 0 < a → logit a (logistic a x) = x) ∧
    (∀ a p : ℝ,
      logisticDeriv3At a p - (a * p * (1 - p)) * a ^ 2 * (1 - 2 * p) ^ 2 =
        -(2 * a ^ 3 * (p * (1 - p)) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x
    refine ⟨logistic_pos a x, logistic_lt_one a x, ?_⟩
    rw [logistic_one_sub]
    unfold logistic
    congr 1; ring_nf
  · intro a x
    have hlin : HasDerivAt (fun y : ℝ => -(a * y)) (-a) x := by
      have h1 : HasDerivAt (fun y : ℝ => a * y) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      exact h1.neg
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(a * y))) (Real.exp (-(a * x)) * (-a)) x :=
      hlin.exp
    have hden : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(a * y))) (Real.exp (-(a * x)) * (-a)) x :=
      hexp.const_add 1
    have hne : 1 + Real.exp (-(a * x)) ≠ 0 := by linarith [Real.exp_pos (-(a * x))]
    have hdiv := (hasDerivAt_const x (1 : ℝ)).div hden hne
    have hfun : logistic a = fun y : ℝ => (1 : ℝ) / (1 + Real.exp (-(a * y))) := by
      ext y; rfl
    have hval : (0 * (1 + Real.exp (-(a * x))) - 1 * (Real.exp (-(a * x)) * -a)) /
        (1 + Real.exp (-(a * x))) ^ 2 = logisticDeriv a x := by
      unfold logisticDeriv
      unfold logistic
      field_simp [hne]
      ring
    rw [hfun, ← hval]
    exact hdiv
  · intro a x ha
    unfold logisticDeriv
    have h0 := logistic_pos a x
    have h1 := sub_pos.mpr (logistic_lt_one a x)
    positivity
  · intro a p ha hp0 hp1
    have hll := logistic_logit a p ha hp0 hp1
    refine ⟨hll, ?_, ?_, ?_⟩
    · unfold logisticDeriv
      rw [hll]
    · unfold logit
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      constructor
      · intro h
        have hlog : Real.log (p / (1 - p)) < 0 := by
          by_contra hge
          have hnn : 0 ≤ Real.log (p / (1 - p)) / a := div_nonneg (le_of_not_gt hge) (le_of_lt ha)
          linarith
        have hlt1 : p / (1 - p) < 1 := (Real.log_neg_iff (div_pos hp0 h1p)).mp hlog
        rw [div_lt_one h1p] at hlt1
        linarith
      · intro hp_half
        exact div_neg_of_neg_of_pos
          (Real.log_neg (div_pos hp0 h1p) ((div_lt_one h1p).mpr (by linarith))) ha
    · unfold logit
      have hdiv : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
      rw [hdiv, Real.log_one, zero_div]
  · intro a x ha
    exact logit_logistic a x ha
  · intro a p
    unfold logisticDeriv3At
    ring

/-! ### Suite 2: Single-Node Homeostatic Equilibrium & Global Uniqueness (`Section 3.1`) -/

theorem solution_single_node_equilibrium_and_uniqueness :
    (∀ a theta WE p : ℝ, 0 < a → 0 < p → p < 1 →
      snRhsE a WE p (eqI a theta p) (eqWI a theta WE p) = 0 ∧
      snRhsI a theta p (eqI a theta p) = 0 ∧
      snRhsW p p (eqI a theta p) = 0) ∧
    (∀ a theta WE p E I WI : ℝ, 0 < a → 0 < p → p < 1 →
      snRhsE a WE E I WI = 0 → snRhsI a theta E I = 0 → snRhsW p E I = 0 →
      E = p ∧ I = eqI a theta p ∧ WI = eqWI a theta WE p) ∧
    (∀ a theta WE p : ℝ, 0 < a → 0 < p → p < 1 →
      (0 < eqWI a theta WE p ↔ logit a p < WE * p)) ∧
    (∀ a theta WE p : ℝ, 0 < a → 0 < p → p < 1 / 2 → 0 < WE →
      0 < eqWI a theta WE p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a theta WE p ha hp0 hp1
    unfold snRhsE snRhsI snRhsW eqWI
    have hIpos : 0 < eqI a theta p := logistic_pos a (theta * p)
    have hIne : eqI a theta p ≠ 0 := ne_of_gt hIpos
    refine ⟨?_, ?_, by ring⟩
    · have harg : WE * p - (WE * p - logit a p) / eqI a theta p * eqI a theta p = logit a p := by
        rw [div_mul_cancel₀ _ hIne]
        ring
      rw [harg, logistic_logit a p ha hp0 hp1]
      ring
    · unfold eqI; ring
  · intro a theta WE p E I WI ha _hp0 _hp1 hE hI hW
    unfold snRhsE at hE
    unfold snRhsI at hI
    unfold snRhsW at hW
    have hIeq : I = logistic a (theta * E) := by linarith
    have hIpos : 0 < I := hIeq ▸ logistic_pos a (theta * E)
    have hEp : E = p := by
      rcases mul_eq_zero.mp hW with hI0 | hsub
      · linarith
      · linarith
    subst hEp
    have hIbar : I = eqI a theta E := hIeq
    refine ⟨rfl, hIbar, ?_⟩
    have hlog : logistic a (WE * E - WI * I) = E := by linarith
    have harg : WE * E - WI * I = logit a E := by
      have h := congrArg (logit a) hlog
      rw [logit_logistic a _ ha] at h
      exact h
    unfold eqWI
    rw [← hIbar]
    have hIne : I ≠ 0 := ne_of_gt hIpos
    field_simp [hIne]
    linarith
  · intro a theta WE p _ha _hp0 _hp1
    unfold eqWI eqI
    have hIpos : 0 < logistic a (theta * p) := logistic_pos a (theta * p)
    rw [div_pos_iff_of_pos_right hIpos]
    constructor <;> intro h <;> linarith
  · intro a theta WE p ha hp0 hp_half hWE
    unfold eqWI eqI
    have hIpos : 0 < logistic a (theta * p) := logistic_pos a (theta * p)
    have h1p : 0 < 1 - p := by linarith
    have hlog_neg : logit a p < 0 := by
      unfold logit
      exact div_neg_of_neg_of_pos
        (Real.log_neg (div_pos hp0 h1p) ((div_lt_one h1p).mpr (by linarith))) ha
    have hWEp : 0 < WE * p := mul_pos hWE hp0
    exact div_pos (by linarith) hIpos

/-! ### Suite 3: 3D Jacobian, Hopf Bifurcation Curve & `theta = 0` First Lyapunov Coefficient -/

theorem solution_jacobian_routh_hurwitz_and_hopf_curve :
    (∀ tau1 tau2 WE WIb Ib sE sI theta : ℝ,
      det3 (jacSN tau1 tau2 WE WIb Ib sE sI theta) = -c0SN tau1 tau2 Ib sE) ∧
    (∀ tau1 tau2 Ib sE : ℝ, 0 < tau1 → 0 < tau2 → 0 < Ib → 0 < sE →
      det3 (jacSN tau1 tau2 0 0 Ib sE 0 0) < 0 ∧ 0 < c0SN tau1 tau2 Ib sE) ∧
    (∀ tau1 tau2 WE p phiInvP Ib sE sI theta : ℝ,
      tau1 ≠ 0 → tau2 ≠ 0 → p ≠ 0 → Ib ≠ 0 →
      let WIb := (WE * p - phiInvP) / Ib
      let mu := hopfMu tau1 WE sE
      let F := hopfF tau1 p phiInvP sE
      let kap := hopfKappa p Ib sI theta
      let D := hopfD tau1 tau2 Ib sE
      c1SN tau1 tau2 WE WIb Ib sE sI theta = mu * (1 - kap) + F * kap + D ∧
      c1SN tau1 tau2 WE WIb Ib sE sI theta * c2SN tau1 WE sE - c0SN tau1 tau2 Ib sE =
        (1 - kap) * mu ^ 2 + (1 - kap + F * kap + D) * mu + F * kap) ∧
    (∀ kap F D : ℝ,
      hopfDisc kap F D = (1 - kap - F * kap - D) ^ 2 + 4 * (1 - kap) * D) ∧
    (∀ kap F D : ℝ, kap < 1 → 0 < F → 0 < D →
      0 < hopfDisc kap F D ∧
      (1 - kap) * (hopfMuPlus kap F D) ^ 2 +
        (1 - kap + F * kap + D) * hopfMuPlus kap F D + F * kap = 0 ∧
      (0 < kap → hopfMuPlus kap F D < 0) ∧
      (kap = 0 → hopfMuPlus kap F D = 0)) ∧
    (∀ a theta p : ℝ, 0 < a → 0 ≤ theta → 0 ≤ p →
      logisticKappa a theta p < 1 / 2 ∧ logisticKappa a theta p < 1) ∧
    (∀ a p tau1 tau2 : ℝ, 0 < a → 0 < p → p < 1 → 0 < tau1 → 0 < tau2 →
      firstLyapunovGH a p tau1 tau2 < 0 ∧
      firstLyapunovGH a (1 - p) tau1 tau2 = firstLyapunovGH a p tau1 tau2 ∧
      firstLyapunovKuz a (1 - p) tau1 tau2 = firstLyapunovKuz a p tau1 tau2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau1 tau2 WE WIb Ib sE sI theta
    simp [det3, jacSN, c0SN]
    ring
  · intro tau1 tau2 Ib sE ht1 ht2 hIb hsE
    have hdet : det3 (jacSN tau1 tau2 0 0 Ib sE 0 0) = -c0SN tau1 tau2 Ib sE := by
      simp [det3, jacSN, c0SN]
      ring
    rw [hdet]
    unfold c0SN
    have hpos : 0 < Ib ^ 2 * sE / (tau1 * tau2) := by positivity
    exact ⟨by linarith, hpos⟩
  · intro tau1 tau2 WE p phiInvP Ib sE sI theta ht1 ht2 hp hIb
    dsimp only
    unfold c1SN c2SN c0SN hopfMu hopfF hopfKappa hopfD
    constructor
    · field_simp [ht1, ht2, hp, hIb]
      ring
    · field_simp [ht1, ht2, hp, hIb]
      ring
  · intro kap F D
    unfold hopfDisc
    ring
  · intro kap F D hkap hF hD
    have h1k : 0 < 1 - kap := sub_pos.mpr hkap
    have hdisc_eq : hopfDisc kap F D = (1 - kap - F * kap - D) ^ 2 + 4 * (1 - kap) * D := by
      unfold hopfDisc; ring
    have hdisc_pos : 0 < hopfDisc kap F D := by
      rw [hdisc_eq]
      have hsq : 0 ≤ (1 - kap - F * kap - D) ^ 2 := sq_nonneg _
      have h4 : 0 < 4 * (1 - kap) * D := by positivity
      linarith
    have hsq_sqrt : Real.sqrt (hopfDisc kap F D) ^ 2 = hopfDisc kap F D :=
      Real.sq_sqrt (le_of_lt hdisc_pos)
    refine ⟨hdisc_pos, ?_, ?_, ?_⟩
    · unfold hopfMuPlus
      have h2ne : 2 * (1 - kap) ≠ 0 := by linarith
      field_simp [h2ne]
      have h1 : (-(1 - kap + F * kap + D) + Real.sqrt (hopfDisc kap F D)) ^ 2 =
          (1 - kap + F * kap + D) ^ 2 -
            2 * (1 - kap + F * kap + D) * Real.sqrt (hopfDisc kap F D) +
            hopfDisc kap F D := by
        nlinarith [hsq_sqrt]
      unfold hopfDisc at h1 ⊢
      nlinarith [hsq_sqrt]
    · intro hkap_pos
      unfold hopfMuPlus
      have hB : 0 < 1 - kap + F * kap + D := by
        have hFk : 0 < F * kap := mul_pos hF hkap_pos
        linarith
      have hlt : hopfDisc kap F D < (1 - kap + F * kap + D) ^ 2 := by
        unfold hopfDisc
        have h4 : 0 < 4 * (1 - kap) * F * kap := by positivity
        linarith
      have hsqrt_lt : Real.sqrt (hopfDisc kap F D) < 1 - kap + F * kap + D := by
        rw [← Real.sqrt_sq (le_of_lt hB)]
        exact Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hlt
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · intro hkap0
      subst hkap0
      unfold hopfMuPlus hopfDisc
      have h1D : 0 ≤ 1 + D := by linarith
      simp only [sub_zero, mul_zero, add_zero, mul_one]
      rw [Real.sqrt_sq h1D]
      ring
  · intro a theta p ha hth hp
    have h := logistic_kappa_lt_half a theta p ha hth hp
    exact ⟨h, by linarith⟩
  · intro a p tau1 tau2 ha hp0 hp1 ht1 ht2
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    refine ⟨?_, ?_, ?_⟩
    · unfold firstLyapunovGH
      have hnum : 0 < a * (tau2 + a * p * (1 - p) * tau1) := by positivity
      have hden : 0 < 8 * tau1 ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) hden
    · unfold firstLyapunovGH
      ring
    · unfold firstLyapunovKuz
      have hprod : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
      rw [hprod]
      ring

/-! ### Suite 4: Dual-Node & `N`-Node Synchronous Manifold and Eigenmode Reductions (`Sections 4-5`) -/

theorem solution_dual_node_and_n_node_synchronous_reduction :
    -- (1) Dual-node exact antisymmetric cubic Routh-Hurwitz stability for all positive parameters
    (∀ tau1 tau2 WE WIb Ib sE sI theta : ℝ,
      0 < tau1 → 0 < tau2 → 0 < WE → 0 < WIb → 0 < Ib → 0 < sE → 0 < sI → 0 < theta →
      0 < c2SN tau1 (-WE) sE ∧
      0 < c1SN tau1 tau2 (-WE) WIb Ib sE sI theta ∧
      0 < c0SN tau1 tau2 Ib sE ∧
      c0SN tau1 tau2 Ib sE <
        c2SN tau1 (-WE) sE * c1SN tau1 tau2 (-WE) WIb Ib sE sI theta) ∧
    -- (2) Dual-node symmetric/antisymmetric block decoupling identity
    (∀ tau1 tau2 WE WIb Ib sE sI theta lam : ℝ,
      charPolySN tau1 tau2 WE WIb Ib sE sI theta lam *
        charPolyQ tau1 tau2 WE WIb Ib sE sI theta lam =
      (charPolyQTilde tau1 tau2 WIb Ib sE sI theta lam -
          lam * (lam + 1) * (WE * sE / tau1)) *
        (charPolyQTilde tau1 tau2 WIb Ib sE sI theta lam +
          lam * (lam + 1) * (WE * sE / tau1))) ∧
    -- (3) Constant-row-sum N-node synchronous invariance & eigenmode cubic reduction
    (∀ (N : ℕ) (a WE E I WI : ℝ) (L : Fin N → Fin N → ℝ),
      (∀ k : Fin N, ∑ j : Fin N, L k j = 1) →
      ∀ k : Fin N,
        netRhsE a WE L (fun _ => E) (fun _ => I) (fun _ => WI) k = snRhsE a WE E I WI) ∧
    (∀ tau1 tau2 WE r WIb Ib sE sI theta lam : ℝ,
      charPolyQTilde tau1 tau2 WIb Ib sE sI theta lam -
          r * (lam * (lam + 1) * (WE * sE / tau1)) =
        charPolySN tau1 tau2 (r * WE) WIb Ib sE sI theta lam) ∧
    -- (4) Mean-field all-to-all (N >= 2) row-sum = 1, synchronous r = 1, transverse r = -1/(N-1)
    (∀ (N : ℕ), 2 ≤ N →
      (∀ k : Fin N, ∑ j : Fin N, meanFieldL N k j = 1) ∧
      (∀ (v : Fin N → ℝ), (∑ j : Fin N, v j = 0) →
        ∀ k : Fin N, ∑ j : Fin N, meanFieldL N k j * v j = -(1 / ((N : ℝ) - 1)) * v k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tau1 tau2 WE WIb Ib sE sI theta ht1 ht2 hWE hWI hIb hsE hsI hth
    unfold c2SN c1SN c0SN
    have hA : 0 < (1 - -WE * sE) / tau1 := by
      have : 0 < 1 - -WE * sE := by nlinarith
      exact div_pos this ht1
    have hB : 0 < WIb * sE * sI * theta / tau1 := by positivity
    have hD : 0 < Ib ^ 2 * sE / (tau1 * tau2) := by positivity
    refine ⟨by linarith, by linarith, hD, ?_⟩
    nlinarith
  · intro tau1 tau2 WE WIb Ib sE sI theta lam
    unfold charPolyQ charPolyQTilde
    unfold charPolySN c2SN c1SN c0SN
    ring
  · intro N a WE E I WI L hrow k
    unfold netRhsE snRhsE
    have hsum : ∑ j : Fin N, L k j * E = E := by
      rw [← Finset.sum_mul, hrow k, one_mul]
    rw [hsum]
  · intro tau1 tau2 WE r WIb Ib sE sI theta lam
    unfold charPolyQTilde
    unfold charPolySN c2SN c1SN c0SN
    ring
  · intro N hN
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hNm1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hNm1
    refine ⟨?_, ?_⟩
    · intro k
      unfold meanFieldL
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hfilt : Finset.univ.filter (fun j : Fin N => ¬k = j) = Finset.univ.erase k := by
        ext j
        simp [eq_comm]
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      field_simp [hNm1_ne]
    · intro v hv k
      unfold meanFieldL
      have hsplit : ∑ j : Fin N, (if k = j then (0 : ℝ) else 1 / ((N : ℝ) - 1)) * v j =
          ∑ j : Fin N, (1 / ((N : ℝ) - 1)) * v j - (1 / ((N : ℝ) - 1)) * v k := by
        have hrew : ∀ j : Fin N, (if k = j then (0 : ℝ) else 1 / ((N : ℝ) - 1)) * v j =
            (1 / ((N : ℝ) - 1)) * v j - (if k = j then (1 / ((N : ℝ) - 1)) * v j else 0) := by
          intro j; split_ifs <;> ring
        simp_rw [hrew]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ k]
        simp
      rw [hsplit, ← Finset.mul_sum, hv, mul_zero, zero_sub, neg_mul]

/-! ### Suite 5: Verbatim Published Errata Audit (`CHAOS_MANUSCRIPT.tex`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Section 2, before Eq. (sn1)): inverted time rescaling t_hat = tau_I * t vs t / tau_I
    (∀ tauE tauI tauW : ℝ, 0 < tauE → 0 < tauI → 0 < tauW → tauI ≠ 1 →
      tauI * (1 / tauI) = 1 ∧ tauE * (1 / tauI) = tauE / tauI ∧ tauW * (1 / tauI) = tauW / tauI ∧
      tauI * tauI ≠ 1 ∧ tauE * tauI ≠ tauE / tauI) ∧
    -- Erratum 2 (Section 3.3, Eq. (con1)): exact 2D fast discriminant has MINUS sign + complex & 2D Hopf witnesses
    ((∀ tau1 WE WI sE sI theta : ℝ, tau1 ≠ 0 →
        discFast2DExact tau1 WE WI sE sI theta =
          (1 - (1 - WE * sE) / tau1) ^ 2 / 4 - (WI * theta * sI * sE) / tau1) ∧
      (let a := (5 : ℝ)
       let p := (1 / 5 : ℝ)
       let th := (1 : ℝ)
       let WE := (5 / 4 : ℝ)
       let WI := eqWI a th WE p
       let sE := a * p * (1 - p)
       let sI := logisticDeriv a (th * p)
       0 < WI ∧ discFast2DExact 1 WE WI sE sI th < 0 ∧
         0 < discFast2DPrinted 1 WE WI sE sI th) ∧
      (let a := (5 : ℝ)
       let E0 := (1 / 10 : ℝ)
       let th := (2 : ℝ)
       let WE := (40 / 9 : ℝ)
       let WI := eqWI a th WE E0
       let sE := a * E0 * (1 - E0)
       let sI := logisticDeriv a (th * E0)
       0 < WI ∧ trFast2D 1 WE sE = 0 ∧ 0 < detFast2D 1 WE WI sE sI th ∧
         discFast2DExact 1 WE WI sE sI th < 0)) ∧
    -- Erratum 3 (Section 3.1): extraneous square in omega_+^2 and broken kappa(theta) < 1 condition
    ((∀ kap F D : ℝ, kap < 1 → 0 < D →
        hopfMuPlus kap F D * (1 - kap) + F * kap + D = hopfOmegaSqExact kap F D ∧
        hopfOmegaSqPrinted kap F D - hopfOmegaSqExact kap F D =
          ((1 - kap - F * kap - D) - (1 - kap - F * kap - D) ^ 2) / 2) ∧
      (hopfOmegaSqPrinted 0 1 2 ≠ hopfOmegaSqExact 0 1 2) ∧
      (let a := (16 : ℝ)
       let p := (1 / 2 : ℝ)
       let th := (1 / 8 : ℝ)
       1 / (p ^ 2 * (1 - logistic a (th * p))) < a ∧ logisticKappa a th p < 1 / 2)) ∧
    -- Erratum 4 (Supplementary S1): printed l_1(0) breaks exact p <-> 1 - p symmetry by 8x at p = 1/5 vs 4/5
    (firstLyapunovPrintedS1 5 (4 / 5) 1 5 = 8 * firstLyapunovPrintedS1 5 (1 / 5) 1 5 ∧
      firstLyapunovPrintedS1 5 (4 / 5) 1 5 ≠ firstLyapunovPrintedS1 5 (1 / 5) 1 5 ∧
      firstLyapunovGH 5 (4 / 5) 1 5 = firstLyapunovGH 5 (1 / 5) 1 5) ∧
    -- Erratum 5 (Supplementary S2, Eq. (Hopf3)): F_printed omits 1/tau_1 factor
    (∀ tau1 r Lbar p phiInvP sE : ℝ, tau1 ≠ 0 →
      hopfFApproxPrinted r Lbar p phiInvP sE = tau1 * hopfFApproxExact tau1 r Lbar p phiInvP sE ∧
      (tau1 ≠ 1 → hopfFApproxPrinted r Lbar p phiInvP sE ≠ 0 →
        hopfFApproxPrinted r Lbar p phiInvP sE ≠ hopfFApproxExact tau1 r Lbar p phiInvP sE)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Erratum 1
    intro tauE tauI tauW hE hI _hW hne1
    have hIne : tauI ≠ 0 := ne_of_gt hI
    refine ⟨by field_simp [hIne], by field_simp [hIne], by field_simp [hIne], ?_, ?_⟩
    · intro hsq
      have hfac : (tauI - 1) * (tauI + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hne1 (by linarith)
      · linarith
    · intro heq
      have hmul : tauE * tauI * tauI = tauE := by
        have h := congrArg (· * tauI) heq
        rw [div_mul_cancel₀ _ hIne] at h
        exact h
      have hsq : tauI * tauI = 1 := by nlinarith
      have hfac : (tauI - 1) * (tauI + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hne1 (by linarith)
      · linarith
  · -- Erratum 2a: exact 2D discriminant identity
    intro tau1 WE WI sE sI theta ht1
    unfold discFast2DExact trFast2D detFast2D
    field_simp [ht1]
    ring
  · -- Erratum 2b: complex eigenvalues at Table 1 parameters (a=5, p=1/5, tau1=1, theta=1, WE=5/4)
    dsimp only
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogit : logit 5 (1 / 5) = -Real.log 4 / 5 := by
      unfold logit
      have hfrac : (1 / 5 : ℝ) / (1 - 1 / 5) = (4 : ℝ)⁻¹ := by norm_num
      rw [hfrac, Real.log_inv]
    have hIpos : 0 < logistic 5 (1 / 5) := logistic_pos 5 (1 / 5)
    have hIne : logistic 5 (1 / 5) ≠ 0 := ne_of_gt hIpos
    have hWIpos : 0 < eqWI 5 1 (5 / 4) (1 / 5) := by
      unfold eqWI eqI
      rw [one_mul, hlogit]
      exact div_pos (by linarith) hIpos
    have hone_sub : 1 - logistic 5 (1 / 5) = 1 / (1 + Real.exp 1) := by
      rw [logistic_one_sub]
      norm_num
    have hY : eqWI 5 1 (5 / 4) (1 / 5) * 1 * logisticDeriv 5 (1 * (1 / 5)) *
        (5 * (1 / 5) * (1 - 1 / 5)) = (1 + 4 / 5 * Real.log 4) / (1 + Real.exp 1) := by
      unfold eqWI eqI logisticDeriv
      rw [one_mul, hlogit, hone_sub]
      have hden : 1 + Real.exp 1 ≠ 0 := by linarith [Real.exp_pos 1]
      field_simp [hIne, hden]
      ring
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hden_pos : 0 < 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
    have hY_gt : (1 / 4 : ℝ) < (1 + 4 / 5 * Real.log 4) / (1 + Real.exp 1) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
      linarith
    refine ⟨hWIpos, ?_, ?_⟩
    · unfold discFast2DExact trFast2D detFast2D
      have h1 : (((-1 + (5 / 4 : ℝ) * (5 * (1 / 5) * (1 - 1 / 5))) / 1 - 1) ^ 2 / 4) = 1 / 4 := by
        norm_num
      have h2 : (1 - (5 / 4 : ℝ) * (5 * (1 / 5) * (1 - 1 / 5))) / 1 = 0 := by norm_num
      rw [h1, h2, zero_add, div_one, hY]
      linarith
    · unfold discFast2DPrinted
      have hprod_pos : 0 < eqWI 5 1 (5 / 4) (1 / 5) * 1 * logisticDeriv 5 (1 * (1 / 5)) *
          (5 * (1 / 5) * (1 - 1 / 5)) := by
        rw [hY]
        exact div_pos (by linarith) hden_pos
      have hsq_nonneg : 0 ≤ (1 - (1 + (5 / 4 : ℝ) * (5 * (1 / 5) * (1 - 1 / 5))) / 1) ^ 2 :=
        sq_nonneg _
      linarith
  · -- Erratum 2c: exact 2D Hopf bifurcation witness (a=5, tau1=1, E=1/10, theta=2, WE=40/9)
    dsimp only
    have hlog9_gt2 : (2 : ℝ) < Real.log 9 := by
      have he2 : Real.exp 2 < 9 := by
        have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) he2
    have hlogit : logit 5 (1 / 10) = -Real.log 9 / 5 := by
      unfold logit
      have hfrac : (1 / 10 : ℝ) / (1 - 1 / 10) = (9 : ℝ)⁻¹ := by norm_num
      rw [hfrac, Real.log_inv]
    have harg15 : (2 : ℝ) * (1 / 10) = 1 / 5 := by norm_num
    have hIpos : 0 < logistic 5 (1 / 5) := logistic_pos 5 (1 / 5)
    have hIne : logistic 5 (1 / 5) ≠ 0 := ne_of_gt hIpos
    have hWIpos : 0 < eqWI 5 2 (40 / 9) (1 / 10) := by
      unfold eqWI eqI
      rw [harg15, hlogit]
      exact div_pos (by linarith) hIpos
    have hone_sub : 1 - logistic 5 (1 / 5) = 1 / (1 + Real.exp 1) := by
      rw [logistic_one_sub]
      norm_num
    have hY : eqWI 5 2 (40 / 9) (1 / 10) * 2 * logisticDeriv 5 (2 * (1 / 10)) *
        (5 * (1 / 10) * (1 - 1 / 10)) = (2 + 9 / 10 * Real.log 9) / (1 + Real.exp 1) := by
      unfold eqWI eqI logisticDeriv
      rw [harg15, hlogit, hone_sub]
      have hden : 1 + Real.exp 1 ≠ 0 := by linarith [Real.exp_pos 1]
      field_simp [hIne, hden]
      ring
    have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hden_pos : 0 < 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
    have hY_gt1 : (1 : ℝ) < (2 + 9 / 10 * Real.log 9) / (1 + Real.exp 1) := by
      rw [one_lt_div hden_pos]
      linarith
    have htr0 : trFast2D 1 (40 / 9) (5 * (1 / 10) * (1 - 1 / 10)) = 0 := by
      unfold trFast2D; norm_num
    have hdet_pos : 0 < detFast2D 1 (40 / 9) (eqWI 5 2 (40 / 9) (1 / 10))
        (5 * (1 / 10) * (1 - 1 / 10)) (logisticDeriv 5 (2 * (1 / 10))) 2 := by
      unfold detFast2D
      have h1 : (1 - (40 / 9 : ℝ) * (5 * (1 / 10) * (1 - 1 / 10))) / 1 = -1 := by norm_num
      rw [h1, div_one, hY]
      linarith
    refine ⟨hWIpos, htr0, hdet_pos, ?_⟩
    unfold discFast2DExact
    rw [htr0]
    linarith
  · -- Erratum 3a: exact omega_+^2 vs printed extraneous square
    intro kap F D hkap _hD
    have h1k : 1 - kap ≠ 0 := by linarith
    have hdisc : hopfDisc kap F D = (1 - kap - F * kap - D) ^ 2 + 4 * (1 - kap) * D := by
      unfold hopfDisc; ring
    constructor
    · unfold hopfMuPlus hopfOmegaSqExact
      rw [hdisc]
      field_simp [h1k]
      ring
    · unfold hopfOmegaSqPrinted hopfOmegaSqExact
      ring
  · -- Erratum 3b: concrete nonzero mismatch at kap=0, F=1, D=2 (where 1 - kap - F*kap - D = -1)
    unfold hopfOmegaSqPrinted hopfOmegaSqExact
    intro heq
    linarith
  · -- Erratum 3c: broken printed kappa < 1 sufficient condition at a=16, p=1/2, theta=1/8
    dsimp only
    have hone_sub : 1 - logistic 16 (1 / 8 * (1 / 2)) = 1 / (1 + Real.exp 1) := by
      rw [logistic_one_sub]
      norm_num
    have hden_pos : 0 < 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
    have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    refine ⟨?_, logistic_kappa_lt_half 16 (1 / 8) (1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩
    rw [hone_sub]
    have hsimp : (1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / (1 + Real.exp 1))) = 4 * (1 + Real.exp 1) := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hsimp]
    linarith
  · -- Erratum 4: S1 printed l_1(0) 8x asymmetry vs exact symmetric a_GH
    have hsqrt : Real.sqrt (4 / 5 : ℝ) = 2 * Real.sqrt (1 / 5 : ℝ) := by
      have h4 : (4 / 5 : ℝ) = 2 ^ 2 * (1 / 5 : ℝ) := by norm_num
      rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hne : firstLyapunovPrintedS1 5 (1 / 5) 1 5 ≠ 0 := by
      unfold firstLyapunovPrintedS1
      have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hs15 : (0 : ℝ) < Real.sqrt (1 / 5) := Real.sqrt_pos.mpr (by norm_num)
      have hs45 : (0 : ℝ) < Real.sqrt (4 / 5) := Real.sqrt_pos.mpr (by norm_num)
      have hnum : (0 : ℝ) < Real.sqrt 5 * (1 + 5 * (1 / 5) * (1 - 1 / 5) * (1 / 5)) := by positivity
      have hden : (0 : ℝ) < 1 / 5 * Real.sqrt (1 / 5) * (1 - 1 / 5) * Real.sqrt (1 - 1 / 5) := by
        have h1 : (1 - 1 / 5 : ℝ) = 4 / 5 := by norm_num
        rw [h1]
        positivity
      exact ne_of_lt (div_neg_of_neg_of_pos (by linarith) hden)
    have h8 : firstLyapunovPrintedS1 5 (4 / 5) 1 5 = 8 * firstLyapunovPrintedS1 5 (1 / 5) 1 5 := by
      unfold firstLyapunovPrintedS1
      have h1a : (1 - 4 / 5 : ℝ) = 1 / 5 := by norm_num
      have h1b : (1 - 1 / 5 : ℝ) = 4 / 5 := by norm_num
      rw [h1a, h1b, hsqrt]
      have hs15 : Real.sqrt (1 / 5 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs15]
      ring
    refine ⟨h8, ?_, ?_⟩
    · rw [h8]
      intro h
      exact hne (by linarith)
    · unfold firstLyapunovGH
      norm_num
  · -- Erratum 5: S2 Eq. (Hopf3) omitted 1/tau_1 factor
    intro tau1 r Lbar p phiInvP sE ht1
    unfold hopfFApproxPrinted hopfFApproxExact
    set X : ℝ := 1 - r / Lbar * (phiInvP * sE) / p
    refine ⟨by field_simp [ht1], ?_⟩
    intro hne1 hnz heq
    have hmul : X * tau1 = X := by
      have h := congrArg (· * tau1) heq
      rw [div_mul_cancel₀ _ ht1] at h
      exact h
    have hfac : X * (tau1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hnz h1
    · exact hne1 (by linarith)

end

end BioProblems.HomeostaticNeuralChaosDynamics
