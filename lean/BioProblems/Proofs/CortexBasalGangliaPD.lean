import BioProblems.Statements.CortexBasalGangliaPD

/-!
# Formal Proofs for Cortex-Basal Ganglia-Thalamus Biophysical Model in 6-OHDA Parkinson's Disease

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
3 verbatim-verified published mathematical erratum groups (checked directly against
`PMC4975943.xml`) for:

Karthik Kumaravelu, David T. Brocker & Warren M. Grill (2016),
*A biophysical model of the cortex-basal ganglia-thalamus network in the 6-OHDA lesioned
rat model of Parkinson's disease*,
*Journal of Computational Neuroscience* 40(2), 207-229,
DOI:10.1007/s10827-016-0593-9, PMID:26867734, PMCID:PMC4975943.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.CortexBasalGangliaPD

noncomputable section

open Finset

/-! ### Auxiliary Analytical Bounds on `exp`, `log`, `tanh`, Sigmoids & Bi-Exponential Kernels -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [one_div]
  have hinv : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := (inv_le_inv₀ hexp hpos).mpr h1
  rwa [Real.exp_neg, inv_inv] at hinv

private lemma one_add_quad_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma one_add_cubic_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma exp_one_gt_271828 : (271828 : ℝ) / 100000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_271829 : Real.exp 1 < (271829 : ℝ) / 100000 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_nat_gt (n : ℕ) (hn : n ≠ 0) :
    ((271828 : ℝ) / 100000) ^ n < Real.exp (n : ℝ) := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_lt_pow_left₀ exp_one_gt_271828 (by norm_num) hn

private lemma exp_nat_lt (n : ℕ) (hn : n ≠ 0) :
    Real.exp (n : ℝ) < ((271829 : ℝ) / 100000) ^ n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_lt_pow_left₀ exp_one_lt_271829 (Real.exp_pos 1).le hn

private lemma phiPos_pos (x : ℝ) : 0 < phiPos x := by
  unfold phiPos
  split_ifs with hx
  · norm_num
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

private lemma phiNeg_pos (x : ℝ) : 0 < phiNeg x := by
  unfold phiNeg
  split_ifs with hx
  · norm_num
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hlt
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hgt
      exact div_pos hgt (by linarith)

private lemma phiPos_eq_exp_mul_phiNeg (x : ℝ) : phiPos x = Real.exp x * phiNeg x := by
  unfold phiPos phiNeg
  split_ifs with hx
  · subst hx; simp
  · have he : 0 < Real.exp x := Real.exp_pos x
    have hne1 : Real.exp x - 1 ≠ 0 := by
      intro h0
      exact hx (Real.exp_injective (by simpa using (show Real.exp x = 1 by linarith)))
    have hne2 : 1 - Real.exp (-x) ≠ 0 := by
      intro h0
      have hmx : -x = 0 := Real.exp_injective (by simpa using (show Real.exp (-x) = 1 by linarith))
      exact hx (by linarith)
    rw [Real.exp_neg]
    field_simp [hne1, hne2, he.ne']

private lemma boltzmannAct_bounds (v_half k v : ℝ) :
    0 < boltzmannAct v_half k v ∧ boltzmannAct v_half k v < 1 := by
  unfold boltzmannAct
  have he : 0 < Real.exp (-(v - v_half) / k) := Real.exp_pos _
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

private lemma boltzmannInact_bounds (v_half k v : ℝ) :
    0 < boltzmannInact v_half k v ∧ boltzmannInact v_half k v < 1 := by
  unfold boltzmannInact
  have he : 0 < Real.exp ((v - v_half) / k) := Real.exp_pos _
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

private lemma boltzmannAct_strictMono {v_half k : ℝ} (hk : 0 < k) :
    StrictMono (boltzmannAct v_half k) := by
  intro v1 v2 hlt
  unfold boltzmannAct
  have h1 : -(v2 - v_half) / k < -(v1 - v_half) / k := by
    apply div_lt_div_of_pos_right _ hk
    linarith
  have he : Real.exp (-(v2 - v_half) / k) < Real.exp (-(v1 - v_half) / k) :=
    Real.exp_lt_exp.mpr h1
  have hd2 : 0 < 1 + Real.exp (-(v2 - v_half) / k) := by linarith [Real.exp_pos (-(v2 - v_half) / k)]
  exact div_lt_div_of_pos_left zero_lt_one hd2 (by linarith)

private lemma boltzmannInact_strictAnti {v_half k : ℝ} (hk : 0 < k) :
    StrictAnti (boltzmannInact v_half k) := by
  intro v1 v2 hlt
  unfold boltzmannInact
  have h1 : (v1 - v_half) / k < (v2 - v_half) / k := by
    apply div_lt_div_of_pos_right _ hk
    linarith
  have he : Real.exp ((v1 - v_half) / k) < Real.exp ((v2 - v_half) / k) :=
    Real.exp_lt_exp.mpr h1
  have hd1 : 0 < 1 + Real.exp ((v1 - v_half) / k) := by linarith [Real.exp_pos ((v1 - v_half) / k)]
  exact div_lt_div_of_pos_left zero_lt_one hd1 (by linarith)

private lemma bellTau_bounds {base amp v1 k1 v2 k2 : ℝ} (hamp : 0 < amp)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (v : ℝ) :
    base < bellTau base amp v1 k1 v2 k2 v ∧
    bellTau base amp v1 k1 v2 k2 v < base + amp * Real.exp ((v1 - v2) / (k1 + k2)) := by
  unfold bellTau
  have he1 : 0 < Real.exp ((v - v1) / k1) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(v - v2) / k2) := Real.exp_pos _
  have hden_pos : 0 < Real.exp ((v - v1) / k1) + Real.exp (-(v - v2) / k2) := by linarith
  have hk12 : 0 < k1 + k2 := by linarith
  let vstar : ℝ := (k2 * v1 + k1 * v2) / (k1 + k2)
  have hden_gt : Real.exp ((v2 - v1) / (k1 + k2)) <
      Real.exp ((v - v1) / k1) + Real.exp (-(v - v2) / k2) := by
    rcases le_or_gt vstar v with hge | hlt
    · have harg : (v2 - v1) / (k1 + k2) ≤ (v - v1) / k1 := by
        have hmul : (v2 - v1) * k1 ≤ (v - v1) * (k1 + k2) := by
          have hv : k2 * v1 + k1 * v2 ≤ v * (k1 + k2) := (div_le_iff₀ hk12).mp hge
          nlinarith
        exact (div_le_div_iff₀ hk12 hk1).mpr hmul
      have hle : Real.exp ((v2 - v1) / (k1 + k2)) ≤ Real.exp ((v - v1) / k1) :=
        Real.exp_le_exp.mpr harg
      linarith
    · have harg : (v2 - v1) / (k1 + k2) ≤ -(v - v2) / k2 := by
        have hmul : (v2 - v1) * k2 ≤ -(v - v2) * (k1 + k2) := by
          have hv : v * (k1 + k2) < k2 * v1 + k1 * v2 := (lt_div_iff₀ hk12).mp hlt
          nlinarith
        exact (div_le_div_iff₀ hk12 hk2).mpr hmul
      have hle : Real.exp ((v2 - v1) / (k1 + k2)) ≤ Real.exp (-(v - v2) / k2) :=
        Real.exp_le_exp.mpr harg
      linarith
  constructor
  · linarith [div_pos hamp hden_pos]
  · have hexp_pos : 0 < Real.exp ((v2 - v1) / (k1 + k2)) := Real.exp_pos _
    have hdiv : amp / (Real.exp ((v - v1) / k1) + Real.exp (-(v - v2) / k2)) <
        amp / Real.exp ((v2 - v1) / (k1 + k2)) :=
      div_lt_div_of_pos_left hamp hexp_pos hden_gt
    have heq : amp / Real.exp ((v2 - v1) / (k1 + k2)) =
        amp * Real.exp ((v1 - v2) / (k1 + k2)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    linarith

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hm : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < (Real.exp x + Real.exp (-x)) / 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

private lemma biexp_deltaTp_pos {tau_r tau_d : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    0 < biexpDeltaTp tau_r tau_d := by
  unfold biexpDeltaTp
  have hd : 0 < tau_d := by linarith
  have hsub : 0 < tau_d - tau_r := by linarith
  have hrat : 1 < tau_d / tau_r := (one_lt_div hr).mpr hlt
  exact mul_pos (div_pos (mul_pos hd hr) hsub) (Real.log_pos hrat)

private lemma biexp_peak_ratio {tau_r tau_d : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r)) =
      (tau_r / tau_d) * Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) := by
  have hd : 0 < tau_d := by linarith
  have hsub : 0 < tau_d - tau_r := by linarith
  have harg : -(biexpDeltaTp tau_r tau_d / tau_r) =
      -(Real.log (tau_d / tau_r)) + -(biexpDeltaTp tau_r tau_d / tau_d) := by
    unfold biexpDeltaTp
    field_simp [hr.ne', hd.ne', hsub.ne']
    ring
  rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hd hr), inv_div]

private lemma biexp_norm_factor_closed {tau_r tau_d : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    biexpNormFactor tau_r tau_d =
      (tau_d / (tau_d - tau_r)) * Real.exp (biexpDeltaTp tau_r tau_d / tau_d) := by
  have hd : 0 < tau_d := by linarith
  have hsub : 0 < tau_d - tau_r := by linarith
  unfold biexpNormFactor
  rw [biexp_peak_ratio hr hlt]
  have hfac : Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
      (tau_r / tau_d) * Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) =
      ((tau_d - tau_r) / tau_d) * Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) := by
    field_simp [hd.ne']
  rw [hfac, Real.exp_neg]
  have he : Real.exp (biexpDeltaTp tau_r tau_d / tau_d) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hd.ne', hsub.ne', he]

private lemma biexp_norm_factor_gt_one {tau_r tau_d : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    1 < biexpNormFactor tau_r tau_d := by
  rw [biexp_norm_factor_closed hr hlt]
  have hd : 0 < tau_d := by linarith
  have hsub : 0 < tau_d - tau_r := by linarith
  have h1 : 1 < tau_d / (tau_d - tau_r) := (one_lt_div hsub).mpr (by linarith)
  have h2 : 1 < Real.exp (biexpDeltaTp tau_r tau_d / tau_d) :=
    Real.one_lt_exp_iff.mpr (div_pos (biexp_deltaTp_pos hr hlt) hd)
  nlinarith

private lemma biexp_auc_closed {g_bar tau_r tau_d : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    biexpAUC g_bar tau_r tau_d =
      g_bar * tau_d * Real.exp (biexpDeltaTp tau_r tau_d / tau_d) := by
  have hsub : tau_d - tau_r ≠ 0 := by linarith
  unfold biexpAUC
  rw [biexp_norm_factor_closed hr hlt]
  field_simp [hsub]

private lemma biexp_diff_le_peak {tau_r tau_d u : ℝ} (hr : 0 < tau_r) (hlt : tau_r < tau_d) :
    Real.exp (-(u / tau_d)) - Real.exp (-(u / tau_r)) ≤
      Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
        Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r)) := by
  have hd : 0 < tau_d := by linarith
  have hsub : 0 < tau_d - tau_r := by linarith
  let tp : ℝ := biexpDeltaTp tau_r tau_d
  let s : ℝ := (u - tp) / tau_d
  let r : ℝ := tau_d / tau_r
  have hr1 : 1 < r := (one_lt_div hr).mpr hlt
  have h1 : 1 + (1 - r) * s ≤ Real.exp ((1 - r) * s) := by
    linarith [Real.add_one_le_exp ((1 - r) * s)]
  have h2 : 1 + s ≤ Real.exp s := by
    linarith [Real.add_one_le_exp s]
  have hcomb : r ≤ Real.exp ((1 - r) * s) + (r - 1) * Real.exp s := by
    nlinarith
  have hes : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hmul : r * Real.exp (-s) ≤
      (Real.exp ((1 - r) * s) + (r - 1) * Real.exp s) * Real.exp (-s) :=
    mul_le_mul_of_nonneg_right hcomb hes.le
  have hsimp : (Real.exp ((1 - r) * s) + (r - 1) * Real.exp s) * Real.exp (-s) =
      Real.exp (-(r * s)) + (r - 1) := by
    rw [add_mul, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    have ha1 : (1 - r) * s + -s = -(r * s) := by ring
    have ha2 : s + -s = 0 := by ring
    rw [ha1, ha2, Real.exp_zero, mul_one]
  rw [hsimp] at hmul
  have hrpos : 0 < r := by linarith
  have hdiv : Real.exp (-s) - Real.exp (-(r * s)) / r ≤ 1 - 1 / r := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : 0 < r⁻¹ := inv_pos.mpr hrpos
    have hmul2 := mul_le_mul_of_nonneg_right (show r * Real.exp (-s) - Real.exp (-(r * s)) ≤ r - 1 by linarith) hinv.le
    have hL : (r * Real.exp (-s) - Real.exp (-(r * s))) * r⁻¹ =
        Real.exp (-s) - Real.exp (-(r * s)) * r⁻¹ := by
      field_simp [hrpos.ne']
    have hR : (r - 1) * r⁻¹ = 1 - 1 * r⁻¹ := by
      field_simp [hrpos.ne']
    linarith
  have hep : 0 < Real.exp (-(tp / tau_d)) := Real.exp_pos _
  have hfinal := mul_le_mul_of_nonneg_left hdiv hep.le
  have hL_eq : Real.exp (-(tp / tau_d)) * (Real.exp (-s) - Real.exp (-(r * s)) / r) =
      Real.exp (-(u / tau_d)) - Real.exp (-(u / tau_r)) := by
    rw [mul_sub, ← Real.exp_add]
    have ha1 : -(tp / tau_d) + -s = -(u / tau_d) := by
      dsimp [s]; field_simp [hd.ne']; ring
    have hterm2 : Real.exp (-(tp / tau_d)) * (Real.exp (-(r * s)) / r) = Real.exp (-(u / tau_r)) := by
      have hrat := biexp_peak_ratio hr hlt
      have h1r : 1 / r = tau_r / tau_d := by dsimp [r]; rw [one_div, inv_div]
      calc Real.exp (-(tp / tau_d)) * (Real.exp (-(r * s)) / r)
          = ((tau_r / tau_d) * Real.exp (-(tp / tau_d))) * Real.exp (-(r * s)) := by
              rw [← h1r]; ring
        _ = Real.exp (-(tp / tau_r)) * Real.exp (-(r * s)) := by rw [← hrat]
        _ = Real.exp (-(tp / tau_r) + -(r * s)) := (Real.exp_add _ _).symm
        _ = Real.exp (-(u / tau_r)) := by
              congr 1; dsimp [r, s]; field_simp [hr.ne', hd.ne']; ring
    rw [ha1, hterm2]
  have hR_eq : Real.exp (-(tp / tau_d)) * (1 - 1 / r) =
      Real.exp (-(tp / tau_d)) - Real.exp (-(tp / tau_r)) := by
    have h1r : 1 / r = tau_r / tau_d := by dsimp [r]; rw [one_div, inv_div]
    rw [h1r, mul_sub, mul_one, mul_comm (Real.exp (-(tp / tau_d))), ← biexp_peak_ratio hr hlt]
  linarith

/-! ### Suite 1: Cortical RS & FSI Izhikevich Phase-Plane, Equilibria & Bifurcations -/

/-- Suite 1 (`FD1`, `FD3`, `FD16`, `FD17`, Tables 7-10):
    Exact characterization of cortical RS and FSI resting (`(-70, -14)`, stable node) and
    threshold (`(-50, -10)`, hyperbolic saddle) equilibria, exact saddle-node rheobase
    bifurcation at `I_SN = 4` (`v_SN = -60 mV`), preceding Andronov-Hopf bifurcations at
    `I_H^RS = 1519/400` and `I_H^FSI = 63/16`, excitatory vs. inhibitory conductance-based
    nullcline stability (inhibitory FSI->RS input at `E_syn = -85 mV` never destabilizes
    the resting equilibrium), and post-spike reset separation. -/
theorem solution_ctx_izhikevich_phase_plane_bifurcation :
    -- (1) Exact resting (-70, -14) and threshold (-50, -10) equilibria at I_ext = 0
    (∀ v u : ℝ, ctxIsEquilibrium ctxRSParams 0 v u ↔
        (v = -70 ∧ u = -14) ∨ (v = -50 ∧ u = -10)) ∧
    (∀ v u : ℝ, ctxIsEquilibrium ctxFSIParams 0 v u ↔
        (v = -70 ∧ u = -14) ∨ (v = -50 ∧ u = -10)) ∧
    -- (2) Local stability: asymptotically stable node at -70 mV, saddle at -50 mV
    (ctxJacTrace ctxRSParams (-70) = -31 / 50 ∧
     ctxJacDet ctxRSParams (-70) = 2 / 125 ∧
     0 < (ctxJacTrace ctxRSParams (-70)) ^ 2 - 4 * ctxJacDet ctxRSParams (-70) ∧
     ctxJacDet ctxRSParams (-50) = -2 / 125) ∧
    (ctxJacTrace ctxFSIParams (-70) = -7 / 10 ∧
     ctxJacDet ctxFSIParams (-70) = 2 / 25 ∧
     0 < (ctxJacTrace ctxFSIParams (-70)) ^ 2 - 4 * ctxJacDet ctxFSIParams (-70) ∧
     ctxJacDet ctxFSIParams (-50) = -2 / 25) ∧
    -- (3) Exact saddle-node rheobase bifurcation at I_SN = 4 (for both RS and FSI)
    (∀ (p : IzhikevichParams), p.a ≠ 0 → p.b = 1 / 5 →
      (∀ I_ext : ℝ, I_ext < 4 →
        let v_lo := -60 - 5 * Real.sqrt (4 - I_ext)
        let v_hi := -60 + 5 * Real.sqrt (4 - I_ext)
        ctxIsEquilibrium p I_ext v_lo (p.b * v_lo) ∧
        ctxIsEquilibrium p I_ext v_hi (p.b * v_hi) ∧
        v_lo < -60 ∧ -60 < v_hi) ∧
      (∀ v u : ℝ, ctxIsEquilibrium p 4 v u ↔ (v = -60 ∧ u = -12)) ∧
      ctxJacDet p (-60) = 0 ∧
      (∀ I_ext : ℝ, 4 < I_ext → ∀ v u : ℝ, ¬ ctxIsEquilibrium p I_ext v u)) ∧
    -- (4) Exact preceding Andronov-Hopf bifurcations (RS at 3.7975 < 4, FSI at 3.9375 < 4)
    (ctxIsEquilibrium ctxRSParams (1519 / 400) (-249 / 4) (-249 / 20) ∧
     ctxJacTrace ctxRSParams (-249 / 4) = 0 ∧
     ctxJacDet ctxRSParams (-249 / 4) = 9 / 2500) ∧
    (ctxIsEquilibrium ctxFSIParams (63 / 16) (-245 / 4) (-49 / 4) ∧
     ctxJacTrace ctxFSIParams (-245 / 4) = 0 ∧
     ctxJacDet ctxFSIParams (-245 / 4) = 1 / 100) ∧
    -- (5) Conductance-based excitability: inhibitory FSI->RS (E_syn = -85) traps rest in (-85, -70),
    --     while excitatory conductance (E_syn = 0) above g_crit = (24 - 4 sqrt 35)/5 eliminates rest
    (∀ g : ℝ, 0 < g →
      0 < g ^ 2 + 4 * g + 16 / 25 ∧
      0 < ctxCondNullcline ctxRSParams g (-85) (-85) ∧
      ctxCondNullcline ctxRSParams g (-85) (-70) < 0) ∧
    (let g_crit := (24 - 4 * Real.sqrt 35) / 5
     0 < g_crit ∧ g_crit < 7 / 100 ∧
     ∀ g : ℝ, g_crit < g → g < (24 + 4 * Real.sqrt 35) / 5 →
       ∀ v : ℝ, 0 < ctxCondNullcline ctxRSParams g 0 v) ∧
    -- (6) Spike-reset map lands strictly below saddle (-65 in (-70, -50)), stronger RS adaptation
    (∀ v u : ℝ, 30 ≤ v →
      (ctxReset ctxRSParams v u).1 = -65 ∧
      (ctxReset ctxFSIParams v u).1 = -65 ∧
      (ctxReset ctxFSIParams v u).2 < (ctxReset ctxRSParams v u).2) := by
  have h_eq_zero : ∀ (p : IzhikevichParams), p.a ≠ 0 → p.b = 1 / 5 →
      ∀ v u : ℝ, ctxIsEquilibrium p 0 v u ↔ (v = -70 ∧ u = -14) ∨ (v = -50 ∧ u = -10) := by
    intro p ha hb v u
    constructor
    · rintro ⟨hdv, hdu⟩
      have hu : u = (1 / 5 : ℝ) * v := by
        unfold ctxDu at hdu
        rw [hb] at hdu
        rcases mul_eq_zero.mp hdu with h | h
        · exact absurd h ha
        · linarith
      unfold ctxDv at hdv
      rw [hu] at hdv
      have hfac : (v + 70) * (v + 50) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hv | hv
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by unfold ctxDv; ring, by unfold ctxDu; rw [hb]; ring⟩
      · exact ⟨by unfold ctxDv; ring, by unfold ctxDu; rw [hb]; ring⟩
  refine ⟨h_eq_zero ctxRSParams (by norm_num [ctxRSParams]) (by norm_num [ctxRSParams]),
          h_eq_zero ctxFSIParams (by norm_num [ctxFSIParams]) (by norm_num [ctxFSIParams]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [ctxJacTrace, ctxJacDet, ctxRSParams]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [ctxJacTrace, ctxJacDet, ctxFSIParams]
  · intro p ha hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I_ext hI
      have hpos : 0 < 4 - I_ext := by linarith
      have hsq : Real.sqrt (4 - I_ext) ^ 2 = 4 - I_ext := Real.sq_sqrt hpos.le
      have hrt : 0 < Real.sqrt (4 - I_ext) := Real.sqrt_pos.mpr hpos
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by linarith, by linarith⟩
      · unfold ctxDv; rw [hb]; nlinarith [hsq]
      · unfold ctxDu; ring
      · unfold ctxDv; rw [hb]; nlinarith [hsq]
      · unfold ctxDu; ring
    · intro v u
      constructor
      · rintro ⟨hdv, hdu⟩
        have hu : u = (1 / 5 : ℝ) * v := by
          unfold ctxDu at hdu; rw [hb] at hdu
          rcases mul_eq_zero.mp hdu with h | h
          · exact absurd h ha
          · linarith
        unfold ctxDv at hdv; rw [hu] at hdv
        have hsq : (v + 60) ^ 2 = 0 := by linarith
        have hv : v = -60 := by nlinarith
        exact ⟨hv, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by unfold ctxDv; ring, by unfold ctxDu; rw [hb]; ring⟩
    · unfold ctxJacDet; rw [hb]; ring
    · intro I_ext hI v u ⟨hdv, hdu⟩
      have hu : u = (1 / 5 : ℝ) * v := by
        unfold ctxDu at hdu; rw [hb] at hdu
        rcases mul_eq_zero.mp hdu with h | h
        · exact absurd h ha
        · linarith
      unfold ctxDv at hdv; rw [hu] at hdv
      have hsq : 0 ≤ (v + 60) ^ 2 := sq_nonneg _
      linarith
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      norm_num [ctxDv, ctxDu, ctxJacTrace, ctxJacDet, ctxRSParams]
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      norm_num [ctxDv, ctxDu, ctxJacTrace, ctxJacDet, ctxFSIParams]
  · intro g hg
    refine ⟨by nlinarith, ?_, ?_⟩
    · unfold ctxCondNullcline ctxDv ctxRSParams; norm_num
    · unfold ctxCondNullcline ctxDv ctxRSParams; linarith
  · have h35_lo : (5916 : ℝ) / 1000 < Real.sqrt 35 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h35_hi : Real.sqrt 35 < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨by linarith, by linarith, ?_⟩
    intro g hg1 hg2 v
    have hsq35 : (Real.sqrt 35) ^ 2 = 35 := Real.sq_sqrt (by norm_num)
    have hdisc : g ^ 2 - (48 / 5 : ℝ) * g + 16 / 25 < 0 := by
      have hf : (g - (24 - 4 * Real.sqrt 35) / 5) * (g - (24 + 4 * Real.sqrt 35) / 5) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      nlinarith [hsq35]
    unfold ctxCondNullcline ctxDv ctxRSParams
    have hcomp :
        ((1 : ℝ) / 25) * v ^ 2 + 5 * v + 140 - (1 / 5 : ℝ) * v + -g * (v - 0) =
          ((1 : ℝ) / 25) * (v + (25 / 2 : ℝ) * ((24 / 5 : ℝ) - g)) ^ 2
          - (25 / 4 : ℝ) * (g ^ 2 - (48 / 5 : ℝ) * g + 16 / 25) := by ring
    rw [hcomp]
    have hsq : 0 ≤ (v + (25 / 2 : ℝ) * ((24 / 5 : ℝ) - g)) ^ 2 := sq_nonneg _
    nlinarith
  · intro v u hv
    simp [ctxReset, hv, ctxRSParams, ctxFSIParams]
    norm_num

/-! ### Suite 2: Hodgkin-Huxley Gating Invariance (`[0, 1]` Trapping) & Time-Constant Positivity -/

/-- Suite 2 (`FD11`-`FD15`, Tables 2-6):
    General Nagumo `[0, 1]` boundary trapping and Lyapunov contraction for both relaxation
    and alpha-beta gating kinetics, general double-exponential bell positivity and uniform
    upper bounds, verified across all 5 biophysical nuclei (TH, GPe/GPi, STN, Str MSN),
    including strict global positivity of all 8 Str MSN rate functions (with removable poles
    resolved), exact Str M-current Boltzmann identity `p_inf(v) = boltzmannAct (-30) 9 v`,
    and Str recurrent GABA activation bounds `G_gaba(v) in (0, 4)`. -/
theorem solution_hh_gating_invariance_and_positivity :
    -- (1) General Nagumo [0, 1] trapping & Lyapunov contraction for relaxation gating
    (∀ phi x_inf tau : ℝ, 0 < phi → 0 < tau → 0 < x_inf → x_inf < 1 →
      0 < gateRelaxRhs phi x_inf tau 0 ∧
      gateRelaxRhs phi x_inf tau 1 < 0 ∧
      ∀ x : ℝ, (x - x_inf) * gateRelaxRhs phi x_inf tau x ≤ 0) ∧
    -- (2) General Nagumo [0, 1] trapping & relaxation equivalence for alpha-beta kinetics
    (∀ alpha beta : ℝ, 0 < alpha → 0 < beta →
      0 < gateAlphaBetaRhs alpha beta 0 ∧
      gateAlphaBetaRhs alpha beta 1 < 0 ∧
      0 < alpha / (alpha + beta) ∧ alpha / (alpha + beta) < 1 ∧
      ∀ x : ℝ, gateAlphaBetaRhs alpha beta x =
        gateRelaxRhs 1 (alpha / (alpha + beta)) (1 / (alpha + beta)) x) ∧
    -- (3) TH (Table 2): steady states in (0, 1), positive tau_h and tau_r > 4.2, Rinzel K-gate
    (∀ v : ℝ,
      (0 < thMInf v ∧ thMInf v < 1) ∧
      (0 < thHInf v ∧ thHInf v < 1) ∧
      (0 < thPInf v ∧ thPInf v < 1) ∧
      (0 < thRInf v ∧ thRInf v < 1) ∧
      0 < thTauH v ∧ (21 : ℝ) / 5 < thTauR v) ∧
    (∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      0 ≤ (((3 : ℝ) / 4) * (1 - h)) ^ 4 ∧ (((3 : ℝ) / 4) * (1 - h)) ^ 4 ≤ 81 / 256) ∧
    -- (4) GPe & GPi (Tables 3-4): steady states in (0,1), tau_h = tau_n in (0.05, 0.32),
    --     AHP Hill factor in [0, 1), and calcium non-negativity drift for v <= 0
    (∀ v : ℝ,
      (0 < gpMInf v ∧ gpMInf v < 1) ∧
      (0 < gpHInf v ∧ gpHInf v < 1) ∧
      (0 < gpNInf v ∧ gpNInf v < 1) ∧
      (0 < gpAInf v ∧ gpAInf v < 1) ∧
      (0 < gpRInf v ∧ gpRInf v < 1) ∧
      (0 < gpSInf v ∧ gpSInf v < 1) ∧
      (1 : ℝ) / 20 < gpTauHN v ∧ gpTauHN v < 8 / 25) ∧
    (∀ ca : ℝ, 0 ≤ ca → 0 ≤ gpAhpHill ca ∧ gpAhpHill ca < 1) ∧
    (∀ v r : ℝ, v ≤ 0 → 0 ≤ r → 0 ≤ gpDCa v r 0) ∧
    -- (5) STN (Table 5): all 9 voltage-gated steady states in (0,1), all 11 time constants
    --     strictly positive & uniformly bounded above, plus calcium positivity drift
    (∀ v : ℝ,
      (0 < stnMInf v ∧ stnMInf v < 1) ∧
      (0 < stnHInf v ∧ stnHInf v < 1) ∧
      (0 < stnNInf v ∧ stnNInf v < 1) ∧
      (0 < stnPInf v ∧ stnPInf v < 1) ∧
      (0 < stnQInf v ∧ stnQInf v < 1) ∧
      (0 < stnAInf v ∧ stnAInf v < 1) ∧
      (0 < stnBInf v ∧ stnBInf v < 1) ∧
      (0 < stnCInf v ∧ stnCInf v < 1) ∧
      (0 < stnD1Inf v ∧ stnD1Inf v < 1) ∧
      ((1 : ℝ) / 5 < stnTauM v ∧ stnTauM v < 16 / 5) ∧
      (0 < stnTauH v ∧ stnTauH v < 49 / 2) ∧
      (0 < stnTauN v ∧ stnTauN v < 11) ∧
      (5 < stnTauP v ∧ stnTauP v < 5 + (33 / 100 : ℝ) * Real.exp 3) ∧
      (0 < stnTauQ v ∧ stnTauQ v < 400) ∧
      (1 < stnTauA v ∧ stnTauA v < 2) ∧
      (0 < stnTauB v ∧ stnTauB v < 200) ∧
      (45 < stnTauC v ∧ stnTauC v < 45 + 10 * Real.exp (23 / 35)) ∧
      (400 < stnTauD1 v ∧ stnTauD1 v < 900)) ∧
    (∀ v p q c d1 d2 ca : ℝ,
      0 ≤ p → 0 ≤ q → 0 ≤ c → 0 ≤ d1 → 0 ≤ d2 → v ≤ stnECa ca →
      -((2 : ℝ) / 1000) * ca ≤ stnDCa v p q c d1 d2 ca) ∧
    -- (6) Str MSN (Table 6): all 8 rate functions strictly positive on all of R, exact
    --     Boltzmann M-current steady-state identity, and G_gaba(v) in (0, 4)
    (∀ v : ℝ,
      0 < strAlphaM v ∧ 0 < strBetaM v ∧
      0 < strAlphaH v ∧ 0 < strBetaH v ∧
      0 < strAlphaN v ∧ 0 < strBetaN v ∧
      0 < strAlphaP v ∧ 0 < strBetaP v ∧
      strAlphaP v / (strAlphaP v + strBetaP v) = boltzmannAct (-30) 9 v ∧
      0 < strGGaba v ∧ strGGaba v < 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro phi x_inf tau hphi htau hx0 hx1
    unfold gateRelaxRhs
    refine ⟨?_, ?_, ?_⟩
    · exact div_pos (mul_pos hphi (by linarith)) htau
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hphi (by linarith)) htau
    · intro x
      have hsq : 0 ≤ (x - x_inf) ^ 2 := sq_nonneg _
      have heq : (x - x_inf) * (phi * (x_inf - x) / tau) =
          -(phi * (x - x_inf) ^ 2 / tau) := by ring
      rw [heq]
      have hnn : 0 ≤ phi * (x - x_inf) ^ 2 / tau := div_nonneg (mul_nonneg hphi.le hsq) htau.le
      linarith
  · intro alpha beta ha hb
    have hab : 0 < alpha + beta := by linarith
    refine ⟨?_, ?_, div_pos ha hab, (div_lt_one hab).mpr (by linarith), ?_⟩
    · unfold gateAlphaBetaRhs; linarith
    · unfold gateAlphaBetaRhs; linarith
    · intro x
      unfold gateAlphaBetaRhs gateRelaxRhs
      field_simp [hab.ne']
      ring
  · intro v
    refine ⟨boltzmannAct_bounds (-37) 7 v,
            boltzmannInact_bounds (-41) 4 v,
            boltzmannAct_bounds (-60) (31 / 5) v,
            boltzmannInact_bounds (-84) 4 v, ?_, ?_⟩
    · unfold thTauH thAh thBh
      have ha : 0 < ((16 : ℝ) / 125) * Real.exp (-(v + 46) / 18) := by positivity
      have hb : 0 < 4 / (1 + Real.exp (-(v + 23) / 5)) := by positivity
      exact div_pos zero_lt_one (by linarith)
    · unfold thTauR
      have he : 0 < Real.exp (-(v + 25) / (21 / 2)) := Real.exp_pos _
      linarith
  · intro h hh0 hh1
    have h1 : 0 ≤ ((3 : ℝ) / 4) * (1 - h) := by linarith
    have h2 : ((3 : ℝ) / 4) * (1 - h) ≤ 3 / 4 := by linarith
    constructor
    · positivity
    · calc (((3 : ℝ) / 4) * (1 - h)) ^ 4 ≤ ((3 : ℝ) / 4) ^ 4 :=
            pow_le_pow_left₀ h1 h2 4
        _ = 81 / 256 := by norm_num
  · intro v
    refine ⟨boltzmannAct_bounds (-37) 10 v,
            boltzmannInact_bounds (-58) 12 v,
            boltzmannAct_bounds (-50) 14 v,
            boltzmannAct_bounds (-57) 2 v,
            boltzmannInact_bounds (-70) 2 v,
            boltzmannAct_bounds (-35) 2 v, ?_, ?_⟩
    · unfold gpTauHN
      have hpos : 0 < ((27 : ℝ) / 100) / (1 + Real.exp ((v + 40) / 12)) := by positivity
      linarith
    · unfold gpTauHN
      have he : 0 < Real.exp ((v + 40) / 12) := Real.exp_pos _
      have hlt : ((27 : ℝ) / 100) / (1 + Real.exp ((v + 40) / 12)) < 27 / 100 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
  · intro ca hca
    unfold gpAhpHill
    have hden : 0 < ca + 10 := by linarith
    exact ⟨div_nonneg hca hden.le, (div_lt_one hden).mpr (by linarith)⟩
  · intro v r hv hr
    unfold gpDCa
    have h1 : 0 ≤ (gpSInf v) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (gpAInf v) ^ 3 := pow_nonneg (boltzmannAct_bounds (-57) 2 v).1.le 3
    have hca_le : ((3 : ℝ) / 20) * (gpSInf v) ^ 2 * (v - 120) ≤ 0 := by nlinarith
    have ht_le : ((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r * (v - 0) ≤ 0 := by
      have : 0 ≤ ((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r := by positivity
      nlinarith
    linarith
  · intro v
    have htm : (1 : ℝ) / 5 < stnTauM v ∧ stnTauM v < 16 / 5 := by
      unfold stnTauM
      have he : 0 < Real.exp ((v + 53) / (7 / 10)) := Real.exp_pos _
      have h1 : 0 < 3 / (1 + Real.exp ((v + 53) / (7 / 10))) := by positivity
      have h2 : 3 / (1 + Real.exp ((v + 53) / (7 / 10))) < 3 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      exact ⟨by linarith, by linarith⟩
    have hth := bellTau_bounds (base := 0) (amp := 49 / 2) (v1 := -50) (k1 := 15)
      (v2 := -50) (k2 := 16) (by norm_num) (by norm_num) (by norm_num) v
    have htn := bellTau_bounds (base := 0) (amp := 11) (v1 := -40) (k1 := 40)
      (v2 := -40) (k2 := 50) (by norm_num) (by norm_num) (by norm_num) v
    have htp := bellTau_bounds (base := 5) (amp := 33 / 100) (v1 := -27) (k1 := 10)
      (v2 := -102) (k2 := 15) (by norm_num) (by norm_num) (by norm_num) v
    have htq := bellTau_bounds (base := 0) (amp := 400) (v1 := -50) (k1 := 15)
      (v2 := -50) (k2 := 16) (by norm_num) (by norm_num) (by norm_num) v
    have hta : 1 < stnTauA v ∧ stnTauA v < 2 := by
      unfold stnTauA
      have he : 0 < Real.exp ((v + 40) / (1 / 2)) := Real.exp_pos _
      have h1 : 0 < 1 / (1 + Real.exp ((v + 40) / (1 / 2))) := by positivity
      have h2 : 1 / (1 + Real.exp ((v + 40) / (1 / 2))) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    have htb := bellTau_bounds (base := 0) (amp := 200) (v1 := -60) (k1 := 30)
      (v2 := -40) (k2 := 10) (by norm_num) (by norm_num) (by norm_num) v
    have htc := bellTau_bounds (base := 45) (amp := 10) (v1 := -27) (k1 := 20)
      (v2 := -50) (k2 := 15) (by norm_num) (by norm_num) (by norm_num) v
    have htd1 := bellTau_bounds (base := 400) (amp := 500) (v1 := -40) (k1 := 15)
      (v2 := -20) (k2 := 20) (by norm_num) (by norm_num) (by norm_num) v
    refine ⟨boltzmannAct_bounds (-40) 8 v,
            boltzmannInact_bounds (-((91 : ℝ) / 2)) ((32 : ℝ) / 5) v,
            boltzmannAct_bounds (-41) 14 v,
            boltzmannAct_bounds (-56) ((67 : ℝ) / 10) v,
            boltzmannInact_bounds (-85) ((29 : ℝ) / 5) v,
            boltzmannAct_bounds (-45) ((147 : ℝ) / 10) v,
            boltzmannInact_bounds (-90) ((15 : ℝ) / 2) v,
            boltzmannAct_bounds (-((153 : ℝ) / 5)) 5 v,
            boltzmannInact_bounds (-60) ((15 : ℝ) / 2) v,
            htm, ?_, ?_, ?_, ?_, hta, ?_, ?_, ?_⟩
    · refine ⟨hth.1, ?_⟩
      unfold stnTauH; simpa using hth.2
    · refine ⟨htn.1, ?_⟩
      unfold stnTauN; simpa using htn.2
    · refine ⟨htp.1, ?_⟩
      unfold stnTauP
      have harg : ((-27 : ℝ) - (-102)) / (10 + 15) = 3 := by norm_num
      rw [harg] at htp
      exact htp.2
    · refine ⟨htq.1, ?_⟩
      unfold stnTauQ; simpa using htq.2
    · refine ⟨htb.1, ?_⟩
      unfold stnTauB
      have he_le : Real.exp (((-60 : ℝ) - (-40)) / (30 + 10)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      linarith [htb.2]
    · refine ⟨htc.1, ?_⟩
      unfold stnTauC
      have harg : ((-27 : ℝ) - (-50)) / (20 + 15) = 23 / 35 := by norm_num
      rw [harg] at htc
      exact htc.2
    · refine ⟨htd1.1, ?_⟩
      unfold stnTauD1
      have he_le : Real.exp (((-40 : ℝ) - (-20)) / (15 + 20)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      linarith [htd1.2]
  · intro v p q c d1 d2 ca hp hq hc hd1 hd2 hv
    unfold stnDCa
    have hcoeff1 : 0 ≤ 15 * c ^ 2 * d1 * d2 := by positivity
    have hcoeff2 : 0 ≤ 5 * p ^ 2 * q := by positivity
    have hsum : 15 * c ^ 2 * d1 * d2 * (v - stnECa ca) + 5 * p ^ 2 * q * (v - stnECa ca) ≤ 0 := by
      have : v - stnECa ca ≤ 0 := by linarith
      nlinarith
    linarith
  · intro v
    have ham : 0 < strAlphaM v := mul_pos (by norm_num) (phiPos_pos _)
    have hbm : 0 < strBetaM v := mul_pos (by norm_num) (phiNeg_pos _)
    have hah : 0 < strAlphaH v := mul_pos (by norm_num) (Real.exp_pos _)
    have hbh : 0 < strBetaH v := by unfold strBetaH; positivity
    have han : 0 < strAlphaN v := mul_pos (by norm_num) (phiPos_pos _)
    have hbn : 0 < strBetaN v := mul_pos (by norm_num) (Real.exp_pos _)
    have hap : 0 < strAlphaP v := mul_pos (by norm_num) (phiPos_pos _)
    have hbp : 0 < strBetaP v := mul_pos (by norm_num) (phiNeg_pos _)
    have hp_id : strAlphaP v / (strAlphaP v + strBetaP v) = boltzmannAct (-30) 9 v := by
      unfold strAlphaP strBetaP boltzmannAct
      set x : ℝ := (v + 30) / 9
      have hx_arg : -(v - -30) / 9 = -x := by dsimp [x]; ring
      rw [hx_arg, phiPos_eq_exp_mul_phiNeg x]
      have hpn : phiNeg x ≠ 0 := (phiNeg_pos x).ne'
      have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hden1 : ((28881 : ℝ) / 10000000) * (Real.exp x * phiNeg x) +
          ((28881 : ℝ) / 10000000) * phiNeg x ≠ 0 := by
        have hpos : 0 < ((28881 : ℝ) / 10000000) * phiNeg x * (Real.exp x + 1) := by
          have := phiNeg_pos x
          have := Real.exp_pos x
          positivity
        linarith
      have hden2 : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
      rw [Real.exp_neg]
      field_simp [hpn, he, hden1, hden2]
    have ht := tanh_bounds (v / 4)
    unfold strGGaba
    exact ⟨ham, hbm, hah, hbh, han, hbn, hap, hbp, hp_id, by linarith, by linarith⟩

/-! ### Suite 3: Convex Voltage Invariant Box Theorem from Nernst Reversal Potentials -/

/-- Suite 3 (`FD4`, `FD6`, `FD8`-`FD15`, Tables 2-6):
    General conductance-based convex voltage invariant box theorem and equilibrium convex
    hull characterization, instantiated to exact positively invariant voltage boxes for all
    5 biophysical nuclei: Str MSN (`[-100, 50]`), TH (`[-85, 74]`), GPe/GPi (`[-85, 150]`),
    and STN (`[-90, E_max]` without DBS and `[-90, E_max + I_max/(0.35 + 57 n_0^4)]` with DBS). -/
theorem solution_convex_voltage_invariant_box :
    -- (1) General conductance-based Nernst convex invariant box & equilibrium convex hull
    (∀ {N : ℕ} (C_m g_l E_l E_min E_max I_min I_max I_app : ℝ) (G E : Fin N → ℝ),
      0 < C_m → 0 < g_l →
      E_min ≤ E_l → E_l ≤ E_max →
      (∀ k : Fin N, 0 ≤ G k) →
      (∀ k : Fin N, E_min ≤ E k ∧ E k ≤ E_max) →
      I_min ≤ I_app → I_app ≤ I_max →
      (∀ v : ℝ, v ≤ E_min + min 0 I_min / g_l →
        0 ≤ hhVoltageRhs C_m g_l E_l G E I_app v) ∧
      (∀ v : ℝ, E_max + max 0 I_max / g_l ≤ v →
        hhVoltageRhs C_m g_l E_l G E I_app v ≤ 0) ∧
      (E_min ≤ nernstEquilibrium g_l E_l G E ∧ nernstEquilibrium g_l E_l G E ≤ E_max) ∧
      (∀ v : ℝ, hhVoltageRhs C_m g_l E_l G E 0 v = 0 ↔
        v = nernstEquilibrium g_l E_l G E)) ∧
    -- (2) Str MSN (Table 6): exact Nernst box [-100, 50] mV (independent of g_m >= 0)
    (∀ g_m m h n p G_gaba G_costr : ℝ,
      0 ≤ g_m → 0 ≤ m → 0 ≤ h → 0 ≤ n → 0 ≤ p → 0 ≤ G_gaba → 0 ≤ G_costr →
      (∀ v : ℝ, v ≤ -100 → 0 ≤ strDv g_m v m h n p G_gaba G_costr) ∧
      (∀ v : ℝ, 50 ≤ v → strDv g_m v m h n p G_gaba G_costr ≤ 0)) ∧
    -- (3) TH (Table 2, I_appth = 1.2, g_l = 0.05): exact box [-85, 74] mV
    (∀ h r S_gith : ℝ, 0 ≤ h → h ≤ 1 → 0 ≤ r → 0 ≤ S_gith →
      (∀ v : ℝ, v ≤ -85 → 0 ≤ thDv v h r S_gith) ∧
      (∀ v : ℝ, 74 ≤ v → thDv v h r S_gith ≤ 0)) ∧
    -- (4) GPe & GPi (Tables 3-4, I_app = 3, g_l = 0.1): exact box [-85, 150] mV
    (∀ n h r ca G_exc G_inh : ℝ,
      0 ≤ n → 0 ≤ h → 0 ≤ r → 0 ≤ ca → 0 ≤ G_exc → 0 ≤ G_inh →
      (∀ v : ℝ, v ≤ -85 → 0 ≤ gpDv v n h r ca G_exc G_inh) ∧
      (∀ v : ℝ, 150 ≤ v → gpDv v n h r ca G_exc G_inh ≤ 0)) ∧
    -- (5) STN (Table 5, g_l = 0.35, dynamic E_Ca, DBS current 0 <= I_dbs <= I_max):
    --     lower boundary -90 mV invariant under DBS, upper boundary bounded with K+ tightening
    (∀ m h n p q a b c d1 d2 r E_ca E_max G_exc G_inh I_dbs I_max n0 : ℝ,
      0 ≤ m → 0 ≤ h → 0 ≤ n0 → n0 ≤ n → 0 ≤ p → 0 ≤ q →
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d1 → 0 ≤ d2 → 0 ≤ r →
      0 ≤ G_exc → 0 ≤ G_inh →
      -90 ≤ E_ca → E_ca ≤ E_max → 60 ≤ E_max →
      0 ≤ I_dbs → I_dbs ≤ I_max →
      (∀ v : ℝ, v ≤ -90 → 0 ≤ stnDv v m h n p q a b c d1 d2 r E_ca G_exc G_inh I_dbs) ∧
      (∀ v : ℝ, E_max + I_max / ((7 : ℝ) / 20 + 57 * n0 ^ 4) ≤ v →
        stnDv v m h n p q a b c d1 d2 r E_ca G_exc G_inh I_dbs ≤ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N C_m g_l E_l E_min E_max I_min I_max I_app G E hC hgl hEl1 hEl2 hG hE hI1 hI2
    have hGsum : 0 ≤ ∑ k : Fin N, G k := Finset.sum_nonneg fun k _ => hG k
    have hden : 0 < g_l + ∑ k : Fin N, G k := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      unfold hhVoltageRhs
      apply div_nonneg _ hC.le
      have hmin_le : min 0 I_min ≤ 0 := min_le_left 0 I_min
      have hmin_leI : min 0 I_min ≤ I_app := le_trans (min_le_right 0 I_min) hI1
      have hv_Emin : v ≤ E_min := by
        have : min 0 I_min / g_l ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmin_le hgl.le
        linarith
      have hsum_le : ∑ k : Fin N, G k * (v - E k) ≤ 0 :=
        Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hG k) (by linarith [(hE k).1])
      have hleak : g_l * (v - E_l) ≤ min 0 I_min := by
        have hv2 : g_l * (v - E_min) ≤ min 0 I_min := by
          have := (le_div_iff₀ hgl).mp (show v - E_min ≤ min 0 I_min / g_l by linarith)
          linarith
        nlinarith
      linarith
    · intro v hv
      unfold hhVoltageRhs
      apply div_nonpos_of_nonpos_of_nonneg _ hC.le
      have hmax_ge : 0 ≤ max 0 I_max := le_max_left 0 I_max
      have hmax_geI : I_app ≤ max 0 I_max := le_trans hI2 (le_max_right 0 I_max)
      have hv_Emax : E_max ≤ v := by
        have : 0 ≤ max 0 I_max / g_l := div_nonneg hmax_ge hgl.le
        linarith
      have hsum_ge : 0 ≤ ∑ k : Fin N, G k * (v - E k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hG k) (by linarith [(hE k).2])
      have hleak : max 0 I_max ≤ g_l * (v - E_l) := by
        have hv2 : max 0 I_max ≤ g_l * (v - E_max) := by
          have := (div_le_iff₀ hgl).mp (show max 0 I_max / g_l ≤ v - E_max by linarith)
          linarith
        nlinarith
      linarith
    · unfold nernstEquilibrium
      constructor
      · rw [le_div_iff₀ hden]
        have hsum : ∑ k : Fin N, G k * E_min ≤ ∑ k : Fin N, G k * E k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE k).1 (hG k)
        have hfac : E_min * (g_l + ∑ k : Fin N, G k) =
            g_l * E_min + ∑ k : Fin N, G k * E_min := by
          rw [mul_add, Finset.mul_sum, mul_comm E_min g_l]
          congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        nlinarith
      · rw [div_le_iff₀ hden]
        have hsum : ∑ k : Fin N, G k * E k ≤ ∑ k : Fin N, G k * E_max :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE k).2 (hG k)
        have hfac : E_max * (g_l + ∑ k : Fin N, G k) =
            g_l * E_max + ∑ k : Fin N, G k * E_max := by
          rw [mul_add, Finset.mul_sum, mul_comm E_max g_l]
          congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        nlinarith
    · intro v
      unfold hhVoltageRhs nernstEquilibrium
      have hsum_split : ∑ k : Fin N, G k * (v - E k) =
          v * (∑ k : Fin N, G k) - ∑ k : Fin N, G k * E k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [div_eq_zero_iff]
      simp only [hC.ne', or_false, add_zero, hsum_split]
      constructor
      · intro h0
        rw [eq_div_iff hden.ne']
        linarith
      · intro hv
        have := (eq_div_iff hden.ne').mp hv
        linarith
  · intro g_m m h n p G_gaba G_costr hgm hm hh hn hp hGg hGc
    constructor
    · intro v hv
      unfold strDv
      have h1 : 0 ≤ 80 * n ^ 4 := by positivity
      have h2 : 0 ≤ 100 * m ^ 3 * h := by positivity
      have h3 : 0 ≤ g_m * p := by positivity
      nlinarith
    · intro v hv
      unfold strDv
      have h1 : 0 ≤ 80 * n ^ 4 := by positivity
      have h2 : 0 ≤ 100 * m ^ 3 * h := by positivity
      have h3 : 0 ≤ g_m * p := by positivity
      nlinarith
  · intro h r S_gith hh0 hh1 hr hS
    constructor
    · intro v hv
      unfold thDv
      have h1 : 0 ≤ 5 * (((3 : ℝ) / 4) * (1 - h)) ^ 4 := by positivity
      have h2 : 0 ≤ 3 * (thMInf v) ^ 3 * h := by
        have := (boltzmannAct_bounds (-37) 7 v).1.le
        positivity
      have h3 : 0 ≤ 5 * (thPInf v) ^ 2 * r := by
        have := (boltzmannAct_bounds (-60) (31 / 5) v).1.le
        positivity
      have h4 : 0 ≤ ((14 : ℝ) / 125) * S_gith := by positivity
      nlinarith
    · intro v hv
      unfold thDv
      have h1 : 0 ≤ 5 * (((3 : ℝ) / 4) * (1 - h)) ^ 4 := by positivity
      have h2 : 0 ≤ 3 * (thMInf v) ^ 3 * h := by
        have := (boltzmannAct_bounds (-37) 7 v).1.le
        positivity
      have h3 : 0 ≤ 5 * (thPInf v) ^ 2 * r := by
        have := (boltzmannAct_bounds (-60) (31 / 5) v).1.le
        positivity
      have h4 : 0 ≤ ((14 : ℝ) / 125) * S_gith := by positivity
      nlinarith
  · intro n h r ca G_exc G_inh hn hh hr hca hGe hGi
    have hahp : 0 ≤ gpAhpHill ca := by
      unfold gpAhpHill; exact div_nonneg hca (by linarith)
    constructor
    · intro v hv
      unfold gpDv
      have h1 : 0 ≤ 30 * n ^ 4 := by positivity
      have h2 : 0 ≤ 120 * (gpMInf v) ^ 3 * h := by
        have := (boltzmannAct_bounds (-37) 10 v).1.le
        positivity
      have h3 : 0 ≤ ((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r := by
        have := (boltzmannAct_bounds (-57) 2 v).1.le
        positivity
      have h4 : 0 ≤ ((3 : ℝ) / 20) * (gpSInf v) ^ 2 := by positivity
      nlinarith
    · intro v hv
      unfold gpDv
      have h1 : 0 ≤ 30 * n ^ 4 := by positivity
      have h2 : 0 ≤ 120 * (gpMInf v) ^ 3 * h := by
        have := (boltzmannAct_bounds (-37) 10 v).1.le
        positivity
      have h3 : 0 ≤ ((1 : ℝ) / 2) * (gpAInf v) ^ 3 * r := by
        have := (boltzmannAct_bounds (-57) 2 v).1.le
        positivity
      have h4 : 0 ≤ ((3 : ℝ) / 20) * (gpSInf v) ^ 2 := by positivity
      nlinarith
  · intro m h n p q a b c d1 d2 r E_ca E_max G_exc G_inh I_dbs I_max n0
      hm hh hn0 hnn hp hq ha hb hc hd1 hd2 hr hGe hGi hElo hEhi h60 hId0 hIdhi
    have hn_nonneg : 0 ≤ n := le_trans hn0 hnn
    constructor
    · intro v hv
      unfold stnDv
      have h1 : 0 ≤ 49 * m ^ 3 * h := by positivity
      have h2 : 0 ≤ 57 * n ^ 4 := by positivity
      have h3 : 0 ≤ 5 * p ^ 2 * q := by positivity
      have h4 : 0 ≤ 1 * r ^ 2 := by positivity
      have h5 : 0 ≤ 5 * a ^ 2 * b := by positivity
      have h6 : 0 ≤ 15 * c ^ 2 * d1 * d2 := by positivity
      nlinarith
    · intro v hv
      unfold stnDv
      have hGpos : 0 < (7 : ℝ) / 20 + 57 * n0 ^ 4 := by positivity
      have hImax_nn : 0 ≤ I_max := le_trans hId0 hIdhi
      have hv_ge_Emax : E_max ≤ v := by
        have : 0 ≤ I_max / ((7 : ℝ) / 20 + 57 * n0 ^ 4) := div_nonneg hImax_nn hGpos.le
        linarith
      have hnpow : n0 ^ 4 ≤ n ^ 4 := pow_le_pow_left₀ hn0 hnn 4
      have hmul_v : I_max ≤ ((7 : ℝ) / 20 + 57 * n0 ^ 4) * (v - E_max) := by
        have := (div_le_iff₀ hGpos).mp (show I_max / ((7 : ℝ) / 20 + 57 * n0 ^ 4) ≤ v - E_max by
          linarith)
        linarith
      have h1 : 0 ≤ 49 * m ^ 3 * h * (v - 60) :=
        mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ 5 * p ^ 2 * q * (v - E_ca) :=
        mul_nonneg (by positivity) (by linarith)
      have h4 : 0 ≤ 1 * r ^ 2 * (v - (-90)) :=
        mul_nonneg (by positivity) (by linarith)
      have h5 : 0 ≤ 5 * a ^ 2 * b * (v - (-90)) :=
        mul_nonneg (by positivity) (by linarith)
      have h6 : 0 ≤ 15 * c ^ 2 * d1 * d2 * (v - E_ca) :=
        mul_nonneg (by positivity) (by linarith)
      have h7 : 0 ≤ G_exc * (v - 0) := mul_nonneg hGe (by linarith)
      have h8 : 0 ≤ G_inh * (v - (-85)) := mul_nonneg hGi (by linarith)
      have hlk1 : ((7 : ℝ) / 20) * (v - E_max) ≤ ((7 : ℝ) / 20) * (v - (-60)) := by linarith
      have hlk2 : 57 * n0 ^ 4 * (v - E_max) ≤ 57 * n ^ 4 * (v - (-90)) := by
        have ha1 : 57 * n0 ^ 4 * (v - E_max) ≤ 57 * n ^ 4 * (v - E_max) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have ha2 : 57 * n ^ 4 * (v - E_max) ≤ 57 * n ^ 4 * (v - (-90)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith

/-! ### Suite 4: Bi-Exponential & Alpha Synaptic Kernels + Verbatim Erratum 2 -/

/-- Suite 4 (`FD2`, `FD5`, `FD7`, `P39`, Tables 2-10):
    Exact analytics for the bi-exponential synapse (`t_p`, closed-form normalization `f > 1`,
    closed-form `AUC`, global bounds `[0, g_bar]`), plus **Verbatim Erratum 2**:
    (2a) unnormalized alpha peak `max S_alpha = g_bar / e < (37/100) g_bar < g_bar` (missing
    factor `e`) and exact normalized repair `alphaSynNormCausal`,
    (2b) pre-delay negativity `S(t) < 0` for all `t < t_d` in verbatim `FD2` and `FD7`, and
    (2c) double-counted maximal conductance dimensional mismatch plus `P39` capacitance unit
    error (`uA/cm^2 != uF/cm^2`). -/
theorem solution_synaptic_kernels_and_erratum2 :
    -- (1) Bi-exponential synapse exact peak, normalization, AUC & global [0, g_bar] bounds
    (∀ g_bar tau_r tau_d t_d : ℝ, 0 < g_bar → 0 < tau_r → tau_r < tau_d →
      0 < biexpDeltaTp tau_r tau_d ∧
      Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) / tau_d =
        Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r)) / tau_r ∧
      1 < biexpNormFactor tau_r tau_d ∧
      biexpNormFactor tau_r tau_d =
        (tau_d / (tau_d - tau_r)) * Real.exp (biexpDeltaTp tau_r tau_d / tau_d) ∧
      biexpAUC g_bar tau_r tau_d =
        g_bar * tau_d * Real.exp (biexpDeltaTp tau_r tau_d / tau_d) ∧
      biexpSynVerbatim g_bar tau_r tau_d t_d (biexpTp t_d tau_r tau_d) = g_bar ∧
      (∀ t : ℝ, t_d ≤ t →
        0 ≤ biexpSynVerbatim g_bar tau_r tau_d t_d t ∧
        biexpSynVerbatim g_bar tau_r tau_d t_d t ≤ g_bar) ∧
      (∀ t : ℝ, 0 ≤ biexpSynCausal g_bar tau_r tau_d t_d t ∧
        biexpSynCausal g_bar tau_r tau_d t_d t ≤ g_bar)) ∧
    -- (2) Verbatim Erratum 2a: unnormalized alpha synapse FD2 peaks at g_bar / e < 0.37 g_bar
    (∀ g_bar tau t_d : ℝ, 0 < g_bar → 0 < tau →
      alphaSynVerbatim g_bar tau t_d (t_d + tau) = g_bar * Real.exp (-1) ∧
      g_bar * Real.exp (-1) < (37 / 100 : ℝ) * g_bar ∧
      (∀ t : ℝ, t_d ≤ t →
        0 ≤ alphaSynVerbatim g_bar tau t_d t ∧
        alphaSynVerbatim g_bar tau t_d t ≤ g_bar * Real.exp (-1)) ∧
      alphaSynNormCausal g_bar tau t_d (t_d + tau) = g_bar ∧
      (∀ t : ℝ, 0 ≤ alphaSynNormCausal g_bar tau t_d t ∧
        alphaSynNormCausal g_bar tau t_d t ≤ g_bar)) ∧
    -- (3) Verbatim Erratum 2b: pre-delay negativity (t < t_d) in BOTH verbatim FD2 and FD7
    (∀ g_bar tau tau_r tau_d t_d t : ℝ,
      0 < g_bar → 0 < tau → 0 < tau_r → tau_r < tau_d → t < t_d →
      alphaSynVerbatim g_bar tau t_d t < 0 ∧
      biexpSynVerbatim g_bar tau_r tau_d t_d t < 0) ∧
    -- (4) Verbatim Erratum 2c: conductance double-counting & P39 membrane capacitance unit error
    (PhysDim.mul (PhysDim.mul dimCond dimCond) dimVoltage ≠ dimCurrent ∧
     dimCurrent ≠ dimCapacitanceTrue ∧
     ∀ g_conn g_bar : ℝ, 0 < g_conn → 0 < g_bar → g_bar ≤ 1 →
       g_conn * (g_bar * Real.exp (-1)) < (37 / 100 : ℝ) * g_conn) := by
  have he_inv : Real.exp (-1) < (37 : ℝ) / 100 := by
    rw [Real.exp_neg]
    have he1 : (271828 : ℝ) / 100000 < Real.exp 1 := exp_one_gt_271828
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g_bar tau_r tau_d t_d hg hr hlt
    have hd : 0 < tau_d := by linarith
    have hf1 : 1 < biexpNormFactor tau_r tau_d := biexp_norm_factor_gt_one hr hlt
    have hratio := biexp_peak_ratio hr hlt
    have hpeak_val : biexpSynVerbatim g_bar tau_r tau_d t_d (biexpTp t_d tau_r tau_d) = g_bar := by
      unfold biexpSynVerbatim biexpNormFactor biexpTp
      have hsub : t_d + biexpDeltaTp tau_r tau_d - t_d = biexpDeltaTp tau_r tau_d := by ring
      rw [hsub]
      have hden_pos : 0 < Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
          Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r)) := by
        rw [hratio]
        have h1 : (tau_r / tau_d) < 1 := (div_lt_one hd).mpr hlt
        have he : 0 < Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) := Real.exp_pos _
        nlinarith
      field_simp [hden_pos.ne']
    have h_ge : ∀ t : ℝ, t_d ≤ t →
        0 ≤ biexpSynVerbatim g_bar tau_r tau_d t_d t ∧
        biexpSynVerbatim g_bar tau_r tau_d t_d t ≤ g_bar := by
      intro t ht
      have hu : 0 ≤ t - t_d := by linarith
      unfold biexpSynVerbatim
      constructor
      · have harg : -((t - t_d) / tau_r) ≤ -((t - t_d) / tau_d) := by
          have : (t - t_d) / tau_d ≤ (t - t_d) / tau_r := by
            rcases eq_or_lt_of_le hu with h0 | hupos
            · rw [← h0]; simp
            · exact (div_le_div_iff_of_pos_left hupos hd hr).mpr hlt.le
          linarith
        have hdiff : 0 ≤ Real.exp (-((t - t_d) / tau_d)) - Real.exp (-((t - t_d) / tau_r)) := by
          linarith [Real.exp_le_exp.mpr harg]
        exact mul_nonneg (mul_nonneg hg.le (by linarith)) hdiff
      · have hle := biexp_diff_le_peak (u := t - t_d) hr hlt
        have hmul : g_bar * biexpNormFactor tau_r tau_d *
            (Real.exp (-((t - t_d) / tau_d)) - Real.exp (-((t - t_d) / tau_r))) ≤
            g_bar * biexpNormFactor tau_r tau_d *
            (Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
              Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r))) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hg.le (by linarith))
        have hrhs : g_bar * biexpNormFactor tau_r tau_d *
            (Real.exp (-(biexpDeltaTp tau_r tau_d / tau_d)) -
              Real.exp (-(biexpDeltaTp tau_r tau_d / tau_r))) = g_bar := by
          have := hpeak_val
          unfold biexpSynVerbatim biexpTp at this
          simpa using this
        linarith
    refine ⟨biexp_deltaTp_pos hr hlt, ?_, hf1,
            biexp_norm_factor_closed hr hlt, biexp_auc_closed hr hlt, hpeak_val, h_ge, ?_⟩
    · rw [hratio]; field_simp [hr.ne', hd.ne']
    · intro t
      unfold biexpSynCausal
      split_ifs with ht
      · exact ⟨le_refl 0, hg.le⟩
      · exact h_ge t (not_lt.mp ht)
  · intro g_bar tau t_d hg htau
    have hu_le : ∀ u : ℝ, u * Real.exp (-u) ≤ Real.exp (-1) := by
      intro u
      have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      have he : 0 < Real.exp (-u) := Real.exp_pos (-u)
      have hmul : u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 he.le
      rw [← Real.exp_add] at hmul
      have harg : u - 1 + -u = -1 := by ring
      rwa [harg] at hmul
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold alphaSynVerbatim
      have h1 : (t_d + tau - t_d) / tau = 1 := by field_simp [htau.ne']; ring
      rw [h1]; ring
    · nlinarith
    · intro t ht
      unfold alphaSynVerbatim
      have hu : 0 ≤ (t - t_d) / tau := div_nonneg (by linarith) htau.le
      constructor
      · exact mul_nonneg (mul_nonneg hg.le hu) (Real.exp_pos _).le
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu_le ((t - t_d) / tau)) hg.le
    · unfold alphaSynNormCausal
      rw [if_neg (by linarith)]
      have h1 : (t_d + tau - t_d) / tau = 1 := by field_simp [htau.ne']; ring
      rw [h1]; simp
    · intro t
      unfold alphaSynNormCausal
      split_ifs with ht
      · exact ⟨le_refl 0, hg.le⟩
      · have ht' : t_d ≤ t := not_lt.mp ht
        have hu : 0 ≤ (t - t_d) / tau := div_nonneg (by linarith) htau.le
        constructor
        · exact mul_nonneg (mul_nonneg hg.le hu) (Real.exp_pos _).le
        · have h1 : ((t - t_d) / tau) * Real.exp (1 - (t - t_d) / tau) ≤ 1 := by
            have hle := hu_le ((t - t_d) / tau)
            have he1 : 0 < Real.exp 1 := Real.exp_pos 1
            have hmul := mul_le_mul_of_nonneg_right hle he1.le
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
            have ha1 : -((t - t_d) / tau) + 1 = 1 - (t - t_d) / tau := by ring
            have ha2 : (-1 : ℝ) + 1 = 0 := by ring
            rw [ha1, ha2, Real.exp_zero] at hmul
            exact hmul
          rw [mul_assoc]
          have := mul_le_mul_of_nonneg_left h1 hg.le
          linarith
  · intro g_bar tau tau_r tau_d t_d t hg htau hr hlt ht
    have hd : 0 < tau_d := by linarith
    have hf : 0 < biexpNormFactor tau_r tau_d := by linarith [biexp_norm_factor_gt_one hr hlt]
    constructor
    · unfold alphaSynVerbatim
      have hu : (t - t_d) / tau < 0 := div_neg_of_neg_of_pos (by linarith) htau
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg hu) (Real.exp_pos _)
    · unfold biexpSynVerbatim
      have hpos_dt : 0 < t_d - t := by linarith
      have harg : -((t - t_d) / tau_d) < -((t - t_d) / tau_r) := by
        have h1 : (t_d - t) / tau_d < (t_d - t) / tau_r :=
          (div_lt_div_iff_of_pos_left hpos_dt hd hr).mpr hlt
        have heq1 : -((t - t_d) / tau_d) = (t_d - t) / tau_d := by ring
        have heq2 : -((t - t_d) / tau_r) = (t_d - t) / tau_r := by ring
        linarith
      have hdiff : Real.exp (-((t - t_d) / tau_d)) - Real.exp (-((t - t_d) / tau_r)) < 0 := by
        linarith [Real.exp_lt_exp.mpr harg]
      exact mul_neg_of_pos_of_neg (mul_pos hg hf) hdiff
  · refine ⟨by decide, by decide, ?_⟩
    intro g_conn g_bar hgc hgb hgb1
    have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have h1 : g_bar * Real.exp (-1) ≤ Real.exp (-1) := by nlinarith
    have h2 : g_bar * Real.exp (-1) < (37 : ℝ) / 100 := by linarith
    calc g_conn * (g_bar * Real.exp (-1)) < g_conn * ((37 : ℝ) / 100) :=
          mul_lt_mul_of_pos_left h2 hgc
      _ = (37 / 100 : ℝ) * g_conn := by ring

/-! ### Suite 5: Verbatim Erratum 1 (STN Calcium-Gating Voltage-Substitution Bug & Repair) -/

/-- Suite 5 (`P9`, `FD14`, Table 5 `M83`, `M90`, `M80`, `M91`):
    Proves **Verbatim Erratum 1** — Table 5's `r_inf` (`M83`) and `d2_inf` (`M90`) substitute
    membrane voltage `v_STN` (plus flipped threshold signs) for intracellular calcium `[Ca]_i`:
    (1a) `M83` overflows IEEE-754 float64 at resting `v = -60 mV` (`exp(747.875)`), collapses
    to `< exp(-247)` across all subthreshold voltages `v <= -20 mV`, and switches as a
    razor-thin step at `v = -0.17 mV` completely independent of `[Ca]_i` (contradicting
    Section 2.3);
    (1b) `M90` overflows IEEE-754 float64 at spike peak `v = +20 mV` (`exp(1005)`), collapsing
    to `< exp(-1005)` while staying `> 1 - exp(-245)` for `v <= -5 mV`;
    (2) Repaired Otsuka et al. (2004) calcium-dependent gates restore strict monotone `[Ca]_i`
    activation (`1/9 < r_inf(0.005) < 1/8`, `r_inf(0.17) = 1/2`, `r_inf(0.3) > 4/5`) and
    strict monotone `[Ca]_i` inactivation (`d2_inf(0.005) > 99/100`, `d2_inf(0.1) = 1/2`,
    `d2_inf(0.3) < 1/10000`);
    (3) STN Nernst potential `E_Ca([Ca]_i) = 12.84 ln(2000/[Ca]_i)` is strictly decreasing in
    `[Ca]_i > 0` and satisfies `165 < E_Ca(0.005) < 166 mV`. -/
theorem solution_stn_calcium_erratum1_and_repair :
    -- (1a) Verbatim M83 overflow & subthreshold collapse
    (-((-60 : ℝ) + 17 / 100) / (2 / 25) = 5983 / 8 ∧
     (710 : ℝ) < 5983 / 8 ∧
     0 < stnRInfVerbatim (-60) ∧ stnRInfVerbatim (-60) < Real.exp (-747) ∧
     (∀ v : ℝ, v ≤ -20 → stnRInfVerbatim v < Real.exp (-247)) ∧
     (∀ v : ℝ, 5 ≤ v → 1 - Real.exp (-64) < stnRInfVerbatim v ∧ stnRInfVerbatim v < 1) ∧
     stnRInfVerbatim (-17 / 100) = 1 / 2) ∧
    -- (1b) Verbatim M90 overflow & spike-peak collapse
    (((20 : ℝ) + 1 / 10) / (1 / 50) = 1005 ∧
     (710 : ℝ) < 1005 ∧
     0 < stnD2InfVerbatim 20 ∧ stnD2InfVerbatim 20 < Real.exp (-1005) ∧
     (∀ v : ℝ, v ≤ -5 → 1 - Real.exp (-245) < stnD2InfVerbatim v ∧ stnD2InfVerbatim v < 1) ∧
     stnD2InfVerbatim (-1 / 10) = 1 / 2) ∧
    -- (2) Repaired Otsuka et al. (2004) calcium-dependent activation r_inf([Ca]_i)
    ((∀ ca : ℝ, 0 < stnRInfRepaired ca ∧ stnRInfRepaired ca < 1) ∧
     StrictMono stnRInfRepaired ∧
     stnRInfRepaired (17 / 100) = 1 / 2 ∧
     (1 : ℝ) / 9 < stnRInfRepaired stnCaInit ∧ stnRInfRepaired stnCaInit < 1 / 8 ∧
     (4 : ℝ) / 5 < stnRInfRepaired (3 / 10)) ∧
    -- (3) Repaired Otsuka et al. (2004) calcium-dependent inactivation d2_inf([Ca]_i)
    ((∀ ca : ℝ, 0 < stnD2InfRepaired ca ∧ stnD2InfRepaired ca < 1) ∧
     StrictAnti stnD2InfRepaired ∧
     stnD2InfRepaired (1 / 10) = 1 / 2 ∧
     (99 : ℝ) / 100 < stnD2InfRepaired stnCaInit ∧
     stnD2InfRepaired (3 / 10) < 1 / 10000) ∧
    -- (4) STN Nernst potential E_Ca([Ca]_i) strict anti-monotonicity & initial value in (165, 166)
    ((∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → stnECa c2 < stnECa c1) ∧
     165 < stnECa stnCaInit ∧ stnECa stnCaInit < 166) := by
  have inv_one_add_exp_lt : ∀ x : ℝ, 1 / (1 + Real.exp x) < Real.exp (-x) := by
    intro x
    have he : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg, ← one_div]
    exact div_lt_div_of_pos_left zero_lt_one he (by linarith)
  have one_sub_inv_one_add_exp : ∀ x : ℝ, 1 - Real.exp x < 1 / (1 + Real.exp x) := by
    intro x
    have he : 0 < Real.exp x := Real.exp_pos x
    have hden : 0 < 1 + Real.exp x := by linarith
    rw [lt_div_iff₀ hden]
    nlinarith [sq_pos_of_pos he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · unfold stnRInfVerbatim; positivity
    · unfold stnRInfVerbatim
      have h1 := inv_one_add_exp_lt (-((-60 : ℝ) + 17 / 100) / (2 / 25))
      have h2 : Real.exp (-(-((-60 : ℝ) + 17 / 100) / (2 / 25))) < Real.exp (-747) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
    · intro v hv
      unfold stnRInfVerbatim
      have h1 := inv_one_add_exp_lt (-(v + 17 / 100) / (2 / 25))
      have h2 : Real.exp (-(-(v + 17 / 100) / (2 / 25))) < Real.exp (-247) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    · intro v hv
      unfold stnRInfVerbatim
      have h1 := one_sub_inv_one_add_exp (-(v + 17 / 100) / (2 / 25))
      have h2 : Real.exp (-(v + 17 / 100) / (2 / 25)) < Real.exp (-64) :=
        Real.exp_lt_exp.mpr (by linarith)
      have he : 0 < Real.exp (-(v + 17 / 100) / (2 / 25)) := Real.exp_pos _
      exact ⟨by linarith, (div_lt_one (by linarith)).mpr (by linarith)⟩
    · unfold stnRInfVerbatim
      have h0 : -((-17 / 100 : ℝ) + 17 / 100) / (2 / 25) = 0 := by norm_num
      rw [h0, Real.exp_zero]; norm_num
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · unfold stnD2InfVerbatim; positivity
    · unfold stnD2InfVerbatim
      have h1 := inv_one_add_exp_lt (((20 : ℝ) + 1 / 10) / (1 / 50))
      have harg : -(((20 : ℝ) + 1 / 10) / (1 / 50)) = -1005 := by norm_num
      rwa [harg] at h1
    · intro v hv
      unfold stnD2InfVerbatim
      have h1 := one_sub_inv_one_add_exp ((v + 1 / 10) / (1 / 50))
      have h2 : Real.exp ((v + 1 / 10) / (1 / 50)) ≤ Real.exp (-245) :=
        Real.exp_le_exp.mpr (by linarith)
      have he : 0 < Real.exp ((v + 1 / 10) / (1 / 50)) := Real.exp_pos _
      exact ⟨by linarith, (div_lt_one (by linarith)).mpr (by linarith)⟩
    · unfold stnD2InfVerbatim
      have h0 : ((-1 / 10 : ℝ) + 1 / 10) / (1 / 50) = 0 := by norm_num
      rw [h0, Real.exp_zero]; norm_num
  · have hrep_eq : stnRInfRepaired = boltzmannAct (17 / 100) (2 / 25) := rfl
    refine ⟨fun ca => boltzmannAct_bounds (17 / 100) (2 / 25) ca,
            boltzmannAct_strictMono (by norm_num), ?_, ?_, ?_, ?_⟩
    · unfold stnRInfRepaired
      have h0 : -((17 / 100 : ℝ) - 17 / 100) / (2 / 25) = 0 := by norm_num
      rw [h0, Real.exp_zero]; norm_num
    · unfold stnRInfRepaired stnCaInit
      have harg : -((1 / 200 : ℝ) - 17 / 100) / (2 / 25) = (2 : ℝ) + 1 / 16 := by norm_num
      rw [harg, Real.exp_add]
      have he2 : Real.exp (2 : ℝ) < ((271829 : ℝ) / 100000) ^ 2 := by
        simpa using exp_nat_lt 2 (by norm_num)
      have he16 : Real.exp ((1 : ℝ) / 16) ≤ 16 / 15 := by
        have h := exp_le_inv_one_sub (x := (1 : ℝ) / 16) (by norm_num)
        linarith
      have hprod : Real.exp (2 : ℝ) * Real.exp ((1 : ℝ) / 16) < 8 := by
        have hpos : 0 < Real.exp (2 : ℝ) := Real.exp_pos 2
        have hpos2 : 0 < Real.exp ((1 : ℝ) / 16) := Real.exp_pos _
        nlinarith
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · unfold stnRInfRepaired stnCaInit
      have harg : -((1 / 200 : ℝ) - 17 / 100) / (2 / 25) = (2 : ℝ) + 1 / 16 := by norm_num
      rw [harg, Real.exp_add]
      have he2 : ((271828 : ℝ) / 100000) ^ 2 < Real.exp (2 : ℝ) := by
        simpa using exp_nat_gt 2 (by norm_num)
      have he16 : (1 : ℝ) < Real.exp ((1 : ℝ) / 16) :=
        Real.one_lt_exp_iff.mpr (by norm_num)
      have hprod : 7 < Real.exp (2 : ℝ) * Real.exp ((1 : ℝ) / 16) := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · unfold stnRInfRepaired
      have harg : -((3 / 10 : ℝ) - 17 / 100) / (2 / 25) = -(13 / 8 : ℝ) := by norm_num
      rw [harg, Real.exp_neg]
      have hpos : 0 < Real.exp (13 / 8 : ℝ) := Real.exp_pos _
      have hgt : (4 : ℝ) < Real.exp (13 / 8 : ℝ) := by
        have h1 : (13 / 8 : ℝ) = (1 : ℝ) + 5 / 8 := by norm_num
        rw [h1, Real.exp_add]
        have he1 := exp_one_gt_271828
        have he58 : 1 + (5 / 8 : ℝ) + (5 / 8 : ℝ) ^ 2 / 2 ≤ Real.exp (5 / 8 : ℝ) :=
          one_add_quad_le_exp (by norm_num)
        nlinarith
      have hinv : (Real.exp (13 / 8 : ℝ))⁻¹ < 1 / 4 := by
        rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
  · refine ⟨fun ca => boltzmannInact_bounds (1 / 10) (1 / 50) ca,
            boltzmannInact_strictAnti (by norm_num), ?_, ?_, ?_⟩
    · unfold stnD2InfRepaired
      have h0 : ((1 / 10 : ℝ) - 1 / 10) / (1 / 50) = 0 := by norm_num
      rw [h0, Real.exp_zero]; norm_num
    · unfold stnD2InfRepaired stnCaInit
      have harg : ((1 / 200 : ℝ) - 1 / 10) / (1 / 50) = -((4 : ℝ) + 3 / 4) := by norm_num
      rw [harg, Real.exp_neg, Real.exp_add]
      have he4 : ((271828 : ℝ) / 100000) ^ 4 < Real.exp (4 : ℝ) := by
        simpa using exp_nat_gt 4 (by norm_num)
      have he34 : 1 + (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2 / 2 ≤ Real.exp (3 / 4 : ℝ) :=
        one_add_quad_le_exp (by norm_num)
      have hprod : 100 < Real.exp (4 : ℝ) * Real.exp (3 / 4 : ℝ) := by nlinarith
      have hpos : 0 < Real.exp (4 : ℝ) * Real.exp (3 / 4 : ℝ) := by positivity
      have hinv : (Real.exp (4 : ℝ) * Real.exp (3 / 4 : ℝ))⁻¹ < 1 / 100 := by
        rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · unfold stnD2InfRepaired
      have harg : ((3 / 10 : ℝ) - 1 / 10) / (1 / 50) = (10 : ℝ) := by norm_num
      rw [harg]
      have he10 : ((271828 : ℝ) / 100000) ^ 10 < Real.exp (10 : ℝ) := by
        simpa using exp_nat_gt 10 (by norm_num)
      have hgt : (10000 : ℝ) < Real.exp (10 : ℝ) := by
        have : (10000 : ℝ) < ((271828 : ℝ) / 100000) ^ 10 := by norm_num
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro c1 c2 hc1 hlt
      unfold stnECa
      have hc2 : 0 < c2 := by linarith
      have hrat : 2000 / c2 < 2000 / c1 := div_lt_div_of_pos_left (by norm_num) hc1 hlt
      have hlog : Real.log (2000 / c2) < Real.log (2000 / c1) :=
        Real.log_lt_log (div_pos (by norm_num) hc2) hrat
      linarith
    · unfold stnECa stnCaInit
      have hval : (2000 : ℝ) / (1 / 200) = 400000 := by norm_num
      rw [hval]
      have hlog_gt : (1286 : ℝ) / 100 < Real.log 400000 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have harg : (1286 : ℝ) / 100 = (13 : ℝ) - 14 / 100 := by norm_num
        rw [harg, Real.exp_sub]
        have he13 : Real.exp (13 : ℝ) < ((271829 : ℝ) / 100000) ^ 13 := by
          simpa using exp_nat_lt 13 (by norm_num)
        have he14 : (114 : ℝ) / 100 ≤ Real.exp (14 / 100 : ℝ) := by
          linarith [Real.add_one_le_exp (14 / 100 : ℝ)]
        rw [div_lt_iff₀ (Real.exp_pos _)]
        have hnum : ((271829 : ℝ) / 100000) ^ 13 < 400000 * ((114 : ℝ) / 100) := by norm_num
        nlinarith
      linarith
    · unfold stnECa stnCaInit
      have hval : (2000 : ℝ) / (1 / 200) = 400000 := by norm_num
      rw [hval]
      have hlog_lt : Real.log 400000 < (1292 : ℝ) / 100 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have harg : (1292 : ℝ) / 100 = (13 : ℝ) - 8 / 100 := by norm_num
        rw [harg, Real.exp_sub]
        have he13 : ((271828 : ℝ) / 100000) ^ 13 < Real.exp (13 : ℝ) := by
          simpa using exp_nat_gt 13 (by norm_num)
        have he08 : Real.exp (8 / 100 : ℝ) ≤ 25 / 23 := by
          have h := exp_le_inv_one_sub (x := (8 : ℝ) / 100) (by norm_num)
          linarith
        rw [lt_div_iff₀ (Real.exp_pos _)]
        have hnum : 400000 * ((25 : ℝ) / 23) < ((271828 : ℝ) / 100000) ^ 13 := by norm_num
        nlinarith
      linarith

/-! ### Suite 6: Verbatim Erratum 3 (Five Text-vs-Table & Inter-Table Contradictions) -/

/-- Suite 6 (`P8`-`P12`, `FD5`, `FD15`, Tables 1, 3-6):
    Quantitative proofs of all five self-contained parameter/model contradictions in
    `PMC4975943.xml`:
    (3a) GPe->STN `tau_r, tau_d` mismatch (`P9`: `(1.1, 7.8)` vs Table 5: `(0.4, 7.7)`),
         shifting time-to-peak by `> 2x`, `f` by `> 5/4`, and `AUC` by `> 11/10`;
    (3b) STN->GPi Table 4 alpha (`tau = 5`) vs STN->GPe Table 3 bi-exponential (`0.4, 2.5`)
         mismatch (`> 5x` slower peak, `> 2.5x` smaller peak, `> 6/5` larger AUC), plus
         STN->GPe vs CTX->STN AMPA mismatch (`P11` claims identical);
    (3c) CTX->STN AMPA/NMDA ratio `50:1` peak and `> 7/4` integrated conductance (contradicting
         `P9` ratio `1:1`) plus connectivity `10 CTX -> 1 XTN` vs `2 CTX -> 1 STN`;
    (3d) Str recurrent GABA exponential `FD5` vs continuous ODE `FD15` with omitted `tau_i`
         (proving strict dependence on omitted `tau_i`: `10/11 < 26/27` at `v = 0`);
    (3e) dStr->GPi delay `4 ms` (Table 1) vs `5 ms` (Table 4), shifting `closedLoopDirect`
         from `19.7` to `20.7 ms` while preserving strict Nambu center-surround ordering. -/
theorem solution_synaptic_table_contradictions_erratum3 :
    -- (3a) GPe->STN P9 (1.1, 7.8) vs Table 5 (0.4, 7.7)
    (2 * biexpDeltaTp (2 / 5) (77 / 10) < biexpDeltaTp (11 / 10) (78 / 10) ∧
     (5 : ℝ) / 4 * biexpNormFactor (2 / 5) (77 / 10) < biexpNormFactor (11 / 10) (78 / 10) ∧
     (11 : ℝ) / 10 * biexpAUC (3 / 10) (2 / 5) (77 / 10) < biexpAUC (3 / 10) (11 / 10) (78 / 10)) ∧
    -- (3b) STN->GPi Table 4 alpha vs STN->GPe Table 3 bi-exp, plus CTX->STN AMPA mismatch
    (5 * biexpDeltaTp (2 / 5) (5 / 2) < 5 ∧
     (5 : ℝ) / 2 * alphaSynVerbatim (43 / 100) 5 0 5 <
       biexpSynVerbatim (43 / 100) (2 / 5) (5 / 2) 0 (biexpTp 0 (2 / 5) (5 / 2)) ∧
     (6 : ℝ) / 5 * biexpAUC (43 / 100) (2 / 5) (5 / 2) < alphaVerbatimAUC (43 / 100) 5 ∧
     biexpDeltaTp (2 / 5) (5 / 2) < biexpDeltaTp (1 / 2) (249 / 100)) ∧
    -- (3c) CTX->STN AMPA/NMDA ratio (50:1 peak, > 7/4 AUC, contradicting P9 ratio 1) & 10 != 2
    (((3 : ℝ) / 20) / ((3 : ℝ) / 1000) = 50 ∧
     (7 : ℝ) / 4 * (((3 : ℝ) / 1000) * biexpAUC (43 / 100) 2 90) <
       ((3 : ℝ) / 20) * biexpAUC (43 / 100) (1 / 2) (249 / 100) ∧
     (10 : ℕ) ≠ 2) ∧
    -- (3d) Str GABA FD15 strict dependence on omitted tau_i vs FD5 exponential decay
    ((∀ v tau1 tau2 : ℝ, 0 < tau1 → tau1 < tau2 → strGabaSInf v tau1 < strGabaSInf v tau2) ∧
     strGabaSInf 0 5 = 10 / 11 ∧ strGabaSInf 0 13 = 26 / 27 ∧
     (∀ g_bar tau t_d t : ℝ, 0 < g_bar → 0 < tau → t_d < t →
       expSynCausal g_bar tau t_d t < expSynCausal g_bar tau t_d t_d)) ∧
    -- (3e) dStr->GPi Table 1 (4 ms) vs Table 4 (5 ms) & Nambu center-surround latency ordering
    (table1Delays.dstr_gpi ≠ table4Delays.dstr_gpi ∧
     closedLoopDirect table1Delays = 197 / 10 ∧
     closedLoopDirect table4Delays = 207 / 10 ∧
     closedLoopHyperdirect table1Delays = 18 ∧
     closedLoopIndirect table1Delays = 262 / 10 ∧
     stnGpeRoundTrip table1Delays = 6 ∧
     latencyHyperdirect table1Delays < latencyDirect table1Delays ∧
     latencyDirect table1Delays < latencyShortIndirect table1Delays ∧
     latencyShortIndirect table1Delays < latencyLongIndirect table1Delays ∧
     latencyHyperdirect table4Delays < latencyDirect table4Delays ∧
     latencyDirect table4Delays < latencyShortIndirect table4Delays ∧
     latencyShortIndirect table4Delays < latencyLongIndirect table4Delays) := by
  -- Elementary log bounds using exp_one_gt_271828, exp_one_lt_271829 & Taylor/inv bounds
  have hlog_78_11_gt : (1955 : ℝ) / 1000 < Real.log ((78 / 10 : ℝ) / (11 / 10)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have harg : (1955 : ℝ) / 1000 = (2 : ℝ) - 45 / 1000 := by norm_num
    rw [harg, Real.exp_sub]
    have he2 : Real.exp (2 : ℝ) < ((271829 : ℝ) / 100000) ^ 2 := by
      simpa using exp_nat_lt 2 (by norm_num)
    have he045 : 1 + (45 / 1000 : ℝ) + (45 / 1000 : ℝ) ^ 2 / 2 ≤ Real.exp (45 / 1000 : ℝ) :=
      one_add_quad_le_exp (by norm_num)
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have hnum : ((271829 : ℝ) / 100000) ^ 2 <
        ((78 / 10 : ℝ) / (11 / 10)) * (1 + (45 / 1000 : ℝ) + (45 / 1000 : ℝ) ^ 2 / 2) := by
      norm_num
    nlinarith
  have hlog_77_4_lt : Real.log ((77 / 10 : ℝ) / (2 / 5)) < (296 : ℝ) / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have harg : (296 : ℝ) / 100 = (3 : ℝ) - 4 / 100 := by norm_num
    rw [harg, Real.exp_sub]
    have he3 : ((271828 : ℝ) / 100000) ^ 3 < Real.exp (3 : ℝ) := by
      simpa using exp_nat_gt 3 (by norm_num)
    have he04 : Real.exp (4 / 100 : ℝ) ≤ 25 / 24 := by
      have h := exp_le_inv_one_sub (x := (4 : ℝ) / 100) (by norm_num)
      linarith
    rw [lt_div_iff₀ (Real.exp_pos _)]
    have hnum : ((77 / 10 : ℝ) / (2 / 5)) * (25 / 24 : ℝ) < ((271828 : ℝ) / 100000) ^ 3 := by
      norm_num
    nlinarith
  have htp_p9_gt : (2503 : ℝ) / 1000 < biexpDeltaTp (11 / 10) (78 / 10) := by
    unfold biexpDeltaTp; nlinarith
  have htp_t5_lt : biexpDeltaTp (2 / 5) (77 / 10) < (1249 : ℝ) / 1000 := by
    unfold biexpDeltaTp; nlinarith
  have hlog_625_lt : Real.log ((5 / 2 : ℝ) / (2 / 5)) < (185 : ℝ) / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have harg : (185 : ℝ) / 100 = (2 : ℝ) - 15 / 100 := by norm_num
    rw [harg, Real.exp_sub]
    have he2 : ((271828 : ℝ) / 100000) ^ 2 < Real.exp (2 : ℝ) := by
      simpa using exp_nat_gt 2 (by norm_num)
    have he15 : Real.exp (15 / 100 : ℝ) ≤ 20 / 17 := by
      have h := exp_le_inv_one_sub (x := (15 : ℝ) / 100) (by norm_num)
      linarith
    rw [lt_div_iff₀ (Real.exp_pos _)]
    have hnum : ((5 / 2 : ℝ) / (2 / 5)) * (20 / 17 : ℝ) < ((271828 : ℝ) / 100000) ^ 2 := by
      norm_num
    nlinarith
  have htp_snge_lt : biexpDeltaTp (2 / 5) (5 / 2) < (89 : ℝ) / 100 := by
    unfold biexpDeltaTp; nlinarith
  have hlog_498_gt : (16 : ℝ) / 10 < Real.log ((249 / 100 : ℝ) / (1 / 2)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have harg : (16 : ℝ) / 10 = (2 : ℝ) - 4 / 10 := by norm_num
    rw [harg, Real.exp_sub]
    have he2 : Real.exp (2 : ℝ) < ((271829 : ℝ) / 100000) ^ 2 := by
      simpa using exp_nat_lt 2 (by norm_num)
    have he04 : 1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6 ≤
        Real.exp (4 / 10 : ℝ) := one_add_cubic_le_exp (by norm_num)
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have hnum : ((271829 : ℝ) / 100000) ^ 2 <
        ((249 / 100 : ℝ) / (1 / 2)) *
          (1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6) := by norm_num
    nlinarith
  have htp_cosn_ampa_gt : (1 : ℝ) < biexpDeltaTp (1 / 2) (249 / 100) := by
    unfold biexpDeltaTp; nlinarith
  have hlog_45_lt : Real.log ((90 : ℝ) / 2) < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he4 : ((271828 : ℝ) / 100000) ^ 4 < Real.exp (4 : ℝ) := by
      simpa using exp_nat_gt 4 (by norm_num)
    have hnum : (90 : ℝ) / 2 < ((271828 : ℝ) / 100000) ^ 4 := by norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (3a) GPe->STN
    have hexp_p9_gt : (137 : ℝ) / 100 < Real.exp (biexpDeltaTp (11 / 10) (78 / 10) / (78 / 10)) := by
      have harg : (32 : ℝ) / 100 < biexpDeltaTp (11 / 10) (78 / 10) / (78 / 10) := by linarith
      have h1 : 1 + (32 / 100 : ℝ) + (32 / 100 : ℝ) ^ 2 / 2 ≤ Real.exp (32 / 100 : ℝ) :=
        one_add_quad_le_exp (by norm_num)
      have h2 := Real.exp_lt_exp.mpr harg
      linarith
    have hexp_t5_lt : Real.exp (biexpDeltaTp (2 / 5) (77 / 10) / (77 / 10)) < (120 : ℝ) / 100 := by
      have harg : biexpDeltaTp (2 / 5) (77 / 10) / (77 / 10) < (163 : ℝ) / 1000 := by linarith
      have h1 : Real.exp (163 / 1000 : ℝ) ≤ 1 / (1 - (163 / 1000 : ℝ)) :=
        exp_le_inv_one_sub (by norm_num)
      have h2 := Real.exp_lt_exp.mpr harg
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · rw [biexp_norm_factor_closed (by norm_num) (by norm_num),
          biexp_norm_factor_closed (by norm_num) (by norm_num)]
      nlinarith
    · rw [biexp_auc_closed (by norm_num) (by norm_num),
          biexp_auc_closed (by norm_num) (by norm_num)]
      nlinarith
  · -- (3b) STN->GPi alpha vs STN->GPe bi-exp
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · have hbi : biexpSynVerbatim (43 / 100) (2 / 5) (5 / 2) 0
          (biexpTp 0 (2 / 5) (5 / 2)) = 43 / 100 := by
        exact (solution_synaptic_kernels_and_erratum2.1 (43 / 100) (2 / 5) (5 / 2) 0
          (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1
      rw [hbi]
      unfold alphaSynVerbatim
      have h1 : ((5 : ℝ) - 0) / 5 = 1 := by norm_num
      rw [h1, mul_one, Real.exp_neg]
      have he1 : (271828 : ℝ) / 100000 < Real.exp 1 := exp_one_gt_271828
      have hinv : (Real.exp 1)⁻¹ < (100000 : ℝ) / 271828 := by
        rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      nlinarith
    · rw [biexp_auc_closed (by norm_num) (by norm_num)]
      unfold alphaVerbatimAUC
      have harg : biexpDeltaTp (2 / 5) (5 / 2) / (5 / 2) < (36 : ℝ) / 100 := by linarith
      have hexp : Real.exp (biexpDeltaTp (2 / 5) (5 / 2) / (5 / 2)) < (157 : ℝ) / 100 := by
        have h1 : Real.exp (36 / 100 : ℝ) ≤ 1 / (1 - (36 / 100 : ℝ)) :=
          exp_le_inv_one_sub (by norm_num)
        have h2 := Real.exp_lt_exp.mpr harg
        linarith
      nlinarith
  · -- (3c) CTX->STN AMPA/NMDA ratio & connectivity
    refine ⟨by norm_num, ?_, by decide⟩
    rw [biexp_auc_closed (by norm_num) (by norm_num),
        biexp_auc_closed (by norm_num) (by norm_num)]
    have hampa_exp : (148 : ℝ) / 100 <
        Real.exp (biexpDeltaTp (1 / 2) (249 / 100) / (249 / 100)) := by
      have harg : (4 : ℝ) / 10 < biexpDeltaTp (1 / 2) (249 / 100) / (249 / 100) := by linarith
      have h1 : 1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2 ≤ Real.exp (4 / 10 : ℝ) :=
        one_add_quad_le_exp (by norm_num)
      have h2 := Real.exp_lt_exp.mpr harg
      linarith
    have hnmda_exp : Real.exp (biexpDeltaTp 2 90 / 90) < (11 : ℝ) / 10 := by
      have harg : biexpDeltaTp 2 90 / 90 < (1 : ℝ) / 11 := by
        unfold biexpDeltaTp; nlinarith
      have h1 : Real.exp ((1 : ℝ) / 11) ≤ 1 / (1 - (1 : ℝ) / 11) :=
        exp_le_inv_one_sub (by norm_num)
      have h2 := Real.exp_lt_exp.mpr harg
      linarith
    nlinarith
  · -- (3d) Str GABA FD15 omitted tau_i sensitivity vs FD5 exponential decay
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v tau1 tau2 ht1 hlt
      unfold strGabaSInf
      have hg : 0 < strGGaba v := by
        unfold strGGaba; linarith [(tanh_bounds (v / 4)).1]
      have hinv : 1 / tau2 < 1 / tau1 := div_lt_div_of_pos_left zero_lt_one ht1 hlt
      have ht2 : 0 < tau2 := by linarith
      have hd2 : 0 < strGGaba v + 1 / tau2 := by linarith [div_pos zero_lt_one ht2]
      exact div_lt_div_of_pos_left hg hd2 (by linarith)
    · unfold strGabaSInf strGGaba
      rw [zero_div, Real.tanh_zero]; norm_num
    · unfold strGabaSInf strGGaba
      rw [zero_div, Real.tanh_zero]; norm_num
    · intro g_bar tau t_d t hg htau ht
      unfold expSynCausal
      rw [if_neg (by linarith), if_neg (lt_irrefl t_d)]
      have h0 : -((t_d - t_d) / tau) = 0 := by simp
      rw [h0, Real.exp_zero, mul_one]
      have hlt : Real.exp (-((t - t_d) / tau)) < 1 :=
        Real.exp_lt_one_iff.mpr (by
          have : 0 < (t - t_d) / tau := div_pos (by linarith) htau
          linarith)
      nlinarith
  · -- (3e) dStr->GPi delay contradiction & Nambu center-surround latency ordering
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [table1Delays, table4Delays, latencyHyperdirect, latencyDirect,
        latencyShortIndirect, latencyLongIndirect, closedLoopHyperdirect,
        closedLoopDirect, closedLoopIndirect, stnGpeRoundTrip]

/-! ### Suite 7: 6-OHDA Dopamine-Depletion Shifts, DBS Energetics, GPi Balance & Witnesses -/

/-- Suite 7 (`P14`, `P25`-`P28`, `P34`, `P38`, Tables 6 & 11):
    Exact 6-OHDA conductance shift ratios (`15/26`, `13/35`, `4`), rigorous Str MSN
    hyperexcitability proof plus concrete steady-state resting-bracket witness at `v = -72 mV`
    (`I_out^Healthy(-72) > 0 > I_out^PD(-72)`), direct-pathway disfacilitation, `4x` GPe
    collateral inhibition, STN DBS pulse charge (`90 nC/cm^2`), strict non-overlap duty cycle
    (`<= 6%`), LF vs clinical HF (130 Hz) vs saturation HF (>= 150 Hz) timescale regimes,
    hyperdirect NMDA blockade (`g_cosn,nmda = 0`), and dichotomous GPi mean-rate invariance
    with strictly greater modulated neuron fraction under HF STN DBS. -/
theorem solution_pd_6ohda_shifts_dbs_and_witnesses :
    -- (1) Exact Table 11 6-OHDA conductance shift ratios
    (pdStateParams.g_m / healthyStateParams.g_m = 15 / 26 ∧
     pdStateParams.g_costr / healthyStateParams.g_costr = 13 / 35 ∧
     pdStateParams.g_gege / healthyStateParams.g_gege = 4) ∧
    -- (2) Rigorous Str MSN hyperexcitability shift & concrete v = -72 mV resting-bracket witness
    (∀ v m h n p G_g G_c : ℝ, -100 < v → 0 < p →
      strDv pdStateParams.g_m v m h n p G_g G_c -
        strDv healthyStateParams.g_m v m h n p G_g G_c =
        ((11 : ℝ) / 10) * p * (v + 100) ∧
      0 < ((11 : ℝ) / 10) * p * (v + 100)) ∧
    (0 < strSteadyOutwardCurrent healthyStateParams.g_m (-72) ∧
     strSteadyOutwardCurrent pdStateParams.g_m (-72) < 0) ∧
    -- (3) Direct-pathway corticostriatal disfacilitation (13/35x) & GPe collateral amplification (4x)
    (∀ v S : ℝ, v < 0 → 0 < S →
      -(pdStateParams.g_costr * S * v) = (13 / 35 : ℝ) * -(healthyStateParams.g_costr * S * v) ∧
      -(pdStateParams.g_costr * S * v) < -(healthyStateParams.g_costr * S * v)) ∧
    (∀ v S : ℝ, -85 < v → 0 < S →
      pdStateParams.g_gege * S * (v + 85) = 4 * (healthyStateParams.g_gege * S * (v + 85)) ∧
      healthyStateParams.g_gege * S * (v + 85) < pdStateParams.g_gege * S * (v + 85)) ∧
    -- (4) STN DBS pulse energetics, non-overlap duty cycle, and LF/HF frequency regimes
    (dbsChargePerPulse stnDBSParams = 90 ∧
     (∀ f : ℝ, 5 ≤ f → f ≤ 200 →
       0 < dbsDutyCycle stnDBSParams f ∧
       dbsDutyCycle stnDBSParams f ≤ 3 / 50 ∧
       stnDBSParams.durMs < dbsPeriodMs f) ∧
     StrictMono (dbsMeanCurrent stnDBSParams) ∧
     dbsMeanCurrent stnDBSParams 10 = 9 / 10 ∧
     dbsMeanCurrent stnDBSParams 130 = 117 / 10 ∧
     dbsMeanCurrent stnDBSParams 200 = 18 ∧
     (∀ f : ℝ, 0 < f → f ≤ 40 →
       25 ≤ dbsPeriodMs f ∧ 4 * stnGpeRoundTrip table1Delays < dbsPeriodMs f) ∧
     dbsPeriodMs 130 < 78 / 10 ∧
     (∀ f : ℝ, 150 ≤ f → dbsPeriodMs f ≤ 20 / 3)) ∧
    -- (5) Dichotomous GPi mean-rate invariance & HF modulated-fraction dominance (P26, P34, Fig. 10)
    ((∀ r : DichotomousPopResponse, 0 < r.nTot →
        (r.nExc : ℝ) * r.deltaExc = (r.nInh : ℝ) * r.deltaInh →
        r.meanRate = r.baseRate ∧
        r.meanAbsModulation = 2 * ((r.nExc : ℝ) * r.deltaExc) / (r.nTot : ℝ)) ∧
     witnessGPiLF.meanRate = 25 ∧
     witnessGPiHF.meanRate = 25 ∧
     witnessGPiLF.influencedFraction = 1 / 5 ∧
     witnessGPiHF.influencedFraction = 4 / 5 ∧
     witnessGPiLF.meanAbsModulation = 2 ∧
     witnessGPiHF.meanAbsModulation = 12) := by
  refine ⟨⟨by norm_num [pdStateParams, healthyStateParams],
           by norm_num [pdStateParams, healthyStateParams],
           by norm_num [pdStateParams, healthyStateParams]⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m h n p G_g G_c hv hp
    unfold strDv pdStateParams healthyStateParams
    exact ⟨by ring, by nlinarith⟩
  · -- Concrete steady-state sign flip at v = -72 mV (Healthy > 0, 6-OHDA PD < 0)
    have he4_gt : (54 : ℝ) < Real.exp (4 : ℝ) := by
      have h1 : ((271828 : ℝ) / 100000) ^ 4 < Real.exp (4 : ℝ) := by
        simpa using exp_nat_gt 4 (by norm_num)
      have h2 : (54 : ℝ) < ((271828 : ℝ) / 100000) ^ 4 := by norm_num
      linarith
    have he5_lt : Real.exp (5 : ℝ) < 149 := by
      have h1 : Real.exp (5 : ℝ) < ((271829 : ℝ) / 100000) ^ 5 := by
        simpa using exp_nat_lt 5 (by norm_num)
      have h2 : ((271829 : ℝ) / 100000) ^ 5 < 149 := by norm_num
      linarith
    -- Bound m(-72) < 1/100
    have ham_lt : strAlphaM (-72) < 12 / 100 := by
      unfold strAlphaM phiPos
      rw [if_neg (by norm_num)]
      have h1 : (-( ((-72 : ℝ) + 54) / 4)) = (9 / 2 : ℝ) := by norm_num
      rw [h1]
      have he45 : (54 : ℝ) < Real.exp (9 / 2 : ℝ) := by
        have := Real.exp_lt_exp.mpr (show (4 : ℝ) < 9 / 2 by norm_num)
        linarith
      have hden : Real.exp (9 / 2 : ℝ) - 1 > 53 := by linarith
      have hne1 : 1 - Real.exp (9 / 2 : ℝ) ≠ 0 := by linarith
      have hne2 : Real.exp (9 / 2 : ℝ) - 1 ≠ 0 := by linarith
      have hrew : ((32 : ℝ) / 25) * ((((-72 : ℝ) + 54) / 4) / (1 - Real.exp (9 / 2 : ℝ))) =
          ((144 : ℝ) / 25) / (Real.exp (9 / 2 : ℝ) - 1) := by
        field_simp [hne1, hne2]; ring
      rw [hrew]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hbm_gt : (126 : ℝ) / 10 < strBetaM (-72) := by
      unfold strBetaM phiNeg
      rw [if_neg (by norm_num)]
      have h1 : ((-72 : ℝ) + 27) / 5 = (-9 : ℝ) := by norm_num
      rw [h1]
      have he9 : Real.exp (-9 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have he9_pos : 0 < Real.exp (-9 : ℝ) := Real.exp_pos _
      have hne1 : Real.exp (-9 : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : 1 - Real.exp (-9 : ℝ) ≠ 0 := by linarith
      have hrew : ((7 : ℝ) / 5) * ((-9 : ℝ) / (Real.exp (-9 : ℝ) - 1)) =
          ((63 : ℝ) / 5) / (1 - Real.exp (-9 : ℝ)) := by
        field_simp [hne1, hne2]; ring
      rw [hrew, lt_div_iff₀ (by linarith)]
      nlinarith
    have hm_pos : 0 < strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72)) := by
      have ha := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).1
      have hb := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.1
      exact div_pos ha (by linarith)
    have hm_lt : strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72)) < 1 / 100 := by
      have ha := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).1
      have hb := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.1
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hh_bounds : 0 < strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72)) ∧
        strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72)) < 1 := by
      have ha := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.1
      have hb := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.1
      exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    -- Bound n(-72) < 3/100
    have han_lt : strAlphaN (-72) < 15 / 1000 := by
      unfold strAlphaN phiPos
      rw [if_neg (by norm_num)]
      have h1 : -(((-72 : ℝ) + 52) / 5) = (4 : ℝ) := by norm_num
      rw [h1]
      have hne1 : 1 - Real.exp (4 : ℝ) ≠ 0 := by linarith
      have hne2 : Real.exp (4 : ℝ) - 1 ≠ 0 := by linarith
      have hrew : ((4 : ℝ) / 25) * ((((-72 : ℝ) + 52) / 5) / (1 - Real.exp (4 : ℝ))) =
          ((16 : ℝ) / 25) / (Real.exp (4 : ℝ) - 1) := by
        field_simp [hne1, hne2]; ring
      rw [hrew, div_lt_iff₀ (by linarith)]
      linarith
    have hbn_gt : (1 : ℝ) / 2 < strBetaN (-72) := by
      unfold strBetaN
      have h1 : Real.exp (-((-72 : ℝ) + 57) / 40) > 1 :=
        Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hn_pos : 0 < strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72)) := by
      have ha := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.2.1
      have hb := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.2.2.1
      exact div_pos ha (by linarith)
    have hn_lt : strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72)) < 3 / 100 := by
      have ha := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.2.1
      have hb := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.2.2.1
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    -- Exact M-gate p(-72) = 1 / (1 + exp(14/3)) in (2/225, 1/102)
    have hp_eq : strAlphaP (-72) / (strAlphaP (-72) + strBetaP (-72)) =
        1 / (1 + Real.exp (14 / 3 : ℝ)) := by
      have h := (solution_hh_gating_invariance_and_positivity.2.2.2.2.2.2.2.2.2 (-72)).2.2.2.2.2.2.2.2.1
      rw [h]
      unfold boltzmannAct
      congr 2; congr 1; norm_num
    have he143_gt : (101 : ℝ) < Real.exp (14 / 3 : ℝ) := by
      have h1 : (14 / 3 : ℝ) = (4 : ℝ) + 2 / 3 := by norm_num
      rw [h1, Real.exp_add]
      have h2 : 1 + (2 / 3 : ℝ) + (2 / 3 : ℝ) ^ 2 / 2 ≤ Real.exp (2 / 3 : ℝ) :=
        one_add_quad_le_exp (by norm_num)
      nlinarith
    have he143_lt : Real.exp (14 / 3 : ℝ) < 112 := by
      have h1 : (14 / 3 : ℝ) = (5 : ℝ) - 1 / 3 := by norm_num
      rw [h1, Real.exp_sub]
      have h2 : (4 : ℝ) / 3 ≤ Real.exp (1 / 3 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
      rw [div_lt_iff₀ (Real.exp_pos _)]
      nlinarith
    have hp_gt : (1 : ℝ) / 113 < strAlphaP (-72) / (strAlphaP (-72) + strBetaP (-72)) := by
      rw [hp_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hp_lt : strAlphaP (-72) / (strAlphaP (-72) + strBetaP (-72)) < 1 / 102 := by
      rw [hp_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    -- Assemble exact sign bounds on I_out(-72) for Healthy vs 6-OHDA PD
    have hm3 : (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 < (1 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hm_lt hm_pos.le (by norm_num)
    have hm3_pos : 0 < (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 :=
      pow_pos hm_pos 3
    have hn4 : (strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72))) ^ 4 < (3 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hn_lt hn_pos.le (by norm_num)
    have hn4_pos : 0 < (strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72))) ^ 4 :=
      pow_pos hn_pos 4
    constructor
    · unfold strSteadyOutwardCurrent healthyStateParams
      dsimp only
      have hIna : -((122 : ℝ) / 10000) <
          100 * (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 *
            (strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72))) * (-72 - 50) := by
        have hprod : (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 *
            (strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72))) < (1 / 100 : ℝ) ^ 3 := by
          nlinarith [hh_bounds.1, hh_bounds.2]
        nlinarith
      have hIk : 0 < 80 * (strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72))) ^ 4 * (-72 + 100) := by
        nlinarith
      nlinarith
    · unfold strSteadyOutwardCurrent pdStateParams
      dsimp only
      have hIna : 100 * (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 *
            (strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72))) * (-72 - 50) < 0 := by
        have hprod : 0 < (strAlphaM (-72) / (strAlphaM (-72) + strBetaM (-72))) ^ 3 *
            (strAlphaH (-72) / (strAlphaH (-72) + strBetaH (-72))) :=
          mul_pos hm3_pos hh_bounds.1
        nlinarith
      have hIk : 80 * (strAlphaN (-72) / (strAlphaN (-72) + strBetaN (-72))) ^ 4 * (-72 + 100) <
          (2 : ℝ) / 1000 := by
        have hnum : 80 * ((3 / 100 : ℝ) ^ 4) * 28 < 2 / 1000 := by norm_num
        nlinarith
      nlinarith
  · intro v S hv hS
    unfold pdStateParams healthyStateParams
    exact ⟨by ring, by nlinarith⟩
  · intro v S hv hS
    unfold pdStateParams healthyStateParams
    exact ⟨by ring, by nlinarith⟩
  · refine ⟨by norm_num [dbsChargePerPulse, stnDBSParams], ?_, ?_,
            by norm_num [dbsMeanCurrent, dbsDutyCycle, stnDBSParams],
            by norm_num [dbsMeanCurrent, dbsDutyCycle, stnDBSParams],
            by norm_num [dbsMeanCurrent, dbsDutyCycle, stnDBSParams],
            ?_, by norm_num [dbsPeriodMs], ?_⟩
    · intro f hf1 hf2
      have hfpos : 0 < f := by linarith
      refine ⟨?_, ?_, ?_⟩
      · unfold dbsDutyCycle stnDBSParams; positivity
      · unfold dbsDutyCycle stnDBSParams; linarith
      · unfold dbsPeriodMs stnDBSParams
        rw [lt_div_iff₀ hfpos]; linarith
    · intro f1 f2 hlt
      unfold dbsMeanCurrent dbsDutyCycle stnDBSParams
      linarith
    · intro f hf1 hf2
      unfold dbsPeriodMs stnGpeRoundTrip table1Delays
      constructor
      · rw [le_div_iff₀ hf1]; linarith
      · rw [lt_div_iff₀ hf1]; linarith
    · intro f hf
      unfold dbsPeriodMs
      rw [div_le_iff₀ (by linarith)]
      linarith
  · refine ⟨?_,
            by norm_num [DichotomousPopResponse.meanRate, DichotomousPopResponse.nTot, witnessGPiLF],
            by norm_num [DichotomousPopResponse.meanRate, DichotomousPopResponse.nTot, witnessGPiHF],
            by norm_num [DichotomousPopResponse.influencedFraction, DichotomousPopResponse.nTot, witnessGPiLF],
            by norm_num [DichotomousPopResponse.influencedFraction, DichotomousPopResponse.nTot, witnessGPiHF],
            by norm_num [DichotomousPopResponse.meanAbsModulation, DichotomousPopResponse.nTot, witnessGPiLF],
            by norm_num [DichotomousPopResponse.meanAbsModulation, DichotomousPopResponse.nTot, witnessGPiHF]⟩
    intro r hnt hbal
    unfold DichotomousPopResponse.meanRate DichotomousPopResponse.meanAbsModulation
    constructor
    · rw [hbal]; simp
    · rw [hbal]; ring

end

end BioProblems.CortexBasalGangliaPD
