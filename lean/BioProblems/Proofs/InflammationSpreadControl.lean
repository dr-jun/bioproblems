import BioProblems.Statements.InflammationSpreadControl

/-!
# Verified Proofs for Spatial Spread & Therapeutic Control of Inflammation

Machine-checked Lean 4 proofs for Bayani, Dunster, Crofts & Nelson (2020),
*Bulletin of Mathematical Biology*:
1. Universal asymptotic stability of the healthy state and impossibility of Turing instability
   (`solution_healthy_state_universal_and_turing_stability`).
2. Positive invariance and a priori equilibrium absorbing bounds
   (`solution_positive_invariance_and_absorbing_bounds`).
3. Exact therapeutic global-resolution threshold (`solution_therapeutic_global_resolution_threshold`).
-/

namespace BioProblems.Proofs.InflammationSpreadControl

open BioProblems.Statements.InflammationSpreadControl

theorem solution_healthy_state_universal_and_turing_stability :
    TargetHealthyStateUniversalAndTuringStability := by
  have hDet :
      ∀ (P : InflamParams) (k2 lam : ℝ),
        (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) - healthyDispersion P k2).det =
          (lam + (P.nu + P.Dn * k2)) * (lam + P.ga) * (lam + (P.gm + P.Dm * k2)) *
            (lam + (1 + P.Dc * k2)) * (lam + (P.gg + P.Dg * k2)) := by
    intro P k2 lam
    -- Expand 5×5 along row 4, then 4×4 along row 3, then identify the 3×3 minor explicitly.
    set M := lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) - healthyDispersion P k2
    rw [Matrix.det_succ_row M (4 : Fin 5), Fin.sum_univ_five]
    have h40 : M 4 0 = 0 := by simp [M, healthyDispersion]
    have h41 : M 4 1 = 0 := by simp [M, healthyDispersion]
    have h42 : M 4 2 = 0 := by simp [M, healthyDispersion]
    have h43 : M 4 3 = 0 := by simp [M, healthyDispersion]
    have h44 : M 4 4 = lam + (P.gg + P.Dg * k2) := by simp [M, healthyDispersion]; ring
    rw [h40, h41, h42, h43, h44]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    set M4 : Matrix (Fin 4) (Fin 4) ℝ := M.submatrix (Fin.succAbove 4) (Fin.succAbove 4)
    rw [Matrix.det_succ_row M4 (3 : Fin 4), Fin.sum_univ_four]
    have h30 : M4 3 0 = 0 := by simp [M4, M, healthyDispersion, Fin.succAbove]
    have h31 : M4 3 1 = 0 := by simp [M4, M, healthyDispersion, Fin.succAbove]
    have h32 : M4 3 2 = 0 := by simp [M4, M, healthyDispersion, Fin.succAbove]
    have h33 : M4 3 3 = lam + (1 + P.Dc * k2) := by
      simp [M4, M, healthyDispersion, Fin.succAbove]; ring
    rw [h30, h31, h32, h33]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have hM3 : M4.submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
        Matrix.of ![
          ![lam + (P.nu + P.Dn * k2), 0, 0],
          ![-P.nu, lam + P.ga, 0],
          ![0, 0, lam + (P.gm + P.Dm * k2)]
        ] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M4, M, healthyDispersion, Fin.succAbove] <;> ring
    rw [hM3, Matrix.det_fin_three]
    simp [Matrix.of_apply]
    ring
  refine ⟨?_, hDet, ?_⟩
  · intro P
    unfold IsHomogEq fn fa fm fc fg
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro P k2 lam hk2 hzero
    rw [hDet P k2 lam] at hzero
    have h1 : 0 < P.nu + P.Dn * k2 := by nlinarith [P.h_nu, P.h_Dn]
    have h2 : 0 < P.ga := P.h_ga
    have h3 : 0 < P.gm + P.Dm * k2 := by nlinarith [P.h_gm, P.h_Dm]
    have h4 : 0 < 1 + P.Dc * k2 := by nlinarith [P.h_Dc]
    have h5 : 0 < P.gg + P.Dg * k2 := by nlinarith [P.h_gg, P.h_Dg]
    rcases mul_eq_zero.mp hzero with h1234 | h5z
    · rcases mul_eq_zero.mp h1234 with h123 | h4z
      · rcases mul_eq_zero.mp h123 with h12 | h3z
        · rcases mul_eq_zero.mp h12 with h1z | h2z
          · linarith
          · linarith
        · linarith
      · linarith
    · linarith

theorem solution_positive_invariance_and_absorbing_bounds :
    TargetPositiveInvarianceAndAbsorbingBounds := by
  refine ⟨?_, ?_⟩
  · intro P n a m c g hn ha hm hc hg
    have hbg : 0 < 1 + g / P.bg := by positivity [P.h_bg, hg]
    have hbc : 0 < 1 + c / P.bc := by positivity [P.h_bc, hc]
    have h1g : 0 < 1 + g := by linarith
    have hba : 0 < P.ba ^ 2 + a ^ 2 := by positivity [P.h_ba]
    have hbn : 0 < P.bn ^ 2 + n ^ 2 := by positivity [P.h_bn]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fn
      have hdiv : 0 ≤ c / (1 + g) := div_nonneg hc h1g.le
      linarith
    · unfold fa
      have hterm : 0 ≤ P.nu * ((1 + g / P.bg) / (1 + c / P.bc)) * n :=
        mul_nonneg (mul_nonneg P.h_nu.le (div_nonneg hbg.le hbc.le)) hn
      linarith
    · unfold fm; linarith
    · unfold fc
      have h1 : 0 ≤ P.ga * (a ^ 2 / (P.ba ^ 2 + a ^ 2)) :=
        mul_nonneg P.h_ga.le (div_nonneg (sq_nonneg a) hba.le)
      have h2 : 0 ≤ P.kn * (n ^ 2 / (P.bn ^ 2 + n ^ 2)) :=
        mul_nonneg P.h_kn.le (div_nonneg (sq_nonneg n) hbn.le)
      linarith
    · unfold fg
      have h1 : 0 ≤ P.kg * P.phi * m * a := by positivity [P.h_kg, P.h_phi, hm, ha]
      linarith
    · intro hge
      unfold fc
      have h1 : a ^ 2 / (P.ba ^ 2 + a ^ 2) < 1 := by
        rw [div_lt_one hba]
        nlinarith [P.h_ba]
      have h2 : n ^ 2 / (P.bn ^ 2 + n ^ 2) < 1 := by
        rw [div_lt_one hbn]
        nlinarith [P.h_bn]
      nlinarith [P.h_ga, P.h_kn]
  · intro P n a m c g hn ha hm hc hg ⟨hfn, hfa, hfm, hfc, _⟩
    unfold fn at hfn
    unfold fa at hfa
    unfold fm at hfm
    unfold fc at hfc
    have hba : 0 < P.ba ^ 2 + a ^ 2 := by positivity [P.h_ba]
    have hbn : 0 < P.bn ^ 2 + n ^ 2 := by positivity [P.h_bn]
    have hc_lt : c < P.ga + P.kn := by
      have h1 : a ^ 2 / (P.ba ^ 2 + a ^ 2) < 1 := by
        rw [div_lt_one hba]; nlinarith [P.h_ba]
      have h2 : n ^ 2 / (P.bn ^ 2 + n ^ 2) < 1 := by
        rw [div_lt_one hbn]; nlinarith [P.h_bn]
      nlinarith [P.h_ga, P.h_kn]
    have hm_eq : m = c / P.gm := by
      rw [eq_div_iff (ne_of_gt P.h_gm)]
      linarith
    have h1g : 1 ≤ 1 + g := by linarith
    have h1g_pos : 0 < 1 + g := by linarith
    have ha_le : a ≤ c / (P.ga + P.phi / P.gm * c) := by
      have hadd : c / (1 + g) = (P.ga + P.phi * m) * a := by linarith
      rw [hm_eq] at hadd
      have hden_pos : 0 < P.ga + P.phi / P.gm * c := by
        have : 0 ≤ P.phi / P.gm * c := by positivity [P.h_phi, P.h_gm, hc]
        linarith [P.h_ga]
      have hc_div : c / (1 + g) ≤ c := div_le_self hc h1g
      rw [le_div_iff₀ hden_pos]
      have hrew : (P.ga + P.phi * (c / P.gm)) * a = a * (P.ga + P.phi / P.gm * c) := by ring
      linarith
    have hn_le : n ≤ c * (1 + c / P.bc) / P.nu := by
      have hbg : 1 ≤ 1 + g / P.bg := by
        have : 0 ≤ g / P.bg := div_nonneg hg P.h_bg.le
        linarith
      have hbc : 0 < 1 + c / P.bc := by positivity [P.h_bc, hc]
      have hprod_le : P.nu * n / (1 + c / P.bc) ≤ c := by
        have h1 : P.nu * ((1 + g / P.bg) / (1 + c / P.bc)) * n = c / (1 + g) := by linarith
        have h2 : P.nu * n / (1 + c / P.bc) ≤ P.nu * ((1 + g / P.bg) / (1 + c / P.bc)) * n := by
          have hmul : 1 / (1 + c / P.bc) ≤ (1 + g / P.bg) / (1 + c / P.bc) :=
            div_le_div_of_nonneg_right hbg hbc.le
          have hnu_n : 0 ≤ P.nu * n := mul_nonneg P.h_nu.le hn
          have hstep := mul_le_mul_of_nonneg_left hmul hnu_n
          have hrew1 : P.nu * n * (1 / (1 + c / P.bc)) = P.nu * n / (1 + c / P.bc) := by ring
          have hrew2 : P.nu * n * ((1 + g / P.bg) / (1 + c / P.bc)) =
              P.nu * ((1 + g / P.bg) / (1 + c / P.bc)) * n := by ring
          linarith
        have h3 : c / (1 + g) ≤ c := div_le_self hc h1g
        linarith
      rw [le_div_iff₀ P.h_nu]
      have h4 := (div_le_iff₀ hbc).mp hprod_le
      linarith
    exact ⟨hc_lt, hm_eq, ha_le, hn_le⟩

theorem solution_therapeutic_global_resolution_threshold :
    TargetTherapeuticGlobalResolutionThreshold := by
  intro P n a m c g hidx hn ha hm hc hg heq
  have ⟨hc_lt, hm_eq, ha_le, hn_le⟩ :=
    solution_positive_invariance_and_absorbing_bounds.2 P n a m c g hn ha hm hc hg heq
  have hc_zero : c = 0 := by
    by_contra hne
    have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
    -- Bound 1: ga * a^2 / (ba^2 + a^2) ≤ (gm / (4 * phi * ba^2)) * c
    have hden_a_pos : 0 < P.ga + P.phi / P.gm * c := by
      have : 0 < P.phi / P.gm * c := by positivity [P.h_phi, P.h_gm, hc_pos]
      linarith [P.h_ga]
    have hamgm_a : 4 * P.ga * (P.phi / P.gm * c) ≤ (P.ga + P.phi / P.gm * c) ^ 2 := by
      nlinarith [sq_nonneg (P.ga - P.phi / P.gm * c)]
    have ha_sq : a ^ 2 ≤ c ^ 2 / (P.ga + P.phi / P.gm * c) ^ 2 := by
      have h1 : a ^ 2 ≤ (c / (P.ga + P.phi / P.gm * c)) ^ 2 :=
        pow_le_pow_left₀ ha ha_le 2
      rwa [div_pow] at h1
    have ha_sq_bound : a ^ 2 ≤ P.gm * c / (4 * P.ga * P.phi) := by
      have h4pos : 0 < 4 * P.ga * (P.phi / P.gm * c) := by
        positivity [P.h_ga, P.h_phi, P.h_gm, hc_pos]
      have hdiv : c ^ 2 / (P.ga + P.phi / P.gm * c) ^ 2 ≤ c ^ 2 / (4 * P.ga * (P.phi / P.gm * c)) :=
        div_le_div_of_nonneg_left (sq_nonneg c) h4pos hamgm_a
      have hsimp : c ^ 2 / (4 * P.ga * (P.phi / P.gm * c)) = P.gm * c / (4 * P.ga * P.phi) := by
        field_simp [ne_of_gt P.h_ga, ne_of_gt P.h_phi, ne_of_gt P.h_gm, ne_of_gt hc_pos]
      linarith
    have hterm1 : P.ga * (a ^ 2 / (P.ba ^ 2 + a ^ 2)) ≤ P.gm / (4 * P.phi * P.ba ^ 2) * c := by
      have h1 : a ^ 2 / (P.ba ^ 2 + a ^ 2) ≤ a ^ 2 / P.ba ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg a) (sq_pos_of_pos P.h_ba) (by linarith [sq_nonneg a])
      have h2 : a ^ 2 / P.ba ^ 2 ≤ (P.gm * c / (4 * P.ga * P.phi)) / P.ba ^ 2 :=
        div_le_div_of_nonneg_right ha_sq_bound (sq_nonneg P.ba)
      have h3 : P.ga * (a ^ 2 / (P.ba ^ 2 + a ^ 2)) ≤
          P.ga * ((P.gm * c / (4 * P.ga * P.phi)) / P.ba ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) P.h_ga.le
      have hsimp : P.ga * ((P.gm * c / (4 * P.ga * P.phi)) / P.ba ^ 2) =
          P.gm / (4 * P.phi * P.ba ^ 2) * c := by
        field_simp [ne_of_gt P.h_ga, ne_of_gt P.h_phi, ne_of_gt P.h_ba]
      linarith
    -- Bound 2: kn * n^2 / (bn^2 + n^2) ≤ kn * (1 + (ga + kn)/bc) / (2 * bn * nu) * c
    have hterm2 : P.kn * (n ^ 2 / (P.bn ^ 2 + n ^ 2)) ≤
        P.kn * (1 + (P.ga + P.kn) / P.bc) / (2 * P.bn * P.nu) * c := by
      have hbn_pos : 0 < P.bn ^ 2 + n ^ 2 := by positivity [P.h_bn]
      have hamgm_n : n ^ 2 / (P.bn ^ 2 + n ^ 2) ≤ n / (2 * P.bn) := by
        rw [div_le_div_iff₀ hbn_pos (by linarith [P.h_bn])]
        have hsq : 0 ≤ (P.bn - n) ^ 2 := sq_nonneg _
        nlinarith [hn]
      have hn_upper : n ≤ c * (1 + (P.ga + P.kn) / P.bc) / P.nu := by
        have h1 : 1 + c / P.bc ≤ 1 + (P.ga + P.kn) / P.bc := by
          linarith [div_le_div_of_nonneg_right hc_lt.le P.h_bc.le]
        have h2 : c * (1 + c / P.bc) / P.nu ≤ c * (1 + (P.ga + P.kn) / P.bc) / P.nu :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) P.h_nu.le
        exact le_trans hn_le h2
      have h3 : n / (2 * P.bn) ≤ (c * (1 + (P.ga + P.kn) / P.bc) / P.nu) / (2 * P.bn) :=
        div_le_div_of_nonneg_right hn_upper (by linarith [P.h_bn])
      have h4 := mul_le_mul_of_nonneg_left (le_trans hamgm_n h3) P.h_kn.le
      have hsimp : P.kn * ((c * (1 + (P.ga + P.kn) / P.bc) / P.nu) / (2 * P.bn)) =
          P.kn * (1 + (P.ga + P.kn) / P.bc) / (2 * P.bn * P.nu) * c := by
        field_simp [ne_of_gt P.h_nu, ne_of_gt P.h_bn]
      linarith
    have hfc := heq.2.2.2.1
    unfold fc at hfc
    have hsum_le : c ≤ resolutionIndex P * c := by
      unfold resolutionIndex
      linarith
    have hstrict : resolutionIndex P * c < 1 * c :=
      mul_lt_mul_of_pos_right hidx hc_pos
    linarith
  have hm_zero : m = 0 := by rw [hm_eq, hc_zero, zero_div]
  have ha_zero : a = 0 := by
    rw [hc_zero] at ha_le
    simp only [mul_zero, add_zero, zero_div] at ha_le
    exact le_antisymm ha_le ha
  have hn_zero : n = 0 := by
    rw [hc_zero] at hn_le
    simp only [zero_div, add_zero, zero_mul] at hn_le
    exact le_antisymm hn_le hn
  have hg_zero : g = 0 := by
    have hfg := heq.2.2.2.2
    unfold fg at hfg
    rw [hm_zero, ha_zero] at hfg
    nlinarith [P.h_gg]
  exact ⟨hn_zero, ha_zero, hm_zero, hc_zero, hg_zero⟩

end BioProblems.Proofs.InflammationSpreadControl
