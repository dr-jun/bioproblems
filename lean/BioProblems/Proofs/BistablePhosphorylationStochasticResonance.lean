import BioProblems.Statements.BistablePhosphorylationStochasticResonance

/-!
# Proofs for Dynamics and Stochastic Resonance in a Mathematical Model of Bistable Phosphorylation and Nuclear Size Control

Complete machine-checked Lean 4 proofs for Bai, Touboul, and Fai (2026),
arXiv:2603.25518.
-/

namespace BioProblems.BistablePhosphorylationStochasticResonance

theorem solution_cytoplasm_and_nucleus_density_invariants :
    StatementDensityInvariantManifolds := by
  intro p cno cnop ccy cni phiNC fp fdp
  have hsum : rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp + rhsCcy p cnop ccy =
      (p.kvn + p.kvcy - p.knt * cnop) * (1 - p.Acyto * (cno + cnop + ccy)) := by
    unfold rhsCno rhsCnop rhsCcy
    ring
  refine ⟨hsum, ?_, ?_⟩
  · intro h1
    rw [hsum, h1, sub_self, mul_zero]
  · intro h1
    unfold rhsCni
    rw [h1, sub_self, mul_zero]

theorem solution_nc_ratio_quotient_rule_and_steady_state :
    StatementNCRatioQuotientAndSteadyState := by
  constructor
  · intro p cnop Vn Vcyto hV
    unfold rhsPhiNC
    field_simp [hV]
  · intro p cnop phiNC hcnop hgrow
    have hden_pos : 0 < p.Acyto * (p.kvn + p.kvcy - p.knt * cnop) :=
      mul_pos p.hAcyto (by linarith)
    have hnum_pos : 0 < p.An * p.knt * cnop := mul_pos (mul_pos p.hAn p.hknt) hcnop
    refine ⟨div_pos hnum_pos hden_pos, ?_⟩
    unfold rhsPhiNC
    constructor
    · intro h0
      exact (eq_div_iff (ne_of_gt hden_pos)).mpr (by linarith)
    · intro heq
      rw [heq, mul_div_cancel₀ _ (ne_of_gt hden_pos)]
      ring

theorem solution_piecewise_and_hill_scaling_bounds :
    StatementScalingFunctionBounds := by
  constructor
  · intro cnop Kc hKc hcnop
    unfold fSca1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hle : (1 / 8 : ℝ) ≤ max (1 / 8) (5 / 4 - 4 * cnop / Kc) := le_max_left _ _
      nlinarith
    · have hle : max (1 / 8) (5 / 4 - 4 * cnop / Kc) ≤ 5 / 4 := by
        apply max_le (by norm_num)
        have hnn : 0 ≤ 4 * cnop / Kc := by positivity
        linarith
      nlinarith
    · constructor
      · intro hEq
        have hmax : max (1 / 8 : ℝ) (5 / 4 - 4 * cnop / Kc) = 1 / 8 := by nlinarith
        have hle : 5 / 4 - 4 * cnop / Kc ≤ 1 / 8 := max_eq_left_iff.mp hmax
        have h1 : 9 / 8 ≤ 4 * cnop / Kc := by linarith
        have h2 : (9 / 8 : ℝ) * Kc ≤ 4 * cnop := (le_div_iff₀ hKc).mp h1
        linarith
      · intro hge
        have h1 : 9 / 8 ≤ 4 * cnop / Kc := by
          rw [le_div_iff₀ hKc]; linarith
        have hmax : max (1 / 8 : ℝ) (5 / 4 - 4 * cnop / Kc) = 1 / 8 :=
          max_eq_left (by linarith)
        rw [hmax]
        ring
    · have h1 : 4 * (9 * Kc / 64) / Kc = 9 / 16 := by
        field_simp [ne_of_gt hKc]; ring
      rw [h1]
      have hmax : max (1 / 8 : ℝ) (5 / 4 - 9 / 16) = 11 / 16 := by norm_num
      rw [hmax]
      ring
  · intro cnop Kc m hKc hcnop hm
    unfold fSca2
    have hr_nn : 0 ≤ cnop / Kc := div_nonneg hcnop (le_of_lt hKc)
    have ha_nn : 0 ≤ (cnop / Kc) ^ m := pow_nonneg hr_nn m
    have hb_pos : 0 < (9 / 64 : ℝ) ^ m := by positivity
    have hden_pos : 0 < (cnop / Kc) ^ m + (9 / 64 : ℝ) ^ m := by linarith
    have hfrac_nn : 0 ≤ (cnop / Kc) ^ m / ((cnop / Kc) ^ m + (9 / 64 : ℝ) ^ m) :=
      div_nonneg ha_nn (le_of_lt hden_pos)
    have hfrac_lt : (cnop / Kc) ^ m / ((cnop / Kc) ^ m + (9 / 64 : ℝ) ^ m) < 1 := by
      rw [div_lt_one hden_pos]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · have hm0 : m ≠ 0 := by omega
      rw [zero_div, zero_pow hm0, zero_div]
      ring
    · have h1 : 9 * Kc / 64 / Kc = 9 / 64 := by
        field_simp [ne_of_gt hKc]
      rw [h1]
      have h2 : (9 / 64 : ℝ) ^ m / ((9 / 64 : ℝ) ^ m + (9 / 64 : ℝ) ^ m) = 1 / 2 := by
        field_simp [ne_of_gt hb_pos]; ring
      rw [h2]
      ring

theorem solution_phosphorylation_propensity_and_qssa_fraction :
    StatementPhosphorylationAndQSSA := by
  intro cno cnop fsca tau m hcno hcnop hsum hfsca htau
  have hp_pos : 0 < (cno + cnop) ^ m := pow_pos hsum m
  have hf_pos : 0 < fsca ^ m := pow_pos hfsca m
  have hden_pos : 0 < (cno + cnop) ^ m + fsca ^ m := by linarith
  have hq_pos : 0 < qssaFraction cno cnop fsca m := div_pos hp_pos hden_pos
  have hq_lt : qssaFraction cno cnop fsca m < 1 := by
    unfold qssaFraction
    rw [div_lt_one hden_pos]; linarith
  have hfp_eq : propFp cno cnop fsca tau m =
      ((cno + cnop) / tau) * qssaFraction cno cnop fsca m := by
    unfold propFp qssaFraction
    rw [pow_succ]
    ring
  refine ⟨?_, ?_, hq_pos, hq_lt, ?_⟩
  · rw [hfp_eq]
    exact mul_pos (div_pos hsum htau) hq_pos
  · rw [hfp_eq]
    have hct_pos : 0 < (cno + cnop) / tau := div_pos hsum htau
    nlinarith
  · rw [hfp_eq]
    unfold propFdp
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hsum_ne : cno + cnop ≠ 0 := ne_of_gt hsum
    constructor
    · intro hEq
      have h1 : (cno + cnop) * qssaFraction cno cnop fsca m = cnop := by
        have hmul := congrArg (fun x => tau * x) hEq
        field_simp [htau_ne] at hmul
        linarith
      exact (div_eq_iff hsum_ne).mpr (by linarith)
    · intro hEq
      rw [← hEq]
      field_simp [hsum_ne]

theorem solution_2d_cargo_sum_and_positive_growth_criterion :
    Statement2DCargoSumAndPositiveGrowth := by
  constructor
  · intro p cno cnop fp fdp
    unfold rhsCno rhsCnop
    ring
  · intro p cno cnop fp fdp h0 hlt
    have hrew : rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp =
        (p.kvn + p.kvcy - p.knt * cnop) * (1 - p.Acyto * (cno + cnop)) - p.kvcy := by
      unfold rhsCno rhsCnop
      ring
    have hpos_fac : 0 < 1 - p.Acyto * (cno + cnop) := by linarith
    have hprod : (p.kvn + p.kvcy - p.knt * cnop) * (1 - p.Acyto * (cno + cnop)) = p.kvcy := by
      linarith
    have hkvcy : 0 < p.kvcy := p.hkvcy
    nlinarith

end BioProblems.BistablePhosphorylationStochasticResonance
