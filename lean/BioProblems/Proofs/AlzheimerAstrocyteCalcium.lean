import BioProblems.Statements.AlzheimerAstrocyteCalcium

/-!
# Verified Proofs for Aβ-Mediated Multi-Pathway Calcium Dynamics in Alzheimer's Astrocytes

Machine-checked Lean 4 proofs for Liu, Gao, Zaikin & Chen (2021), *Frontiers in Physiology*:
1. Exact cytosol–ER calcium conservation & unique Aβ-increasing basal cytosolic overload
   (`solution_calcium_conservation_and_overload`).
2. IP3R inactivation gate `[0, 1]` invariance & strict calcium-induced inactivation
   (`solution_ip3r_gate_invariance`).
3. Competing multi-pathway Aβ effects on PLCδ and RyR fluxes (`solution_multipathway_abeta_monotonicity`).
-/

namespace BioProblems.Proofs.AlzheimerAstrocyteCalcium

open BioProblems.Statements.AlzheimerAstrocyteCalcium

private lemma q2Rate_pos (p : AstrocyteParams) {IP3 : ℝ} (hIP3 : 0 ≤ IP3) : 0 < q2Rate p IP3 := by
  unfold q2Rate
  exact div_pos (mul_pos p.h_d2 (by linarith [p.h_d1])) (by linarith [p.h_d3])

theorem solution_calcium_conservation_and_overload : TargetCalciumConservationAndOverload := by
  refine ⟨?_, ?_, ?_⟩
  · intro p jVGCC jCICR jRyR jLeak jSERCA a CaI
    unfold dCaI dCaER
    have hc1_ne : p.c1 ≠ 0 := ne_of_gt p.h_c1
    field_simp [hc1_ne]
    ring
  · intro p jVGCC jCICR jRyR jLeak jSERCA a CaI h1 h2
    have hcons :
        dCaI p jVGCC jCICR jRyR jLeak jSERCA a CaI + p.c1 * dCaER p jCICR jRyR jLeak jSERCA =
          jVGCC + jIn p a - jOut p CaI := by
      unfold dCaI dCaER
      have hc1_ne : p.c1 ≠ 0 := ne_of_gt p.h_c1
      field_simp [hc1_ne]
      ring
    rw [h1, h2, mul_zero, add_zero] at hcons
    unfold jOut at hcons
    have hk1_ne : p.k1 ≠ 0 := ne_of_gt p.h_k1
    have hbal : p.k1 * CaI = jVGCC + jIn p a := by linarith
    field_simp [hk1_ne]
    linarith
  · intro p jVGCC a1 a2 ha1 hlt
    unfold jIn
    have hpow : a1 ^ p.kexp < a2 ^ p.kexp :=
      Real.rpow_lt_rpow ha1 hlt p.h_kexp
    have hmul : p.kin * a1 ^ p.kexp < p.kin * a2 ^ p.kexp :=
      mul_lt_mul_of_pos_left hpow p.h_kin
    exact div_lt_div_of_pos_right (by linarith) p.h_k1

theorem solution_ip3r_gate_invariance : TargetIP3RGateInvariance := by
  constructor
  · intro p CaI IP3 hCa hIP3
    have hq : 0 < q2Rate p IP3 := q2Rate_pos p hIP3
    have hden : 0 < q2Rate p IP3 + CaI := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold dhGate
      simp only [sub_zero, mul_one, mul_zero]
      exact mul_pos p.h_a2 hq
    · unfold dhGate
      simp only [sub_self, mul_zero, zero_sub, mul_one, neg_lt_zero]
      exact mul_pos p.h_a2 hCa
    · unfold hGateEq
      exact div_pos hq hden
    · unfold hGateEq
      exact (div_lt_one hden).mpr (by linarith)
    · unfold dhGate hGateEq
      have hden_ne : q2Rate p IP3 + CaI ≠ 0 := ne_of_gt hden
      field_simp [hden_ne]
      ring
  · intro p Ca1 Ca2 IP3 hIP3 hCa1 hlt
    have hq : 0 < q2Rate p IP3 := q2Rate_pos p hIP3
    have hden1 : 0 < q2Rate p IP3 + Ca1 := by linarith
    unfold hGateEq
    exact div_lt_div_of_pos_left hq hden1 (by linarith)

theorem solution_multipathway_abeta_monotonicity : TargetMultiPathwayAbetaMonotonicity := by
  constructor
  · intro p a1 a2 CaI hCa hlt
    unfold jPLCdFlux
    have hnum_fac : 0 < CaI + (1 - p.alpha) * p.k4 := by
      have : 0 < (1 - p.alpha) * p.k4 := mul_pos (by linarith [p.h_alpha_hi]) p.h_k4
      linarith
    have hden : 0 < CaI + p.k4 := by linarith [p.h_k4]
    have hrate : p.v4 + p.kPLCd * a1 < p.v4 + p.kPLCd * a2 := by
      have : p.kPLCd * a1 < p.kPLCd * a2 := mul_lt_mul_of_pos_left hlt p.h_kPLCd
      linarith
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hrate hnum_fac) hden
  · intro p a1 a2 CaI CaER ha1 hlt hCaI hgrad
    unfold jRyRFlux
    have hCa3 : 0 < CaI ^ 3 := pow_pos hCaI 3
    have hbase1 : 0 < p.kd + p.kRyR * a1 := by nlinarith [p.h_kd, p.h_kRyR, ha1]
    have hbase_lt : p.kd + p.kRyR * a1 < p.kd + p.kRyR * a2 := by
      have : p.kRyR * a1 < p.kRyR * a2 := mul_lt_mul_of_pos_left hlt p.h_kRyR
      linarith
    have hcube_lt : (p.kd + p.kRyR * a1) ^ 3 < (p.kd + p.kRyR * a2) ^ 3 :=
      pow_lt_pow_left₀ hbase_lt (le_of_lt hbase1) (by norm_num)
    have hden1 : 0 < (p.kd + p.kRyR * a1) ^ 3 + CaI ^ 3 := by
      have : 0 < (p.kd + p.kRyR * a1) ^ 3 := pow_pos hbase1 3
      linarith
    have hnum : 0 < p.k2 * CaI ^ 3 := mul_pos p.h_k2 hCa3
    have hfrac_lt :
        p.k2 * CaI ^ 3 / ((p.kd + p.kRyR * a2) ^ 3 + CaI ^ 3) <
          p.k2 * CaI ^ 3 / ((p.kd + p.kRyR * a1) ^ 3 + CaI ^ 3) :=
      div_lt_div_of_pos_left hnum hden1 (by linarith)
    exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hgrad)

end BioProblems.Proofs.AlzheimerAstrocyteCalcium
