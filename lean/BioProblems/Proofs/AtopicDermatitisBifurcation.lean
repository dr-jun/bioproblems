import BioProblems.Statements.AtopicDermatitisBifurcation

/-!
# Verified Proofs for Atopic Dermatitis Hybrid-Switch Bifurcations and Treatment Shifts

Machine-checked Lean 4 proofs for Tanaka et al. (2018), *Journal of Theoretical Biology* 448:66–79:
1. Exact healthy equilibrium existence & unconditional linear asymptotic stability (`solution_healthy_stability`).
2. Exact boundary-equilibrium (BE) bifurcation threshold equivalence (`solution_be_bifurcation_threshold`).
3. Strict therapeutic widening of the healthy regime under antibiotics & emollients (`solution_treatment_shift_monotonicity`).
4. Exact stability characterization of the unhealthy equilibrium Jacobian `J_U` (`solution_unhealthy_jacobian_exact`).
-/

namespace BioProblems.Proofs.AtopicDermatitisBifurcation

open BioProblems.Statements.AtopicDermatitisBifurcation

private lemma c1_pos (p : ADParams) : 0 < c1 p := by
  unfold c1
  exact div_pos one_pos (by nlinarith [p.h_beta1, p.h_Cbar])

private lemma c2_pos (p : ADParams) : 0 < c2 p := by
  unfold c2
  exact div_pos one_pos (by nlinarith [p.h_beta2, p.h_Cbar])

private lemma c3_pos (p : ADParams) : 0 < c3 p := by
  unfold c3
  exact div_pos one_pos (by nlinarith [p.h_beta3, p.h_Cbar])

private lemma effKappaB_pos (p : ADParams) {R : ℝ} (hR : 0 ≤ R) : 0 < effKappaB p R := by
  unfold effKappaB
  have h1 : 0 < 1 + c2 p * p.gammaR * R := by
    have : 0 ≤ c2 p * p.gammaR * R := mul_nonneg (mul_nonneg (le_of_lt (c2_pos p)) (le_of_lt p.h_gammaR)) hR
    linarith
  have h2 : 0 < 1 + c3 p * p.gammaG * p.Gstar := by
    have : 0 ≤ c3 p * p.gammaG * p.Gstar :=
      mul_nonneg (mul_nonneg (le_of_lt (c3_pos p)) (le_of_lt p.h_gammaG)) p.h_Gstar
    linarith
  exact div_pos p.h_kappaB (mul_pos h1 h2)

private lemma effClearance_pos (p : ADParams) {R : ℝ} (hR : 0 ≤ R) : 0 < effClearance p R := by
  unfold effClearance
  have h1 : 0 ≤ c1 p * p.alphaI * R :=
    mul_nonneg (mul_nonneg (le_of_lt (c1_pos p)) (le_of_lt p.h_alphaI)) hR
  linarith [p.h_deltaP, p.h_Abar]

private lemma healthyB_pos (p : ADParams) : 0 < healthyB p := by
  unfold healthyB
  have hk : 0 < effKappaB p p.Roff := effKappaB_pos p p.h_Roff
  have hnum : 0 < effKappaB p p.Roff + p.Ebar := by linarith [p.h_Ebar]
  have hden : 0 < effKappaB p p.Roff + p.deltaB * p.Koff := by
    have : 0 ≤ p.deltaB * p.Koff := mul_nonneg (le_of_lt p.h_deltaB) p.h_Koff
    linarith
  exact div_pos hnum hden

private lemma one_plus_gammaB_healthyB_pos (p : ADParams) : 0 < 1 + p.gammaB * healthyB p := by
  have : 0 < p.gammaB * healthyB p := mul_pos p.h_gammaB (healthyB_pos p)
  linarith

theorem solution_healthy_stability : TargetHealthyEquilibriumStability := by
  intro p
  have hB : 0 < healthyB p := healthyB_pos p
  have hcl : 0 < effClearance p p.Roff := effClearance_pos p p.h_Roff
  have hk : 0 < effKappaB p p.Roff := effKappaB_pos p p.h_Roff
  have hgb : 0 < 1 + p.gammaB * healthyB p := one_plus_gammaB_healthyB_pos p
  have hdenB : 0 < effKappaB p p.Roff + p.deltaB * p.Koff := by
    have : 0 ≤ p.deltaB * p.Koff := mul_nonneg (le_of_lt p.h_deltaB) p.h_Koff
    linarith
  have hP : 0 < healthyP p := by
    unfold healthyP
    exact div_pos (mul_pos p.h_Penv p.h_kappaP) (mul_pos hcl hgb)
  refine ⟨hB, hP, ?_, ?_, ?_, ?_⟩
  · unfold pDot healthyP
    have hcl_ne : effClearance p p.Roff ≠ 0 := ne_of_gt hcl
    have hgb_ne : 1 + p.gammaB * healthyB p ≠ 0 := ne_of_gt hgb
    field_simp [hcl_ne, hgb_ne]
    ring
  · unfold bDot healthyB
    have hd_ne : effKappaB p p.Roff + p.deltaB * p.Koff ≠ 0 := ne_of_gt hdenB
    field_simp [hd_ne]
    ring
  · unfold jacobianAt
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    linarith
  · unfold jacobianAt
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, mul_zero, zero_mul, sub_zero, neg_mul, mul_neg, neg_neg]
    exact mul_pos hcl hdenB

theorem solution_be_bifurcation_threshold : TargetBEBifurcationThreshold := by
  intro p
  unfold healthyP kappaPPlus
  have hcl : 0 < effClearance p p.Roff := effClearance_pos p p.h_Roff
  have hgb : 0 < 1 + p.gammaB * healthyB p := one_plus_gammaB_healthyB_pos p
  have hden : 0 < effClearance p p.Roff * (1 + p.gammaB * healthyB p) := mul_pos hcl hgb
  rw [div_lt_iff₀ hden, lt_div_iff₀ p.h_Penv]
  constructor <;> intro h <;> linarith

theorem solution_treatment_shift_monotonicity : TargetTreatmentShiftMonotonicity := by
  constructor
  · intro p A1 A2 h1 h2 hlt
    set p1 : ADParams := { p with Abar := A1, h_Abar := h1 }
    set p2 : ADParams := { p with Abar := A2, h_Abar := h2 }
    have hB_eq : healthyB p1 = healthyB p2 := rfl
    have hgb : 0 < 1 + p.gammaB * healthyB p1 := one_plus_gammaB_healthyB_pos p1
    have hPplus : 0 < p.Pplus := lt_trans p.h_Pminus p.h_Pord
    have hcl_lt : effClearance p1 p1.Roff < effClearance p2 p2.Roff := by
      unfold effClearance c1
      simp only [p1, p2]
      linarith
    unfold kappaPPlus
    rw [← hB_eq]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcl_lt hgb) hPplus) p.h_Penv
  · intro p E1 E2 h1 h2 hKoff hlt
    set p1 : ADParams := { p with Ebar := E1, h_Ebar := h1 }
    set p2 : ADParams := { p with Ebar := E2, h_Ebar := h2 }
    have hk : 0 < effKappaB p p.Roff := effKappaB_pos p p.h_Roff
    have hden : 0 < effKappaB p p.Roff + p.deltaB * p.Koff := by
      have : 0 < p.deltaB * p.Koff := mul_pos p.h_deltaB hKoff
      linarith
    have hB_lt : healthyB p1 < healthyB p2 := by
      unfold healthyB
      have hk1 : effKappaB p1 p1.Roff = effKappaB p p.Roff := rfl
      have hk2 : effKappaB p2 p2.Roff = effKappaB p p.Roff := rfl
      rw [hk1, hk2]
      exact div_lt_div_of_pos_right (by simpa [p1, p2] using hlt) hden
    refine ⟨hB_lt, ?_⟩
    have hcl : 0 < effClearance p p.Roff := effClearance_pos p p.h_Roff
    have hPplus : 0 < p.Pplus := lt_trans p.h_Pminus p.h_Pord
    have hcl1 : effClearance p1 p1.Roff = effClearance p p.Roff := rfl
    have hcl2 : effClearance p2 p2.Roff = effClearance p p.Roff := rfl
    unfold kappaPPlus
    rw [hcl1, hcl2]
    have hgb_lt : 1 + p.gammaB * healthyB p1 < 1 + p.gammaB * healthyB p2 := by
      have : p.gammaB * healthyB p1 < p.gammaB * healthyB p2 :=
        mul_lt_mul_of_pos_left hB_lt p.h_gammaB
      linarith
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgb_lt hcl) hPplus) p.h_Penv

theorem solution_unhealthy_jacobian_exact : TargetUnhealthyJacobianExact := by
  intro p BU KU hBU hKU
  have hcl : 0 < effClearance p p.Ron := effClearance_pos p (le_of_lt p.h_Ron)
  have hk : 0 < effKappaB p p.Ron := effKappaB_pos p (le_of_lt p.h_Ron)
  have hdiag2 : 0 < effKappaB p p.Ron + p.deltaB * KU := by
    have : 0 < p.deltaB * KU := mul_pos p.h_deltaB hKU
    linarith
  unfold jacobianAt
  constructor
  · simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    linarith
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    have hrew :
        -effClearance p p.Ron * -(effKappaB p p.Ron + p.deltaB * KU) -
            -p.Penv * p.kappaP * p.gammaB / (1 + p.gammaB * BU) ^ 2 * (-p.deltaB * p.mon * BU) =
          effClearance p p.Ron * (effKappaB p p.Ron + p.deltaB * KU) -
            p.Penv * p.kappaP * p.gammaB / (1 + p.gammaB * BU) ^ 2 * (p.deltaB * p.mon * BU) := by
      ring
    rw [hrew, sub_pos]

end BioProblems.Proofs.AtopicDermatitisBifurcation
