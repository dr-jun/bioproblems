import BioProblems.Statements.SeizureIonDynamics

/-!
# Verified Proofs for Sodium–Potassium Ion Dynamics and Seizure Excitability

Machine-checked Lean 4 proofs for Cressman, Ullah, Ziburkus, Schiff & Barreto (2009),
*J. Comput. Neurosci.* 26(2):159–170:
1. Pump & glial buffering strict bounds and monotonicity (`solution_pump_glia_properties`).
2. Exact 3:2 electrogenic ATPase cancellation, K⁺ trapping bound & clearance uniqueness
   (`solution_electrogenic_cancellation_and_trap`).
3. Nernst reversal-potential monotonicity (`solution_nernst_seizure_monotonicity`).
-/

namespace BioProblems.Proofs.SeizureIonDynamics

open BioProblems.Statements.SeizureIonDynamics

theorem solution_pump_glia_properties : TargetPumpGliaProperties := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p Nai Ko
    unfold Ipump
    have he1 : 0 < Real.exp ((25 - Nai) / 3) := Real.exp_pos _
    have he2 : 0 < Real.exp (11 / 2 - Ko) := Real.exp_pos _
    have hd1 : 1 < 1 + Real.exp ((25 - Nai) / 3) := by linarith
    have hd2 : 1 < 1 + Real.exp (11 / 2 - Ko) := by linarith
    have hprod_gt : 1 < (1 + Real.exp ((25 - Nai) / 3)) * (1 + Real.exp (11 / 2 - Ko)) := by
      nlinarith
    have hprod_pos : 0 < (1 + Real.exp ((25 - Nai) / 3)) * (1 + Real.exp (11 / 2 - Ko)) := by
      linarith
    constructor
    · exact div_pos p.h_rho hprod_pos
    · rw [div_lt_iff₀ hprod_pos]
      nlinarith [p.h_rho]
  · intro p Ko
    unfold Iglia
    have he : 0 < Real.exp ((18 - Ko) / (5 / 2)) := Real.exp_pos _
    have hd : 1 < 1 + Real.exp ((18 - Ko) / (5 / 2)) := by linarith
    have hpos : 0 < 1 + Real.exp ((18 - Ko) / (5 / 2)) := by linarith
    constructor
    · exact div_pos p.h_Gglia hpos
    · rw [div_lt_iff₀ hpos]
      nlinarith [p.h_Gglia]
  · intro p Nai1 Nai2 Ko hlt
    unfold Ipump
    have hexp : Real.exp ((25 - Nai2) / 3) < Real.exp ((25 - Nai1) / 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2pos : 0 < 1 + Real.exp (11 / 2 - Ko) := by linarith [Real.exp_pos (11 / 2 - Ko)]
    have h1pos : 0 < 1 + Real.exp ((25 - Nai2) / 3) := by linarith [Real.exp_pos ((25 - Nai2) / 3)]
    have hden_lt :
        (1 + Real.exp ((25 - Nai2) / 3)) * (1 + Real.exp (11 / 2 - Ko)) <
        (1 + Real.exp ((25 - Nai1) / 3)) * (1 + Real.exp (11 / 2 - Ko)) :=
      mul_lt_mul_of_pos_right (by linarith) h2pos
    exact div_lt_div_of_pos_left p.h_rho (mul_pos h1pos h2pos) hden_lt
  · intro p Nai Ko1 Ko2 hlt
    unfold Ipump
    have hexp : Real.exp (11 / 2 - Ko2) < Real.exp (11 / 2 - Ko1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h1pos : 0 < 1 + Real.exp ((25 - Nai) / 3) := by linarith [Real.exp_pos ((25 - Nai) / 3)]
    have h2pos : 0 < 1 + Real.exp (11 / 2 - Ko2) := by linarith [Real.exp_pos (11 / 2 - Ko2)]
    have hden_lt :
        (1 + Real.exp ((25 - Nai) / 3)) * (1 + Real.exp (11 / 2 - Ko2)) <
        (1 + Real.exp ((25 - Nai) / 3)) * (1 + Real.exp (11 / 2 - Ko1)) :=
      mul_lt_mul_of_pos_left (by linarith) h1pos
    exact div_lt_div_of_pos_left p.h_rho (mul_pos h1pos h2pos) hden_lt
  · intro p Ko1 Ko2 hlt
    unfold Iglia
    have hexp : Real.exp ((18 - Ko2) / (5 / 2)) < Real.exp ((18 - Ko1) / (5 / 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpos : 0 < 1 + Real.exp ((18 - Ko2) / (5 / 2)) := by
      linarith [Real.exp_pos ((18 - Ko2) / (5 / 2))]
    exact div_lt_div_of_pos_left p.h_Gglia hpos (by linarith)

theorem solution_electrogenic_cancellation_and_trap : TargetElectrogenicCancellationAndTrap := by
  have hprops := solution_pump_glia_properties
  refine ⟨?_, ?_, ?_⟩
  · intro p IK INa Nai Ko
    unfold dKo dNai
    have hb_ne : p.beta ≠ 0 := ne_of_gt p.h_beta
    field_simp [hb_ne]
    ring
  · intro p IK Imax Nai Ko hIK hKo
    unfold dKo Idiff
    have hpump_pos : 0 < Ipump p Nai Ko := (hprops.1 p Nai Ko).1
    have hglia_pos : 0 < Iglia p Ko := (hprops.2.1 p Ko).1
    have heps_ne : p.eps ≠ 0 := ne_of_gt p.h_eps
    have hdiff_ge : p.gamma * Imax ≤ p.eps * (Ko - p.koInf) := by
      have h1 : p.gamma * Imax / p.eps ≤ Ko - p.koInf := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt p.h_eps)
      have h3 : p.eps * (p.gamma * Imax / p.eps) = p.gamma * Imax := by
        field_simp [heps_ne]
      linarith
    have hIK_bound : -p.gamma * IK ≤ p.gamma * Imax := by
      nlinarith [p.h_gamma]
    have hbp : 0 < 2 * p.beta * Ipump p Nai Ko := by nlinarith [p.h_beta, hpump_pos]
    linarith
  · intro p Ko1 Ko2 hlt
    have hglia_lt : Iglia p Ko1 < Iglia p Ko2 := hprops.2.2.2.2 p Ko1 Ko2 hlt
    have hdiff_lt : Idiff p Ko1 < Idiff p Ko2 := by
      unfold Idiff
      nlinarith [p.h_eps]
    linarith

theorem solution_nernst_seizure_monotonicity : TargetNernstSeizureMonotonicity := by
  refine ⟨?_, ?_, ?_⟩
  · intro p Nai1 Nai2 hN1 hlt hNao2
    unfold VNa
    have hN2 : 0 < Nai2 := lt_trans hN1 hlt
    have hNao_lt : Nao p Nai2 < Nao p Nai1 := by
      unfold Nao
      nlinarith [p.h_beta]
    have hrat_pos : 0 < Nao p Nai2 / Nai2 := div_pos hNao2 hN2
    have hrat_lt : Nao p Nai2 / Nai2 < Nao p Nai1 / Nai1 := by
      rw [div_lt_div_iff₀ hN2 hN1]
      nlinarith
    have hlog : Real.log (Nao p Nai2 / Nai2) < Real.log (Nao p Nai1 / Nai1) :=
      Real.log_lt_log hrat_pos hrat_lt
    exact mul_lt_mul_of_pos_left hlog p.h_RTF
  · intro p Nai Ko1 Ko2 hK1 hlt hKi
    unfold VK
    have hrat_pos : 0 < Ko1 / Ki p Nai := div_pos hK1 hKi
    have hrat_lt : Ko1 / Ki p Nai < Ko2 / Ki p Nai := div_lt_div_of_pos_right hlt hKi
    have hlog : Real.log (Ko1 / Ki p Nai) < Real.log (Ko2 / Ki p Nai) :=
      Real.log_lt_log hrat_pos hrat_lt
    exact mul_lt_mul_of_pos_left hlog p.h_RTF
  · intro p Nai1 Nai2 Ko hlt hKo hKi2
    unfold VK
    have hKi_lt : Ki p Nai2 < Ki p Nai1 := by
      unfold Ki
      linarith
    have hKi1 : 0 < Ki p Nai1 := lt_trans hKi2 hKi_lt
    have hrat_pos : 0 < Ko / Ki p Nai1 := div_pos hKo hKi1
    have hrat_lt : Ko / Ki p Nai1 < Ko / Ki p Nai2 := div_lt_div_of_pos_left hKo hKi2 hKi_lt
    have hlog : Real.log (Ko / Ki p Nai1) < Real.log (Ko / Ki p Nai2) :=
      Real.log_lt_log hrat_pos hrat_lt
    exact mul_lt_mul_of_pos_left hlog p.h_RTF

end BioProblems.Proofs.SeizureIonDynamics
