import BioProblems.Statements.MyosinVProcessivityKinetics

/-!
# Formal Proofs for A Kinetic Model Describing the Processivity of Myosin-V (*Biophys. J.*)

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 myosin-V mechanochemical cycle
theorem suites and the verbatim published erratum in `Eq. (eq:disp)` (`L1236`) omitting the
square `^2` in Fisher-Kolomeisky's 2-state dispersion formula (causing a factor-of-2 diffusion
error in the irreversible Erlang-2 limit) for Skau, Hoyle, and Turner (2006, `arXiv:q-bio/0606014`).
-/

namespace BioProblems.MyosinVProcessivityKinetics

noncomputable section

/-! ### Suite 1: Main-Cycle Thermodynamic Flux Ratio Exact Cancellation (`Eq. eq:Gamma`, L424-L427) -/

theorem solution_main_cycle_thermodynamic_flux_ratio :
    -- All activation barriers `G_2..G_5`, attempt times `tau, tau_d`, elastic strain `E_strain`,
    -- and quadratic Hookean work `(1/2) f_ex^2 / k_H` cancel identically in `Gamma = prod_{j=1}^5 (u_j / w_j)`!
    ∀ tau tauD kBT kH fEx dW dD Estrain b G2b G3b G4b G5b dG2 dG3 dG4 dG5 ATP ADP Pi : ℝ,
      0 < tau → 0 < tauD → 0 < kBT → 0 < kH → 0 < ATP → 0 < ADP → 0 < Pi →
      let u1 := tauD⁻¹
      let w2 := tauD⁻¹ * Real.exp (-(Estrain - fEx * (dW - (1 / 2) * fEx / kH)) / kBT)
      let u2 := tauD⁻¹ * Real.exp (-(G2b + fEx * (dD + (1 / 2) * fEx / kH) + b * Estrain) / kBT)
      let w3 := tauD⁻¹ * Real.exp (-(G2b + dG2) / kBT)
      let u3 := tau⁻¹ * Real.exp (-G3b / kBT)
      let w4 := Pi * tau⁻¹ * Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT)
      let u4 := tau⁻¹ * Real.exp (-G4b / kBT)
      let w5 := ADP * tau⁻¹ * Real.exp (-(G4b + dG4) / kBT)
      let u5 := ATP * tau⁻¹ * Real.exp (-G5b / kBT)
      let w1 := tau⁻¹ * Real.exp (-(G5b + dG5) / kBT)
      let dGhyd := kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)
      (u1 / w1) * (u2 / w2) * (u3 / w3) * (u4 / w4) * (u5 / w5) =
        Real.exp (dGhyd / kBT) * Real.exp (-(fEx * (dW + dD)) / kBT) := by
  intro tau tauD kBT kH fEx dW dD Estrain b G2b G3b G4b G5b dG2 dG3 dG4 dG5 ATP ADP Pi
    htau htauD hkBT hkH hATP hADP hPi
  dsimp only
  have htau0 : tau ≠ 0 := ne_of_gt htau
  have htauD0 : tauD ≠ 0 := ne_of_gt htauD
  have hkBT0 : kBT ≠ 0 := ne_of_gt hkBT
  have hADP0 : ADP ≠ 0 := ne_of_gt hADP
  have hPi0 : Pi ≠ 0 := ne_of_gt hPi
  have hconc : Real.exp ((kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)) / kBT) =
      (ATP / (ADP * Pi)) * Real.exp ((dG2 + dG3 + dG4 + dG5) / kBT) := by
    have hsp : (kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)) / kBT =
        Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5) / kBT := by
      field_simp [hkBT0]
    rw [hsp, Real.exp_add, Real.exp_log (by positivity)]
  rw [hconc, mul_assoc (ATP / (ADP * Pi)), ← Real.exp_add]
  have hgroup :
      (tauD⁻¹ / (tau⁻¹ * Real.exp (-(G5b + dG5) / kBT))) *
      (tauD⁻¹ * Real.exp (-(G2b + fEx * (dD + 1 / 2 * fEx / kH) + b * Estrain) / kBT) /
        (tauD⁻¹ * Real.exp (-(Estrain - fEx * (dW - 1 / 2 * fEx / kH)) / kBT))) *
      (tau⁻¹ * Real.exp (-G3b / kBT) / (tauD⁻¹ * Real.exp (-(G2b + dG2) / kBT))) *
      (tau⁻¹ * Real.exp (-G4b / kBT) / (Pi * tau⁻¹ * Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT))) *
      (ATP * tau⁻¹ * Real.exp (-G5b / kBT) / (ADP * tau⁻¹ * Real.exp (-(G4b + dG4) / kBT))) =
      (ATP / (ADP * Pi)) *
      (Real.exp (-(G2b + fEx * (dD + 1 / 2 * fEx / kH) + b * Estrain) / kBT) *
       Real.exp (-G3b / kBT) * Real.exp (-G4b / kBT) * Real.exp (-G5b / kBT) /
       (Real.exp (-(G5b + dG5) / kBT) *
        Real.exp (-(Estrain - fEx * (dW - 1 / 2 * fEx / kH)) / kBT) *
        Real.exp (-(G2b + dG2) / kBT) *
        Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT) *
        Real.exp (-(G4b + dG4) / kBT))) := by
    field_simp [htau0, htauD0, hADP0, hPi0,
      ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _),
      ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _)]
  rw [hgroup]
  congr 1
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  field_simp [hkBT0, ne_of_gt hkH]
  ring

/-! ### Suite 2: Exact Force-Independence of Futile ATP Hydrolysis Cycle (`L1128`) -/

theorem solution_futile_cycle_force_independence :
    -- In the futile cycle `Gamma_2 = (u_{6,2} u_2 u_3 u_{4,6}) / (w_{6,4} w_{2,6} w_3 w_4)`,
    -- BOTH external force `f_ex` AND strain `E_strain` cancel identically, yielding `exp(dG_hyd / kBT)`!
    ∀ tau tauD kBT kH fEx dD Estrain b alpha G2b G3b G4b G5b dG2 dG3 dG4 dG5 ATP ADP Pi : ℝ,
      0 < tau → 0 < tauD → 0 < kBT → 0 < kH → 0 < ATP → 0 < ADP → 0 < Pi →
      let u2 := tauD⁻¹ * Real.exp (-(G2b + fEx * (dD + (1 / 2) * fEx / kH) + b * Estrain) / kBT)
      let w3 := tauD⁻¹ * Real.exp (-(G2b + dG2) / kBT)
      let u3 := tau⁻¹ * Real.exp (-G3b / kBT)
      let w4 := Pi * tau⁻¹ * Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT)
      let u4 := tau⁻¹ * Real.exp (-G4b / kBT)
      let w5 := ADP * tau⁻¹ * Real.exp (-(G4b + dG4) / kBT)
      let u5 := ATP * tau⁻¹ * Real.exp (-G5b / kBT)
      let w1 := tau⁻¹ * Real.exp (-(G5b + dG5) / kBT)
      let u46 := u4 * Real.exp (-alpha * Estrain / kBT)
      let w64 := w5 * Real.exp (-alpha * Estrain / kBT)
      let u62 := u5
      let w26 := w1 * Real.exp (-Estrain / kBT) * Real.exp (-fEx * (dD + (1 / 2) * fEx / kH) / kBT)
      let dGhyd := kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)
      (u62 * u2 * u3 * u46) / (w64 * w26 * w3 * w4) = Real.exp (dGhyd / kBT) := by
  intro tau tauD kBT kH fEx dD Estrain b alpha G2b G3b G4b G5b dG2 dG3 dG4 dG5 ATP ADP Pi
    htau htauD hkBT hkH hATP hADP hPi
  dsimp only
  have htau0 : tau ≠ 0 := ne_of_gt htau
  have htauD0 : tauD ≠ 0 := ne_of_gt htauD
  have hkBT0 : kBT ≠ 0 := ne_of_gt hkBT
  have hADP0 : ADP ≠ 0 := ne_of_gt hADP
  have hPi0 : Pi ≠ 0 := ne_of_gt hPi
  have hconc : Real.exp ((kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)) / kBT) =
      (ATP / (ADP * Pi)) * Real.exp ((dG2 + dG3 + dG4 + dG5) / kBT) := by
    have hsp : (kBT * Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5)) / kBT =
        Real.log (ATP / (ADP * Pi)) + (dG2 + dG3 + dG4 + dG5) / kBT := by
      field_simp [hkBT0]
    rw [hsp, Real.exp_add, Real.exp_log (by positivity)]
  rw [hconc]
  have hgroup :
      (ATP * tau⁻¹ * Real.exp (-G5b / kBT) *
       (tauD⁻¹ * Real.exp (-(G2b + fEx * (dD + 1 / 2 * fEx / kH) + b * Estrain) / kBT)) *
       (tau⁻¹ * Real.exp (-G3b / kBT)) *
       (tau⁻¹ * Real.exp (-G4b / kBT) * Real.exp (-alpha * Estrain / kBT))) /
      (ADP * tau⁻¹ * Real.exp (-(G4b + dG4) / kBT) * Real.exp (-alpha * Estrain / kBT) *
       (tau⁻¹ * Real.exp (-(G5b + dG5) / kBT) * Real.exp (-Estrain / kBT) *
        Real.exp (-fEx * (dD + 1 / 2 * fEx / kH) / kBT)) *
       (tauD⁻¹ * Real.exp (-(G2b + dG2) / kBT)) *
       (Pi * tau⁻¹ * Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT))) =
      (ATP / (ADP * Pi)) *
      (Real.exp (-G5b / kBT) *
       Real.exp (-(G2b + fEx * (dD + 1 / 2 * fEx / kH) + b * Estrain) / kBT) *
       Real.exp (-G3b / kBT) * Real.exp (-G4b / kBT) * Real.exp (-alpha * Estrain / kBT) /
       (Real.exp (-(G4b + dG4) / kBT) * Real.exp (-alpha * Estrain / kBT) *
        Real.exp (-(G5b + dG5) / kBT) * Real.exp (-Estrain / kBT) *
        Real.exp (-fEx * (dD + 1 / 2 * fEx / kH) / kBT) *
        Real.exp (-(G2b + dG2) / kBT) *
        Real.exp (-(G3b + dG3 - (1 - b) * Estrain) / kBT))) := by
    field_simp [htau0, htauD0, hADP0, hPi0,
      ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _),
      ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _), ne_of_gt (Real.exp_pos _),
      ne_of_gt (Real.exp_pos _)]
  rw [hgroup]
  congr 1
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  field_simp [hkBT0, ne_of_gt hkH]
  ring

/-! ### Suite 3: 7-State Master Equation Probability Conservation & Detachment Loss (`L1013-L1026`) -/

theorem solution_7state_master_equation_probability_loss :
    ∀ u1 u2 u3 u4 u5 u7 u27 u46 u62 w1 w2 w3 w4 w5 w26 w64 w72 P1 P2 P3 P4 P5 P6 P7 : ℝ,
      totalProbDot u1 u2 u3 u4 u5 u7 u27 u46 u62 w1 w2 w3 w4 w5 w26 w64 w72 P1 P2 P3 P4 P5 P6 P7 =
        -(u7 * P7) := by
  intros
  unfold totalProbDot
  ring

/-! ### Suite 4: Similarity-Renormalization Cycle Gauge Invariance (`L1070-L1079`) -/

theorem solution_similarity_renormalization_cycle_invariance :
    (∀ u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 p1 p2 p3 p4 p5 : ℝ,
      p1 ≠ 0 → p2 ≠ 0 → p3 ≠ 0 → p4 ≠ 0 → p5 ≠ 0 →
      w1 ≠ 0 → w2 ≠ 0 → w3 ≠ 0 → w4 ≠ 0 → w5 ≠ 0 →
      ((u1 * (p2 / p1)) / (w1 * (p5 / p1))) *
      ((u2 * (p3 / p2)) / (w2 * (p1 / p2))) *
      ((u3 * (p4 / p3)) / (w3 * (p2 / p3))) *
      ((u4 * (p5 / p4)) / (w4 * (p3 / p4))) *
      ((u5 * (p1 / p5)) / (w5 * (p4 / p5))) =
        (u1 / w1) * (u2 / w2) * (u3 / w3) * (u4 / w4) * (u5 / w5)) ∧
    (∀ u62 u2 u3 u46 w64 w26 w3 w4 p2 p3 p4 p6 : ℝ,
      p2 ≠ 0 → p3 ≠ 0 → p4 ≠ 0 → p6 ≠ 0 →
      w64 ≠ 0 → w26 ≠ 0 → w3 ≠ 0 → w4 ≠ 0 →
      ((u62 * (p2 / p6)) * (u2 * (p3 / p2)) * (u3 * (p4 / p3)) * (u46 * (p6 / p4))) /
      ((w64 * (p4 / p6)) * (w26 * (p6 / p2)) * (w3 * (p2 / p3)) * (w4 * (p3 / p4))) =
        (u62 * u2 * u3 * u46) / (w64 * w26 * w3 * w4)) := by
  refine ⟨?_, ?_⟩
  · intro u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 p1 p2 p3 p4 p5 hp1 hp2 hp3 hp4 hp5 hw1 hw2 hw3 hw4 hw5
    field_simp [hp1, hp2, hp3, hp4, hp5, hw1, hw2, hw3, hw4, hw5]
  · intro u62 u2 u3 u46 w64 w26 w3 w4 p2 p3 p4 p6 hp2 hp3 hp4 hp6 hw64 hw26 hw3 hw4
    field_simp [hp2, hp3, hp4, hp6, hw64, hw26, hw3, hw4]

/-! ### Suite 5: Effective 2-State Bounds & Verbatim Erratum in `Eq. (eq:disp)` (`L1236` Missing Square `^2`) -/

theorem solution_effective_2state_backwards_dwell_and_diffusion_audit :
    -- Backward step probability bounds & forward-drift dominance
    (∀ u0 u1 w0 w1 : ℝ, 0 < u0 → 0 < u1 → 0 < w0 → 0 < w1 →
      0 < backwardProb u0 u1 w0 w1 ∧ backwardProb u0 u1 w0 w1 < 1 ∧
      (backwardProb u0 u1 w0 w1 < 1 / 2 ↔ w0 * w1 < u0 * u1) ∧
      0 < dwellTime u0 u1 w0 w1) ∧
    -- Verbatim erratum in `Eq. (eq:disp)` (`L1236`): missing square on `(u0 u1 / (w0 w1) - 1)` creates exact gap
    -- `D_printed - D_exact = (u0 u1 - w0 w1) * (u0 u1 - 2 w0 w1) * d^2 / S^3` (wait: exact algebraic gap!)
    (∀ u0 u1 w0 w1 d : ℝ, 0 < u0 → 0 < u1 → 0 < w0 → 0 < w1 →
      let S := u0 + u1 + w0 + w1
      diffusionPrinted u0 u1 w0 w1 d - diffusionExact u0 u1 w0 w1 d =
        (u0 * u1 - w0 * w1) * (u0 * u1 - 2 * w0 * w1) * d ^ 2 / S ^ 3) ∧
    -- Concrete witness (`u0=u1=2, w0=w1=1, d=1`): exact `D = 3/8` vs printed `D = 29/72 > 3/8`!
    (diffusionExact 2 2 1 1 1 = 3 / 8 ∧ diffusionPrinted 2 2 1 1 1 = 29 / 72) := by
  refine ⟨?_, ?_, nonvacuous.2⟩
  · intro u0 u1 w0 w1 hu0 hu1 hw0 hw1
    unfold backwardProb dwellTime
    have hden : 0 < u0 * u1 + w0 * w1 := by positivity
    refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by nlinarith), ?_, by positivity⟩
    rw [div_lt_div_iff₀ hden (by norm_num)]
    constructor <;> intro h <;> linarith
  · intro u0 u1 w0 w1 d hu0 hu1 hw0 hw1
    dsimp only
    unfold diffusionPrinted diffusionExact
    have hS : u0 + u1 + w0 + w1 ≠ 0 := by positivity
    have hw : w0 * w1 ≠ 0 := by positivity
    field_simp [hS, hw]
    ring

end

end BioProblems.MyosinVProcessivityKinetics
