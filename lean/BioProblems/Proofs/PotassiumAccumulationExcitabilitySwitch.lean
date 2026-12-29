import BioProblems.Statements.PotassiumAccumulationExcitabilitySwitch

/-!
# Formal Proofs for Activity-Mediated Potassium Accumulation & Excitability Switching

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
both verbatim published `Eq. (8)` errata (discontinuous jump `I_maxp / 2` at `[Na+]_i = [Na]_s`
and reversed sigmoid exponent `+k_Na * ([Na+]_i - [Na]_s)` causing `I_pump` to strictly decrease
with sodium under the published `k_Na = 0.1 / mM > 0`) for Contreras et al. (2021, *PLoS Comput.
Biol.* 17(5):e1008510, `PMC8205125.xml`).
-/

namespace BioProblems.PotassiumAccumulationExcitabilitySwitch

noncomputable section

/-! ### Suite 1: Nernst & Goldman-Hodgkin-Katz Leak Potential Enclosure (`Eqs. 5-7`) -/

theorem solution_ghk_leak_potential_enclosure :
    (∀ rtOverF pK pNa kOut kIn naOut naIn : ℝ,
      0 < rtOverF → 0 ≤ pK → 0 ≤ pNa → 0 < pK + pNa →
      0 < kOut → 0 < kIn → 0 < naOut → 0 < naIn →
      min (nernstPotential rtOverF kOut kIn) (nernstPotential rtOverF naOut naIn) ≤
        ghkLeakPotential rtOverF pK pNa kOut kIn naOut naIn ∧
      ghkLeakPotential rtOverF pK pNa kOut kIn naOut naIn ≤
        max (nernstPotential rtOverF kOut kIn) (nernstPotential rtOverF naOut naIn)) ∧
    (∀ rtOverF pK kOut kIn naOut naIn : ℝ, 0 < pK →
      ghkLeakPotential rtOverF pK 0 kOut kIn naOut naIn = nernstPotential rtOverF kOut kIn) ∧
    (∀ rtOverF pNa kOut kIn naOut naIn : ℝ, 0 < pNa →
      ghkLeakPotential rtOverF 0 pNa kOut kIn naOut naIn = nernstPotential rtOverF naOut naIn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt pK pNa kO kI nO nI hrt hpK hpNa hpSum hkO hkI hnO hnI
    unfold ghkLeakPotential nernstPotential
    have hden : 0 < pK * kI + pNa * nI := by
      rcases lt_or_eq_of_le hpK with h1 | h1
      · have : 0 ≤ pNa * nI := mul_nonneg hpNa (le_of_lt hnI)
        nlinarith [mul_pos h1 hkI]
      · rw [← h1] at hpSum; simp only [zero_add] at hpSum
        have : 0 ≤ pK * kI := mul_nonneg hpK (le_of_lt hkI)
        nlinarith [mul_pos hpSum hnI]
    have hnum : 0 < pK * kO + pNa * nO := by
      rcases lt_or_eq_of_le hpK with h1 | h1
      · have : 0 ≤ pNa * nO := mul_nonneg hpNa (le_of_lt hnO)
        nlinarith [mul_pos h1 hkO]
      · rw [← h1] at hpSum; simp only [zero_add] at hpSum
        have : 0 ≤ pK * kO := mul_nonneg hpK (le_of_lt hkO)
        nlinarith [mul_pos hpSum hnO]
    have hratio : min (kO / kI) (nO / nI) ≤ (pK * kO + pNa * nO) / (pK * kI + pNa * nI) ∧
        (pK * kO + pNa * nO) / (pK * kI + pNa * nI) ≤ max (kO / kI) (nO / nI) := by
      constructor
      · rw [le_div_iff₀ hden]
        have h1 : min (kO / kI) (nO / nI) * kI ≤ kO :=
          (le_div_iff₀ hkI).mp (min_le_left _ _)
        have h2 : min (kO / kI) (nO / nI) * nI ≤ nO :=
          (le_div_iff₀ hnI).mp (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left h1 hpK, mul_le_mul_of_nonneg_left h2 hpNa]
      · rw [div_le_iff₀ hden]
        have h1 : kO ≤ max (kO / kI) (nO / nI) * kI :=
          (div_le_iff₀ hkI).mp (le_max_left _ _)
        have h2 : nO ≤ max (kO / kI) (nO / nI) * nI :=
          (div_le_iff₀ hnI).mp (le_max_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left h1 hpK, mul_le_mul_of_nonneg_left h2 hpNa]
    rcases le_total (kO / kI) (nO / nI) with hkn | hnk
    · have hlog : Real.log (kO / kI) ≤ Real.log (nO / nI) :=
        Real.log_le_log (div_pos hkO hkI) hkn
      have hmin_eq : min (rt * Real.log (kO / kI)) (rt * Real.log (nO / nI)) = rt * Real.log (kO / kI) :=
        min_eq_left (mul_le_mul_of_nonneg_left hlog (le_of_lt hrt))
      have hmax_eq : max (rt * Real.log (kO / kI)) (rt * Real.log (nO / nI)) = rt * Real.log (nO / nI) :=
        max_eq_right (mul_le_mul_of_nonneg_left hlog (le_of_lt hrt))
      rw [hmin_eq, hmax_eq]
      rw [min_eq_left hkn, max_eq_right hkn] at hratio
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hkO hkI) hratio.1) (le_of_lt hrt),
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hnum hden) hratio.2) (le_of_lt hrt)⟩
    · have hlog : Real.log (nO / nI) ≤ Real.log (kO / kI) :=
        Real.log_le_log (div_pos hnO hnI) hnk
      have hmin_eq : min (rt * Real.log (kO / kI)) (rt * Real.log (nO / nI)) = rt * Real.log (nO / nI) :=
        min_eq_right (mul_le_mul_of_nonneg_left hlog (le_of_lt hrt))
      have hmax_eq : max (rt * Real.log (kO / kI)) (rt * Real.log (nO / nI)) = rt * Real.log (kO / kI) :=
        max_eq_left (mul_le_mul_of_nonneg_left hlog (le_of_lt hrt))
      rw [hmin_eq, hmax_eq]
      rw [min_eq_right hnk, max_eq_left hnk] at hratio
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hnO hnI) hratio.1) (le_of_lt hrt),
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hnum hden) hratio.2) (le_of_lt hrt)⟩
  · intro rt pK kO kI nO nI hpK
    unfold ghkLeakPotential nernstPotential
    simp only [zero_mul, add_zero, mul_div_mul_left _ _ (ne_of_gt hpK)]
  · intro rt pNa kO kI nO nI hpNa
    unfold ghkLeakPotential nernstPotential
    simp only [zero_mul, zero_add, mul_div_mul_left _ _ (ne_of_gt hpNa)]

/-! ### Suite 2: Total Potassium Mass Conservation & 3:2 Pump Stoichiometry (`Eqs. 9-11`) -/

theorem solution_potassium_mass_conservation_and_pump_stoichiometry :
    -- Exact total K+ mass conservation: `Vol_e * d[K+]_o/dt + Vol_i * d[K+]_i/dt = 0` (`Eq. 11`)
    (∀ dki volI volE : ℝ, volE ≠ 0 →
      volE * dKOut dki volI volE + volI * dki = 0) ∧
    -- Exact 3:2 Na+/K+-ATPase stoichiometry eliminates pump current in `2 d[Na+]_i/dt + 3 d[K+]_i/dt` (`Eqs. 9-10`)
    (∀ rho F iPump iNa iLNa iK iLK : ℝ,
      2 * dNaIn rho F iPump iNa iLNa + 3 * dKIn rho F iPump iK iLK =
        (rho / F) * (-2 * (iNa + iLNa) - 3 * (iK + iLK))) := by
  refine ⟨?_, ?_⟩
  · intro dki volI volE hE
    unfold dKOut
    field_simp [hE]; ring
  · intro rho F iPump iNa iLNa iK iLK
    unfold dNaIn dKIn; ring

/-! ### Suite 3: Bi-Exponential Decay Monotonicity & Midpoint Convexity (`Eq. 13`) -/

theorem solution_biexponential_decay_monotonicity_and_convexity :
    (∀ dFast dSlow dSS tauFast tauSlow t : ℝ,
      0 < dFast → 0 < dSlow → dSS < biExpDecay dFast dSlow dSS tauFast tauSlow t) ∧
    (∀ dFast dSlow dSS tauFast tauSlow t1 t2 : ℝ,
      0 < dFast → 0 < dSlow → 0 < tauFast → 0 < tauSlow → t1 < t2 →
      biExpDecay dFast dSlow dSS tauFast tauSlow t2 <
        biExpDecay dFast dSlow dSS tauFast tauSlow t1) ∧
    (∀ dFast dSlow dSS tauFast tauSlow t1 t2 : ℝ,
      0 ≤ dFast → 0 ≤ dSlow →
      biExpDecay dFast dSlow dSS tauFast tauSlow ((t1 + t2) / 2) ≤
        (biExpDecay dFast dSlow dSS tauFast tauSlow t1 +
          biExpDecay dFast dSlow dSS tauFast tauSlow t2) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dF dS dSS tF tS t hdF hdS
    unfold biExpDecay
    have h1 : 0 < dF * Real.exp (-t / tF) := mul_pos hdF (Real.exp_pos _)
    have h2 : 0 < dS * Real.exp (-t / tS) := mul_pos hdS (Real.exp_pos _)
    linarith
  · intro dF dS dSS tF tS t1 t2 hdF hdS htF htS hlt
    unfold biExpDecay
    have he1 : Real.exp (-t2 / tF) < Real.exp (-t1 / tF) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) htF)
    have he2 : Real.exp (-t2 / tS) < Real.exp (-t1 / tS) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) htS)
    have hm1 : dF * Real.exp (-t2 / tF) < dF * Real.exp (-t1 / tF) := mul_lt_mul_of_pos_left he1 hdF
    have hm2 : dS * Real.exp (-t2 / tS) < dS * Real.exp (-t1 / tS) := mul_lt_mul_of_pos_left he2 hdS
    linarith
  · intro dF dS dSS tF tS t1 t2 hdF hdS
    unfold biExpDecay
    have hexp_mid : ∀ a b : ℝ, Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
      intro a b
      have hsq : 0 ≤ (Real.exp (a / 2) - Real.exp (b / 2)) ^ 2 := sq_nonneg _
      have h1 : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [sq, ← Real.exp_add]; ring_nf
      have h3 : Real.exp (a / 2) * Real.exp (b / 2) = Real.exp ((a + b) / 2) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have h1 := hexp_mid (-t1 / tF) (-t2 / tF)
    have h2 := hexp_mid (-t1 / tS) (-t2 / tS)
    have hr1 : (-t1 / tF + -t2 / tF) / 2 = -((t1 + t2) / 2) / tF := by ring
    have hr2 : (-t1 / tS + -t2 / tS) / 2 = -((t1 + t2) / 2) / tS := by ring
    rw [hr1] at h1; rw [hr2] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 hdF
    have hm2 := mul_le_mul_of_nonneg_left h2 hdS
    linarith

/-! ### Suite 4: Corrected Physiological Sodium Pump Monotonicity & Bounds -/

theorem solution_corrected_sodium_pump_monotonicity_and_bounds :
    (∀ iMaxp kNa naS na : ℝ, 0 < iMaxp →
      0 < correctedPump iMaxp kNa naS na ∧ correctedPump iMaxp kNa naS na < iMaxp) ∧
    (∀ iMaxp kNa naS : ℝ, correctedPump iMaxp kNa naS naS = iMaxp / 2) ∧
    (∀ iMaxp kNa naS na1 na2 : ℝ, 0 < iMaxp → 0 < kNa → na1 < na2 →
      correctedPump iMaxp kNa naS na1 < correctedPump iMaxp kNa naS na2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro iMaxp kNa naS na hM
    unfold correctedPump
    have he : 0 < Real.exp (-kNa * (na - naS)) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp (-kNa * (na - naS)) := by linarith
    refine ⟨div_pos hM hden, ?_⟩
    rw [div_lt_iff₀ hden]; nlinarith
  · intro iMaxp kNa naS
    unfold correctedPump
    simp only [sub_self, mul_zero, Real.exp_zero]; ring
  · intro iMaxp kNa naS na1 na2 hM hk hlt
    unfold correctedPump
    have hexp : Real.exp (-kNa * (na2 - naS)) < Real.exp (-kNa * (na1 - naS)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hd2 : 0 < 1 + Real.exp (-kNa * (na2 - naS)) := by linarith [Real.exp_pos (-kNa * (na2 - naS))]
    have hd1 : 0 < 1 + Real.exp (-kNa * (na1 - naS)) := by linarith [Real.exp_pos (-kNa * (na1 - naS))]
    exact div_lt_div_of_pos_left hM hd2 (by linarith)

/-! ### Suite 5: Verbatim Published `Eq. (8)` Errata (Jump Discontinuity & Reversed Monotonicity) -/

theorem solution_verbatim_erratum_eq8_pump_sign_and_discontinuity :
    -- Erratum 1: Under published `k_Na > 0` (`0.1 / mM`), printed Eq. (8) is STRICTLY DECREASING for `na > naS`,
    -- AND bounded ABOVE by `I_maxp / 2` for all `na > naS` (reversed physiological activation)!
    (∀ iMaxp kNa naS na1 na2 : ℝ, 0 < iMaxp → 0 < kNa → naS < na1 → na1 < na2 →
      printedPump iMaxp kNa naS na2 < printedPump iMaxp kNa naS na1 ∧
      printedPump iMaxp kNa naS na1 < iMaxp / 2) ∧
    -- Erratum 2: Jump discontinuity at `na = naS`: `printedPump(naS) = 0`, yet for every `eps > 0` small enough
    -- (`kNa * eps <= log 3`), `printedPump(naS + eps) >= I_maxp / 4` (cannot approach 0; right limit is `I_maxp / 2`)!
    (∀ iMaxp kNa naS eps : ℝ, 0 < iMaxp → 0 < kNa → 0 < eps → kNa * eps ≤ Real.log 3 →
      printedPump iMaxp kNa naS naS = 0 ∧
      iMaxp / 4 ≤ printedPump iMaxp kNa naS (naS + eps)) := by
  refine ⟨?_, ?_⟩
  · intro iMaxp kNa naS na1 na2 hM hk h1 h12
    unfold printedPump
    have hnot1 : ¬ na1 ≤ naS := not_le.mpr h1
    have hnot2 : ¬ na2 ≤ naS := not_le.mpr (lt_trans h1 h12)
    simp only [hnot1, hnot2, ↓reduceIte]
    have he1 : 1 < Real.exp (kNa * (na1 - naS)) := Real.one_lt_exp_iff.mpr (mul_pos hk (sub_pos.mpr h1))
    have he12 : Real.exp (kNa * (na1 - naS)) < Real.exp (kNa * (na2 - naS)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hd1 : 0 < 1 + Real.exp (kNa * (na1 - naS)) := by linarith
    refine ⟨div_lt_div_of_pos_left hM hd1 (by linarith), ?_⟩
    exact div_lt_div_of_pos_left hM (by norm_num) (by linarith)
  · intro iMaxp kNa naS eps hM hk heps hlog
    unfold printedPump
    have hnot : ¬ naS + eps ≤ naS := by linarith
    simp only [le_refl, ↓reduceIte, hnot]
    refine ⟨trivial, ?_⟩
    have hexp : Real.exp (kNa * (naS + eps - naS)) ≤ 3 := by
      have hr : kNa * (naS + eps - naS) = kNa * eps := by ring
      rw [hr]
      calc Real.exp (kNa * eps) ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr hlog
        _ = 3 := Real.exp_log (by norm_num)
    have hd : 0 < 1 + Real.exp (kNa * (naS + eps - naS)) := by
      linarith [Real.exp_pos (kNa * (naS + eps - naS))]
    exact div_le_div_of_nonneg_left (le_of_lt hM) hd (by linarith)

end

end BioProblems.PotassiumAccumulationExcitabilitySwitch
