import BioProblems.Statements.AlzheimerAntiAmyloidControl

/-!
# Verified Proofs for Personalized Optimal Anti-Amyloid-β Therapy in Alzheimer's Disease

Machine-checked Lean 4 proofs for Hao, Lenhart & Petrella (2022), *PLOS Comput. Biol.*:
1. Controlled amyloid-β clearance threshold and unique plaque equilibrium (`solution_amyloid_clearance_threshold`).
2. Global convexity and unique Pontryagin optimal dosing projection (`solution_pontryagin_optimal_dose`).
3. Downstream biomarker cascade monotonicity and carrying-capacity invariance (`solution_cascade_monotonicity`).
-/

namespace BioProblems.Proofs.AlzheimerAntiAmyloidControl

open BioProblems.Statements.AlzheimerAntiAmyloidControl

theorem solution_amyloid_clearance_threshold : TargetAmyloidClearanceThreshold := by
  refine ⟨?_, ?_, ?_⟩
  · intro p u A hu hA
    unfold dAbeta
    have h1 : 0 < p.lamA * A * (A / p.KA) :=
      mul_pos (mul_pos p.h_lamA hA) (div_pos hA p.h_KA)
    have h2 : p.lamA * A * (1 - A / p.KA) - u * A =
        (p.lamA - u) * A - p.lamA * A * (A / p.KA) := by ring
    rw [h2]
    have h3 : (p.lamA - u) * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hA)
    linarith
  · intro p u hu0 hult
    have hlam_ne : p.lamA ≠ 0 := ne_of_gt p.h_lamA
    have hKA_ne : p.KA ≠ 0 := ne_of_gt p.h_KA
    have h1mu : 0 < 1 - u / p.lamA := by
      have : u / p.lamA < 1 := (div_lt_one p.h_lamA).mpr hult
      linarith
    have heq_pos : 0 < abetaEq p u := mul_pos p.h_KA h1mu
    have heq_le : abetaEq p u ≤ p.KA := by
      unfold abetaEq
      have hdiv : 0 ≤ u / p.lamA := div_nonneg hu0 (le_of_lt p.h_lamA)
      nlinarith [p.h_KA]
    have hfac : ∀ A : ℝ, dAbeta p u A = (p.lamA / p.KA) * A * (abetaEq p u - A) := by
      intro A
      unfold dAbeta abetaEq
      field_simp [hlam_ne, hKA_ne]
      ring
    refine ⟨heq_pos, heq_le, ?_, ?_, ?_⟩
    · rw [hfac, sub_self, mul_zero]
    · intro A hA0 hAlt
      rw [hfac]
      exact mul_pos (mul_pos (div_pos p.h_lamA p.h_KA) hA0) (sub_pos.mpr hAlt)
    · intro A hAgt
      rw [hfac]
      have hA0 : 0 < A := lt_trans heq_pos hAgt
      have hneg : abetaEq p u - A < 0 := sub_neg.mpr hAgt
      exact mul_neg_of_pos_of_neg (mul_pos (div_pos p.h_lamA p.h_KA) hA0) hneg
  · intro p u1 u2 hlt
    unfold abetaEq
    have hdiv : u1 / p.lamA < u2 / p.lamA := div_lt_div_of_pos_right hlt p.h_lamA
    nlinarith [p.h_KA]

theorem solution_pontryagin_optimal_dose : TargetPontryaginOptimalDose := by
  intro eps lam1 A H0 umax heps humax
  set c : ℝ := lam1 * A / (2 * eps)
  set uStar : ℝ := optimalDose eps lam1 A umax
  have heps_ne : eps ≠ 0 := ne_of_gt heps
  have hcomplete : ∀ u : ℝ,
      hamiltonian eps lam1 A H0 u - hamiltonian eps lam1 A H0 uStar =
        eps * (u - uStar) ^ 2 + 2 * eps * (uStar - c) * (u - uStar) := by
    intro u
    unfold hamiltonian
    have h2ec : lam1 * A = 2 * eps * c := by
      dsimp only [c]
      field_simp [heps_ne]
    rw [h2ec]
    ring
  have huStar_eq : uStar = min umax (max 0 c) := rfl
  have huStar_lo : 0 ≤ uStar := by
    rw [huStar_eq]
    exact le_min (le_of_lt humax) (le_max_left 0 c)
  have huStar_hi : uStar ≤ umax := by
    rw [huStar_eq]
    exact min_le_left umax (max 0 c)
  have hvi : ∀ u : ℝ, 0 ≤ u → u ≤ umax → 0 ≤ (uStar - c) * (u - uStar) := by
    intro u hu0 hum
    by_cases hc0 : c ≤ 0
    · have hmax : max 0 c = 0 := max_eq_left hc0
      have hmin : uStar = 0 := by
        rw [huStar_eq, hmax, min_eq_right (le_of_lt humax)]
      rw [hmin]
      nlinarith
    · have hc0' : 0 < c := lt_of_not_ge hc0
      by_cases hcm : umax ≤ c
      · have hmax : max 0 c = c := max_eq_right (le_of_lt hc0')
        have hmin : uStar = umax := by
          rw [huStar_eq, hmax, min_eq_left hcm]
        rw [hmin]
        nlinarith
      · have hcm' : c < umax := lt_of_not_ge hcm
        have hmax : max 0 c = c := max_eq_right (le_of_lt hc0')
        have hmin : uStar = c := by
          rw [huStar_eq, hmax, min_eq_right (le_of_lt hcm')]
        rw [hmin, sub_self, zero_mul]
  refine ⟨⟨huStar_lo, huStar_hi⟩, ?_, ?_⟩
  · intro u hu0 hum
    have hdiff := hcomplete u
    have hv := hvi u hu0 hum
    have hsq : 0 ≤ eps * (u - uStar) ^ 2 := mul_nonneg (le_of_lt heps) (sq_nonneg _)
    have hlin : 0 ≤ 2 * eps * (uStar - c) * (u - uStar) := by
      have : 2 * eps * (uStar - c) * (u - uStar) = (2 * eps) * ((uStar - c) * (u - uStar)) := by ring
      rw [this]
      exact mul_nonneg (by linarith) hv
    linarith
  · intro u hu0 hum heq
    have hdiff := hcomplete u
    have hv := hvi u hu0 hum
    have hlin : 0 ≤ 2 * eps * (uStar - c) * (u - uStar) := by
      have : 2 * eps * (uStar - c) * (u - uStar) = (2 * eps) * ((uStar - c) * (u - uStar)) := by ring
      rw [this]
      exact mul_nonneg (by linarith) hv
    have hsq0 : eps * (u - uStar) ^ 2 ≤ 0 := by linarith
    have hsq_nonneg : 0 ≤ (u - uStar) ^ 2 := sq_nonneg _
    have hsq_zero : (u - uStar) ^ 2 = 0 := by nlinarith
    have hsub : u - uStar = 0 := sq_eq_zero_iff.mp hsq_zero
    linarith

theorem solution_cascade_monotonicity : TargetCascadeMonotonicity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p u hu
    unfold dAbeta
    constructor
    · ring
    · rw [div_self (ne_of_gt p.h_KA)]
      nlinarith [p.h_KA, hu]
  · intro p A1 A2 tauP hA htau
    unfold dTauP
    have hfac : 0 < 1 - tauP / p.KTau := by
      have : tauP / p.KTau < 1 := (div_lt_one p.h_KTau).mpr htau
      linarith
    have hmul : p.lamTau * A1 < p.lamTau * A2 := mul_lt_mul_of_pos_left hA p.h_lamTau
    exact mul_lt_mul_of_pos_right hmul hfac
  · intro p tauO tauP1 tauP2 N htau hN
    unfold dNeuro
    have hfac : 0 < 1 - N / p.KN := by
      have : N / p.KN < 1 := (div_lt_one p.h_KN).mpr hN
      linarith
    have hsum : p.lamNTauO * tauO + p.lamNTauP * tauP1 < p.lamNTauO * tauO + p.lamNTauP * tauP2 := by
      have : p.lamNTauP * tauP1 < p.lamNTauP * tauP2 := mul_lt_mul_of_pos_left htau p.h_lamNTauP
      linarith
    exact mul_lt_mul_of_pos_right hsum hfac
  · intro p N1 N2 tauP1 tauP2 C hN htau hC
    unfold dCog
    have hfac : 0 < 1 - C / p.KC := by
      have : C / p.KC < 1 := (div_lt_one p.h_KC).mpr hC
      linarith
    have h1 : p.lamCN * N1 ≤ p.lamCN * N2 := mul_le_mul_of_nonneg_left hN (le_of_lt p.h_lamCN)
    have h2 : p.lamCTau * tauP1 < p.lamCTau * tauP2 := mul_lt_mul_of_pos_left htau p.h_lamCTau
    exact mul_lt_mul_of_pos_right (by linarith) hfac
  · intro p A tauO tauP N hA htauO htauP hN
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dTauP
      simp only [zero_div, sub_zero, mul_one]
      exact mul_nonneg (le_of_lt p.h_lamTau) hA
    · unfold dTauP
      rw [div_self (ne_of_gt p.h_KTau), sub_self, mul_zero]
    · unfold dNeuro
      simp only [zero_div, sub_zero, mul_one]
      nlinarith [p.h_lamNTauO, p.h_lamNTauP, htauO, htauP]
    · unfold dNeuro
      rw [div_self (ne_of_gt p.h_KN), sub_self, mul_zero]
    · unfold dCog
      simp only [zero_div, sub_zero, mul_one]
      nlinarith [p.h_lamCN, p.h_lamCTau, hN, htauP]
    · unfold dCog
      rw [div_self (ne_of_gt p.h_KC), sub_self, mul_zero]

end BioProblems.Proofs.AlzheimerAntiAmyloidControl
