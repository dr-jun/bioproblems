import BioProblems.Statements.AntibioticCyclingMixing

/-!
# Verified Proofs for Optimal Antibiotic Stewardship (Cycling vs. Mixing)

Machine-checked Lean 4 proofs for Beardmore, Peña-Miller, Gori & Iredell (2017), *Mol. Biol. Evol.*:
1. Static cohort clinical information advantage (`solution_clinical_information_advantage`).
2. Two-strain invariance and instantaneous bang-bang burden minimization
   (`solution_two_strain_bang_bang_control`).
3. Symmetric mixing vs. static monotherapy steady-state trade-off
   (`solution_symmetric_mixing_vs_monotherapy`).
-/

namespace BioProblems.Proofs.AntibioticCyclingMixing

open BioProblems.Statements.AntibioticCyclingMixing

theorem solution_clinical_information_advantage : TargetClinicalInformationAdvantage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q a ha0 ha1
    unfold expectedAppropriate
    have h1 : 1 - p ≤ max (1 - p) (1 - q) := le_max_left _ _
    have h2 : 1 - q ≤ max (1 - p) (1 - q) := le_max_right _ _
    nlinarith
  · intro p q
    unfold expectedAppropriate
    rcases le_total p q with hpq | hqp
    · rw [max_eq_left (by linarith : 1 - q ≤ 1 - p), abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_right (by linarith : 1 - p ≤ 1 - q), abs_of_nonneg (by linarith)]
      ring
  · intro p q a hpq ha0 ha1
    unfold expectedAppropriate
    nlinarith
  · intro p q a hqp ha0 ha1
    unfold expectedAppropriate
    nlinarith

theorem solution_two_strain_bang_bang_control : TargetTwoStrainBangBangControl := by
  refine ⟨?_, ?_, ?_⟩
  · intro P a I1 I2
    unfold dI1 dI2
    constructor
    · nlinarith [P.h_m1]
    · nlinarith [P.h_m2]
  · intro P a I1 I2 ha0 ha1
    unfold dTotal dI1 dI2 bangBangAlloc
    split_ifs with h
    · nlinarith
    · have hlt : P.g1 * I1 < P.g2 * I2 := lt_of_not_ge h
      nlinarith
  · intro P I1 I2
    unfold dTotal dI1 dI2 bangBangAlloc
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]
      ring
    · have hlt : P.g1 * I1 < P.g2 * I2 := lt_of_not_ge h
      rw [abs_of_neg (by linarith)]
      ring

theorem solution_symmetric_mixing_vs_monotherapy : TargetSymmetricMixingVsMonotherapy := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hm1 hm2
    unfold dI1 dI2
    rw [hm1, hm2]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro P g hm1 hm2 hg1 hg2 hlt
    have hg_pos : 0 < g := by rw [← hg1]; exact P.h_g1
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · unfold dI1
      rw [hm1, hg1]
      ring
    · unfold dI2
      rw [hm2, hg2]
      ring
  · intro P g I1 I2 hm1 hm2 hg1 hg2 hge hI1 hI2 hSpos
    unfold dTotal dI1 dI2
    rw [hm1, hm2, hg1, hg2]
    have hident :
        0 + I1 * (1 - I1 - I2) - g * (1 / 2) * I1 +
          (0 + I2 * (1 - I1 - I2) - g * (1 - 1 / 2) * I2) =
        (I1 + I2) * (1 - g / 2 - (I1 + I2)) := by ring
    rw [hident]
    have hneg : 1 - g / 2 - (I1 + I2) < 0 := by linarith
    exact mul_neg_of_pos_of_neg hSpos hneg

end BioProblems.Proofs.AntibioticCyclingMixing
