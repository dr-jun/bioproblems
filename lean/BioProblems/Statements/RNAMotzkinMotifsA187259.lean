import Mathlib

/-!
# RNA Secondary Structure Motzkin Loop Motifs Recurrence (OEIS A187259)

Source: https://oeis.org/A187259 (R. J. Mathar, 2022; corrected starting index n ≥ 8)
Seed attribution: Adapted from Left-to-Solve (`oeis-a187259`, Apache-2.0) with added non-vacuity witness.
Biological context: Enumerates `UH^jU`, `DH^jD`, and `DH^jU` (j > 0) unpaired-step motifs across
peakless Motzkin paths of length n modeling RNA secondary structures.
-/

namespace BioProblems.Statements.RNAMotzkinMotifsA187259

open PowerSeries

/-- Mathar's 8-term D-finite recurrence for OEIS A187259 (holds for all n ≥ 8; fails at n = 7 by -384922). -/
def Target : Prop :=
  ∀ T G : ℚ⟦X⟧,
    T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1) →
    ∀ n : ℕ, 8 ≤ n →
      (187991 + 145023 * (n : ℚ) - 42968 * (n : ℚ) ^ 2) * coeff n G +
        (187991 + 888062 * (n : ℚ) - 33354 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (6148317 - 5596253 * (n : ℚ) + 587317 * (n : ℚ) ^ 2) * coeff (n - 2) G +
        (-11020859 + 5720814 * (n : ℚ) - 549823 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (8169148 - 2521427 * (n : ℚ) + 176865 * (n : ℚ) ^ 2) * coeff (n - 4) G +
        (-18005842 + 6446371 * (n : ℚ) - 587317 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (19290494 - 6850333 * (n : ℚ) + 592791 * (n : ℚ) ^ 2) * coeff (n - 6) G +
        (-4957240 + 1767743 * (n : ℚ) - 143511 * (n : ℚ) ^ 2) * coeff (n - 7) G = 0

/-- Non-vacuity witness: the Motzkin radicand has nonzero constant term 1 and `n ≥ 8` is inhabited. -/
theorem nonvacuous :
    ∃ n : ℕ, 8 ≤ n ∧
      PowerSeries.constantCoeff (X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) = 1 :=
  ⟨8, le_rfl, by simp⟩

end BioProblems.Statements.RNAMotzkinMotifsA187259
