import Mathlib

/-!
# RNA Secondary Structure Motzkin Subword Enumeration (OEIS A190163)

Source: https://oeis.org/A190163 (R. J. Mathar, 2022)
Seed attribution: Adapted from Left-to-Solve (`oeis-a190163`, Apache-2.0) with added non-vacuity witness.
Biological context: Counts subwords `dh^ju` (j ≥ 1) across all peakless Motzkin paths of length n,
corresponding to unpaired-loop motifs separating paired stems in RNA secondary structures.
-/

namespace BioProblems.Statements.RNAMotzkinSubwordsA190163

open PowerSeries

/-- Mathar's 7-term D-finite recurrence for the generating function G of OEIS A190163 (n ≥ 6). -/
def Target : Prop :=
  ∀ T G : ℚ⟦X⟧,
    T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (T - 1) ^ 2 →
    ∀ n : ℕ, 6 ≤ n →
      (28 + 24 * (n : ℚ) - 4 * (n : ℚ) ^ 2) * coeff n G +
        (28 - 85 * (n : ℚ) + 13 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-41 + 52 * (n : ℚ) - 7 * (n : ℚ) ^ 2) * coeff (n - 2) G +
        (67 - 41 * (n : ℚ) + 5 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-197 + 103 * (n : ℚ) - 13 * (n : ℚ) ^ 2) * coeff (n - 4) G +
        (145 - 64 * (n : ℚ) + 7 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (-30 + 11 * (n : ℚ) - (n : ℚ) ^ 2) * coeff (n - 6) G = 0

/-- Non-vacuity witness: the Motzkin radicand has nonzero constant term 1 and `n ≥ 6` is inhabited. -/
theorem nonvacuous :
    ∃ n : ℕ, 6 ≤ n ∧
      PowerSeries.constantCoeff (X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) = 1 :=
  ⟨6, le_rfl, by simp⟩

end BioProblems.Statements.RNAMotzkinSubwordsA190163
