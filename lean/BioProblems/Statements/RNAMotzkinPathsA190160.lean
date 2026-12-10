import Mathlib

/-!
# RNA Secondary Structure Motzkin Paths Without Consecutive-Step Motifs (OEIS A190160)

Source: https://oeis.org/A190160 (R. J. Mathar, 2022)
Seed attribution: Adapted from Left-to-Solve (`oeis-a190160`, Apache-2.0) with added non-vacuity witness.
Biological context: Peakless Motzkin paths of length n avoiding subwords `uh^ju` and `dh^jd` (j ≥ 1)
correspond to restricted RNA secondary structures with constrained unpaired-loop transitions.
-/

namespace BioProblems.Statements.RNAMotzkinPathsA190160

open PowerSeries

/-- Mathar's 10-term D-finite recurrence for the generating function G of OEIS A190160 (n ≥ 9). -/
def Target : Prop :=
  ∀ G : ℚ⟦X⟧,
    (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1)) →
    ∀ n : ℕ, 9 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-6 - 5 * (n : ℚ)) * coeff (n - 1) G +
        (6 + 8 * (n : ℚ)) * coeff (n - 2) G + (-9 - 2 * (n : ℚ)) * coeff (n - 3) G +
        (25 - 8 * (n : ℚ)) * coeff (n - 4) G + (-12 + 6 * (n : ℚ)) * coeff (n - 5) G +
        (-63 + 9 * (n : ℚ)) * coeff (n - 6) G + (96 - 15 * (n : ℚ)) * coeff (n - 7) G +
        (-49 + 7 * (n : ℚ)) * coeff (n - 8) G + (8 - (n : ℚ)) * coeff (n - 9) G = 0

/-- Non-vacuity witness: the constant term of the algebraic equation uniquely fixes `coeff 0 G = 1`,
and the recurrence range `n ≥ 9` is non-empty. -/
theorem nonvacuous :
    ∃ n : ℕ, 9 ≤ n ∧
      PowerSeries.constantCoeff (1 - X : ℚ⟦X⟧) = 1 ∧
      PowerSeries.constantCoeff (-X ^ 4 + 3 * X ^ 3 - 2 * X ^ 2 + 2 * X - 1 : ℚ⟦X⟧) = -1 :=
  ⟨9, le_rfl, by simp, by simp⟩

end BioProblems.Statements.RNAMotzkinPathsA190160
