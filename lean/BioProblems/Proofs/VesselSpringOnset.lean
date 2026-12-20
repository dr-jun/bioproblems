import BioProblems.Statements.VesselSpringOnset
open BioProblems.Statements.VesselSpringOnset

namespace BioProblems.Proofs.VesselSpringOnset

/- arXiv 1809.09217, Stroh system through stop_cond, lines 383–454
   https://arxiv.org/src/1809.09217 -/

theorem solution_all_charts (A C : Block) (h : ℝ) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (boundary A C h).mulVec v = 0) ↔
    (boundary A C h).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

theorem solution_chart (A C : Block) (h : ℝ) (ha : A.det ≠ 0) :
    (boundary A C h).det = 0 ↔ (C * A⁻¹ + h • (1 : Block)).det = 0 := by
  have e : boundary A C h = (C * A⁻¹ + h • (1 : Block)) * A := by
    rw [add_mul, mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha),
        mul_one, smul_mul_assoc, one_mul]
    rfl
  rw [e, Matrix.det_mul, mul_eq_zero, or_iff_left ha]

theorem solution_riccati (Z U V P Q R S : Block)
    (hu : U = P + Q * Z) (hv : V + Z * U = R + S * Z) :
    V = R + S * Z - Z * P - Z * Q * Z := by
  rw [hu, mul_add, ← mul_assoc] at hv
  rw [← hv]
  abel

end BioProblems.Proofs.VesselSpringOnset
