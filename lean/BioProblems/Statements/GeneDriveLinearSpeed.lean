import Mathlib

/-!
# BioProblems Statement: Gene-Drive Pulled Wave Linear Speed Threshold
Problem ID: `gene-drive-spatial-spread-critical-wave`
Source: arXiv:2210.13935 (2022)
License: MIT
-/

namespace BioProblems.Statements.GeneDriveLinearSpeed

/-- Leading-edge characteristic quadratic `P(D, r, v, λ) = D λ² - v λ + r` for a
monotone/nonnegative spatial travelling-wave decay profile `e^{-λ z}`. -/
def charPoly (D r v lam : ℝ) : ℝ := D * lam ^ 2 - v * lam + r

/-- Linear spreading speed `v_lin = 2 √(D r)`. -/
noncomputable def vLin (D r : ℝ) : ℝ := 2 * Real.sqrt (D * r)

/-- Non-vacuity witness: unit diffusivity `D = 1` and effective invasion rate `r = 1`
give critical linear wave speed `v_lin = 2` with double root `λ = 1`. -/
theorem nonvacuous :
    ∃ D r lam : ℝ, 0 < D ∧ 0 < r ∧ 0 < lam ∧
      vLin D r = 2 ∧ charPoly D r (vLin D r) lam = 0 := by
  refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold vLin; norm_num
  · unfold charPoly vLin; norm_num

/-- Target H1: For every diffusivity `D > 0` and net leading-edge growth rate `r > 0`:
1. Sub-critical speed exclusion: for `0 ≤ v < vLin D r`, `0 < charPoly D r v lam` for all `lam : ℝ`
   (no real exponential decay profile exists below `v_lin`);
2. Critical double root: at `v = vLin D r`, `lam* = √(r / D) > 0` satisfies `charPoly = 0`;
3. Super-critical root existence: for every `v ≥ vLin D r`, there exists `lam > 0`
   with `charPoly D r v lam = 0`. -/
def TargetH1 : Prop :=
  ∀ D r : ℝ, 0 < D → 0 < r →
    (∀ v lam : ℝ, 0 ≤ v → v < vLin D r → 0 < charPoly D r v lam) ∧
    (0 < Real.sqrt (r / D) ∧ charPoly D r (vLin D r) (Real.sqrt (r / D)) = 0) ∧
    (∀ v : ℝ, vLin D r ≤ v → ∃ lam : ℝ, 0 < lam ∧ charPoly D r v lam = 0)

end BioProblems.Statements.GeneDriveLinearSpeed
