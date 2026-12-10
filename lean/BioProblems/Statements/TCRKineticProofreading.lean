import Mathlib

/-!
# BioProblems Statement: T-Cell Receptor Kinetic Proofreading Exponential Discrimination
Problem ID: `tcr-kinetic-proofreading-specificity-tradeoff`
Source: McKeithan (1995), PNAS 92(11), 5042-5046 (DOI: 10.1073/pnas.92.11.5042)
License: MIT
-/

namespace BioProblems.Statements.TCRKineticProofreading

/-- Steady-state attenuation factor along an `N`-step irreversible McKeithan kinetic
proofreading chain with forward phosphorylation rate `kp` and unbinding rate `koff`:
`C_N / C_0 = (kp / (kp + koff)) ^ N`. -/
noncomputable def chainTransmission (kp koff : ℝ) (N : ℕ) : ℝ :=
  (kp / (kp + koff)) ^ N

/-- Discrimination ratio between a cognate agonist ligand (`koff1`) and a faster-unbinding
self-ligand (`koff2 > koff1`). -/
noncomputable def discriminationRatio (kp koff1 koff2 : ℝ) (N : ℕ) : ℝ :=
  chainTransmission kp koff1 N / chainTransmission kp koff2 N

/-- Non-vacuity witness: concrete agonist/self unbinding rates (`koff1 = 1 < koff2 = 4`)
and phosphorylation rate (`kp = 1`) giving strict amplification at `N = 3`. -/
theorem nonvacuous :
    ∃ (kp koff1 koff2 : ℝ) (N : ℕ),
      0 < kp ∧ 0 < koff1 ∧ koff1 < koff2 ∧ 1 ≤ N ∧
      1 < discriminationRatio kp koff1 koff2 N := by
  refine ⟨1, 1, 4, 3, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  unfold discriminationRatio chainTransmission
  norm_num

/-- Target H1: For any `kp > 0`, `0 < koff1 < koff2`, and `N ≥ 1`:
1. Exact exponential discrimination identity `D_N = ((kp + koff2) / (kp + koff1)) ^ N`;
2. Strict amplification `D_N > 1` and strict step-wise gain `D_N < D_{N+1}`;
3. Strict sensitivity cost `chainTransmission kp koff1 (N + 1) < chainTransmission kp koff1 N`. -/
def TargetH1 : Prop :=
  ∀ (kp koff1 koff2 : ℝ) (N : ℕ),
    0 < kp → 0 < koff1 → koff1 < koff2 → 1 ≤ N →
    discriminationRatio kp koff1 koff2 N = ((kp + koff2) / (kp + koff1)) ^ N ∧
    1 < discriminationRatio kp koff1 koff2 N ∧
    discriminationRatio kp koff1 koff2 N < discriminationRatio kp koff1 koff2 (N + 1) ∧
    chainTransmission kp koff1 (N + 1) < chainTransmission kp koff1 N

end BioProblems.Statements.TCRKineticProofreading
