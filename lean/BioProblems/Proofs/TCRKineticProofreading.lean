import BioProblems.Statements.TCRKineticProofreading

/-!
# BioProblems Proof: T-Cell Receptor Kinetic Proofreading Exponential Discrimination (H1)
Problem ID: `tcr-kinetic-proofreading-specificity-tradeoff`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.TCRKineticProofreading

open BioProblems.Statements.TCRKineticProofreading

theorem solution_H1 : TargetH1 := by
  intro kp koff1 koff2 N hkp hk1 hk12 hN
  have hd1 : 0 < kp + koff1 := by linarith
  have hd2 : 0 < kp + koff2 := by linarith
  have hratio_eq : ∀ m : ℕ,
      discriminationRatio kp koff1 koff2 m = ((kp + koff2) / (kp + koff1)) ^ m := by
    intro m
    unfold discriminationRatio chainTransmission
    rw [← div_pow]
    congr 1
    have hkpne : kp ≠ 0 := ne_of_gt hkp
    have hd1ne : kp + koff1 ≠ 0 := ne_of_gt hd1
    have hd2ne : kp + koff2 ≠ 0 := ne_of_gt hd2
    field_simp [hkpne, hd1ne, hd2ne]
  have hbase : 1 < (kp + koff2) / (kp + koff1) := (one_lt_div hd1).2 (by linarith)
  have hbase_pos : 0 < (kp + koff2) / (kp + koff1) := by linarith
  have hpow_pos : 0 < ((kp + koff2) / (kp + koff1)) ^ N := pow_pos hbase_pos N
  have htrans_lt1 : kp / (kp + koff1) < 1 := (div_lt_one hd1).2 (by linarith)
  have htrans_pos : 0 < kp / (kp + koff1) := div_pos hkp hd1
  refine ⟨hratio_eq N, ?_, ?_, ?_⟩
  · rw [hratio_eq N]
    exact one_lt_pow₀ hbase (by omega)
  · rw [hratio_eq N, hratio_eq (N + 1), pow_succ]
    nlinarith
  · unfold chainTransmission
    rw [pow_succ]
    have htp : 0 < (kp / (kp + koff1)) ^ N := pow_pos htrans_pos N
    nlinarith

end BioProblems.Proofs.TCRKineticProofreading
