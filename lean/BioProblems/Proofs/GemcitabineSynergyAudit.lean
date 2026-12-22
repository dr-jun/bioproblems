import BioProblems.Statements.GemcitabineSynergyAudit
open BioProblems.Statements.GemcitabineSynergyAudit

namespace BioProblems.Proofs.GemcitabineSynergyAudit

/- PMC3514173 · MTS assay, Combination Index Analysis and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3514173/ -/
theorem solution_complement (t c : ℝ) (hc : 0 < c) :
    viable t c + blocked t c = 100 := by
  unfold viable blocked
  field_simp
  ring

theorem solution_ambiguity (t c : ℝ) (hc : 0 < c) :
    viable t c = blocked t c ↔ 2*t=c := by
  rw [viable,blocked,div_left_inj' hc.ne']
  constructor <;> intro h <;> linarith

theorem solution_control :
    viable 1 1 = 100 ∧ blocked 1 1 = 0 ∧ viable 0 1 = 0 ∧ blocked 0 1 = 100 := by
  norm_num [viable,blocked]

theorem solution_table :
    ([0.36,0.87,0.79,1.65,1.26,0.91,1.38,1.57,1.28,1.18] : List ℚ).map interaction
      = [-1,-1,-1,1,1,0,1,1,1,1] ∧ interaction 0.9=0 ∧ interaction 1.1=0 := by
  norm_num [interaction]

theorem solution_tail : Nat.choose 4 3 * Nat.choose 6 0 * 30 = Nat.choose 10 3 := by decide

end BioProblems.Proofs.GemcitabineSynergyAudit
