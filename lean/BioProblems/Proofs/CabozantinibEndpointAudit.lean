import BioProblems.Statements.CabozantinibEndpointAudit
open BioProblems.Statements.CabozantinibEndpointAudit

namespace BioProblems.Proofs.CabozantinibEndpointAudit

/- PMC8645912, Pharmacokinetic analysis, Results and Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8645912/ -/
theorem solution_incompatible (i j : ℕ) : ¬roundsTo i 34 643 ∧ ¬roundsTo j 42 735 := by
  unfold roundsTo
  constructor <;> omega

theorem solution_reverse (i j : ℕ) : roundsTo i 42 643 ∧ roundsTo j 34 735 ↔ i=27 ∧ j=25 := by
  unfold roundsTo
  constructor <;> omega

theorem solution_toxicity (i j : ℕ) :
    (roundsTo i 30 633 ↔ i=19) ∧ ¬roundsTo j 46 653 ∧ roundsTo 30 46 652 := by
  unfold roundsTo
  refine ⟨?_,?_,?_⟩ <;> omega

theorem solution_time (a d h : ℝ) (hh : 0<h) :
    (a-d/h)+(d-24)/h=a-24/h ∧ ((d-24)/h≤0 ↔ d≤24) := by
  constructor
  · ring
  · rw [div_nonpos_iff]
    constructor
    · rintro (⟨_,h⟩|⟨h,_⟩) <;> linarith
    · intro hd; right;exact ⟨by linarith,hh.le⟩

theorem solution_sign :
    ((12:ℝ)-24)/99<0 ∧ (24-(12:ℝ))/99>0 ∧ -((12:ℝ)-24)/99=(24-12)/99 := by norm_num

end BioProblems.Proofs.CabozantinibEndpointAudit
