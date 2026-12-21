import BioProblems.Statements.DuctalCopyEnergy
open BioProblems.Statements.DuctalCopyEnergy

namespace BioProblems.Proofs.DuctalCopyEnergy

/- PMC4256017 · Cellular Potts model, e001 and e002, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4256017/ -/
theorem solution_threshold (v u e f i j L M h : ℝ) :
    h+penalty (v+1) (u-1) (e+i) (f+j) L M - penalty v u e f L M ≤ 0 ↔
    h ≤ -2*L*(v-u+1)-M*(i*(2*e+i)+j*(2*f+j)) := by
  unfold penalty
  constructor <;> intro h1 <;> linarith
theorem solution_copy_ratio (d t : ℝ) (_ht : 0<t) :
    (if d≤0 then 1 else Real.exp (-d/t)) /
      (if -d≤0 then 1 else Real.exp (d/t)) = Real.exp (-d/t) := by
  rcases lt_trichotomy d 0 with h|h|h
  · rw [if_pos h.le, if_neg (by linarith : ¬ -d≤0),neg_div,Real.exp_neg,one_div]
  · simp [h]
  · rw [if_neg h.not_ge, if_pos (by linarith : -d≤0),div_one]

end BioProblems.Proofs.DuctalCopyEnergy
