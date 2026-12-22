import BioProblems.Statements.DoseVolumeRank
open BioProblems.Statements.DoseVolumeRank

namespace BioProblems.Proofs.DoseVolumeRank

/- PMC5723521 · Target conformity, normal tissue sparing and ranking (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5723521/ -/
theorem solution_total (v cap loss : ℝ) (hl : 0 ≤ loss) :
    0 < penalty v cap loss ∧ penalty v cap loss ≤ 1 := by
  unfold penalty
  split
  · exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)⟩
  · norm_num
theorem solution_missing : ¬ (((3:ℝ)/50>1/10 ∧ 2<1) ∨
    (1≤(2:ℝ) ∧ 2≤1) ∨ ((3:ℝ)/50>1/10 ∧ 2>1)) := by norm_num
theorem solution_boundary (cap x : ℝ) : penalty cap cap x = 1 := by simp [penalty]
theorem solution_split (v c x : ℝ) (h : v≤c) (hv : c<v+v) (hx : 0<x) :
    penalty (v+v) c x < min (penalty v c x) (penalty v c x) := by
  simp [penalty,hv,not_lt.mpr h,Real.exp_lt_one_iff,hx]
theorem solution_order (x y : ℝ) : Real.exp (-x) ≤ Real.exp (-y) ↔ y≤x := by simp
theorem solution_rank (x y : ℝ) : Real.exp (-x)*Real.exp (-y)=Real.exp (-(x+y)) := by
  rw [← Real.exp_add,neg_add]

end BioProblems.Proofs.DoseVolumeRank
