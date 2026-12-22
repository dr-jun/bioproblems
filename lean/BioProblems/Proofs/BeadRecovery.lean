import BioProblems.Statements.BeadRecovery
open BioProblems.Statements.BeadRecovery

namespace BioProblems.Proofs.BeadRecovery

/- PMC13206145 · Sect 4.8, Eq 3, Figs 8–9 · https://pmc-oa-opendata.s3.amazonaws.com/PMC13206145.1/PMC13206145.1.xml -/
theorem solution_collection (n : ℕ) (x : Fin n → ℝ) (v q : ℝ) :
    pct (∑ i, v*x i) q = ∑ i, pct (v*x i) q := by
  simp only [pct,← Finset.sum_div,Finset.mul_sum]
theorem solution_omission (a b q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    pct b q < pct (a+b) q := by unfold pct; gcongr; linarith
theorem solution_crossing (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 1 4))
    (hg : ContinuousOn g (Set.Icc 1 4)) (h : f 1 < g 1) (k : g 4 < f 4) :
    ∃ t ∈ Set.Ioo (1:ℝ) 4, f t = g t := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (show (1:ℝ) ≤ 4 by norm_num) (hf.sub hg)
    (show (0:ℝ) ∈ Set.Ioo (f 1-g 1) (f 4-g 4) from ⟨sub_neg.mpr h,sub_pos.mpr k⟩)
  exact ⟨t,ht,sub_eq_zero.mp he⟩
theorem solution_interaction :
    ((15:ℝ)-16)-(10-1) = -10 ∧ ((34:ℝ)-19)-(16-7) = 6 ∧
    ((34:ℝ)-15) - (19-16) = 16 := by norm_num

end BioProblems.Proofs.BeadRecovery
