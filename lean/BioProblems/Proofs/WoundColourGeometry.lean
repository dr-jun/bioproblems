import BioProblems.Statements.WoundColourGeometry
open BioProblems.Statements.WoundColourGeometry

namespace BioProblems.Proofs.WoundColourGeometry

/- PMC5339881, Supplementary Note 1 Eqs. 1–3, 13–24 and Supplementary Fig. 2 · https://doi.org/10.1038/ncomms14684 -/
theorem solution_overlap_correction (z : ℝ) (hz : 0 < z) :
    1-Real.exp z < 0 ∧ 0 < merger z ∧ merger z < 1 ∧ merger z ≤ z := by
  unfold merger
  exact ⟨by linarith [Real.one_lt_exp_iff.mpr hz],
    by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)],
    by linarith [Real.exp_pos (-z)], by linarith [Real.add_one_le_exp (-z)]⟩

theorem solution_signal_equivalence (a g i h : ℝ) :
    a-h*i + (g+h)*i = a+g*i := by ring

theorem solution_split_equivalence (u v h f g : ℝ) (hu : 0 < u) (hh : 0 < h) (hv : h < v) :
    0 < u+h ∧ 0 < v-h ∧ u ≠ u+h ∧
    (u+h)*(g-f) + (v-h)*(g-f) = u*(g-f)+v*(g-f) := by
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

end BioProblems.Proofs.WoundColourGeometry
