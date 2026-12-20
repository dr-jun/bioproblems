import BioProblems.Statements.ImmuneControlPayoff
open BioProblems.Statements.ImmuneControlPayoff

namespace BioProblems.Proofs.ImmuneControlPayoff

/- arXiv 1806.04752, eq.ACI.KP through eq.ACI.optimality, lines 154–219
   https://arxiv.org/src/1806.04752 -/

theorem solution_gain (B L v : ℝ) (hb : 0 < B) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    gain B L v + B*(v-policy B L)^2/2 ≤ gain B L (policy B L) := by
  obtain ⟨h0,h1⟩ := hv
  unfold gain policy
  by_cases hz : L ≤ 0
  · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hz hb.le))]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hz h0]
  by_cases hs : B ≤ L
  · rw [min_eq_left ((one_le_div hb).mpr hs), max_eq_right zero_le_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h1)]
  · rw [min_eq_right ((div_le_one hb).mpr (le_of_not_ge hs)),
      max_eq_right (div_nonneg (le_of_not_ge hz) hb.le)]
    apply le_of_eq
    field_simp
    ring

theorem solution_erasure (I : ℝ) (y : ℝ) (hy : y = Real.exp I) : 0 < y := by
  rw [hy]
  exact Real.exp_pos I

end BioProblems.Proofs.ImmuneControlPayoff
