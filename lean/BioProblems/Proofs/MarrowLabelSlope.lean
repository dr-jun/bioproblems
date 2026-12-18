import BioProblems.Statements.MarrowLabelSlope

open BioProblems.Statements.MarrowLabelSlope

namespace BioProblems.Proofs.MarrowLabelSlope

noncomputable section

/- PMC5802720 · 10.1038/s41467-017-02376-5
   Methods, Measuring the proportion of cells entering S phase per hour, and Equa on days 18–24. -/
open Filter Topology

theorem solution_counterexample : raw 10 100 (1/50) 1 = 3/25 ∧
    raw 10 100 (1/50) (1/2) = 11/50 ∧ raw 10 100 (1/50) (1/2) ≠ 1/50 := by
  norm_num [raw, labelled]

theorem solution_bias (s n r t : ℝ) (hn : 0 < n) (ht : 0 < t) :
    raw s n r t = r + (s/n)*t⁻¹ := by
  unfold raw labelled
  field_simp
  ring

theorem solution_diverges (s n r : ℝ) (hs : 0 < s) (hn : 0 < n) :
    Tendsto (raw s n r) (𝓝[>] 0) atTop := by
  have hl : Tendsto (fun t : ℝ => s/n*t⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (div_pos hs hn) tendsto_inv_nhdsGT_zero
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hl.eventually (eventually_ge_atTop (M-r)), self_mem_nhdsWithin] with t hb ht
  rw [solution_bias s n r t hn ht]
  change M-r ≤ s/n*t⁻¹ at hb
  linarith

theorem solution_centered (s n r t : ℝ) (hn : 0 < n) (ht : 0 < t) :
    centered s n r t = r := by
  simp only [centered, labelled, mul_zero, add_zero, add_sub_cancel_left]
  field_simp

theorem solution_limit (s n r : ℝ) (hn : 0 < n) :
    Tendsto (centered s n r) (𝓝[>] 0) (𝓝 r) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (solution_centered s n r t hn ht).symm

theorem solution_two_times (s n r t u : ℝ) (hn : 0 < n) (htu : t < u) :
    (labelled s n r u-labelled s n r t)/(n*(u-t)) = r := by
  unfold labelled
  rw [div_eq_iff (mul_pos hn (sub_pos.mpr htu)).ne']
  ring

-- If d initially labelled cells depart, s-d are double positive.
theorem solution_dual_gate (s d n r t : ℝ) (hn : 0 < n) (ht : 0 < t) :
    ((s-d + r*n*t)-(s-d))/(n*t) = r ∧ ((s-d)/(n*t) = r ↔ s-d = r*n*t) := by
  rw [add_sub_cancel_left, div_eq_iff (mul_pos hn ht).ne', div_eq_iff (mul_pos hn ht).ne']
  rw [mul_assoc r n t]
  exact ⟨rfl, Iff.rfl⟩

theorem solution_gate_counterexample :
    ((10:ℝ)-2)/(100*1) ≠ 1/50 ∧ ((10:ℝ)-2+2-(10-2))/(100*1) = 1/50 := by
  norm_num

theorem solution_trapezoids (x y z p : ℝ) :
    displaced x y z p = p*(72*(x+y)/2 + 72*(y+z)/2)-(z-x) := by
  unfold displaced
  ring

end

end BioProblems.Proofs.MarrowLabelSlope
