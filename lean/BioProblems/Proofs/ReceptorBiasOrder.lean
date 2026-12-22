import BioProblems.Statements.ReceptorBiasOrder
open BioProblems.Statements.ReceptorBiasOrder

namespace BioProblems.Proofs.ReceptorBiasOrder

/- PMC10796979 · Results Figs. 1–3, 5 and relative activity metric · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796979/ -/
theorem solution_bias_contrast (g b u v : ℝ) (hg : 0 < g) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    bias g b u v = Real.log (g*v) - Real.log (b*u) := by
  rw [Real.log_mul hg.ne' hv.ne', Real.log_mul hb.ne' hu.ne']
  unfold bias
  ring

theorem solution_direction (g b u v : ℝ) (hg : 0 < g) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    0 < bias g b u v ↔ b*u < g*v := by
  rw [solution_bias_contrast g b u v hg hb hu hv, sub_pos,
    Real.log_lt_log_iff (mul_pos hb hu) (mul_pos hg hv)]

theorem solution_gain (g b u v a c : ℝ) (hg : 0 < g) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (ha : 0 < a) (hc : 0 < c) :
    bias (a*g) (c*b) (a*u) (c*v) = bias g b u v := by
  unfold bias
  rw [Real.log_mul ha.ne' hg.ne', Real.log_mul hc.ne' hb.ne',
    Real.log_mul ha.ne' hu.ne', Real.log_mul hc.ne' hv.ne']
  ring

theorem solution_ceiling (g B u v : ℝ) (hg : 0 < g) (hB : 0 < B)
    (hu : 0 < u) (hv : 0 < v) :
    (∀ b, 0 < b → b ≤ B → 0 < bias g b u v) ↔ B*u < g*v := by
  constructor
  · exact fun h => (solution_direction g B u v hg hB hu hv).mp (h B hB le_rfl)
  · intro h b hb hl
    exact (solution_direction g b u v hg hb hu hv).mpr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl hu.le) h)

theorem solution_reported_range (f : ℝ) (hl : 3.4 ≤ f) (_hh : f ≤ 35.1) :
    1 < f := by linarith

theorem solution_potency_only :
    0 < bias 1 (1/2) 1 1 ∧ bias 1 1 1 1 = 0 ∧ bias 1 2 1 1 < 0 := by
  refine ⟨(solution_direction 1 (1/2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num), by simp [bias], ?_⟩
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  simp [bias,h]

end BioProblems.Proofs.ReceptorBiasOrder
