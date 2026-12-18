import BioProblems.Statements.TumorNullclineDulac

open BioProblems.Statements.TumorNullclineDulac

namespace BioProblems.Proofs.TumorNullclineDulac

noncomputable section

theorem solution_slopes : TargetSlopes := by
  intro a p c i ha hp
  constructor
  · intro l
    simp [jac, Matrix.det_fin_two]
    ring
  · rw [sub_pos, lt_div_iff₀ ha, mul_comm a c,
        mul_pos_iff_of_pos_left (mul_pos hp ha), sub_pos]

theorem solution_divergence : TargetDulac := by
  intro C x y a p s q c α ha hy hs hq hc hC
  refine ⟨?_, ?_, ?_⟩
  · have hx := ((hC.div_const y).sub_const 1).deriv
    have hv := (((hasDerivAt_const y (s*q/a)).div (hasDerivAt_id' y) hy.ne').const_add (-p/a)).deriv
    simp only [Pi.div_apply] at hv
    unfold wx wy divB
    rw [hx, hv]
    ring
  · unfold divB
    constructor
    · intro h
      by_contra! hn
      have hc0 := le_antisymm hc hn.1
      have hq0 := le_antisymm hn.2 hq
      simp [hc0, hq0] at h
    · rintro (h | h)
      · exact sub_neg.mpr (lt_of_lt_of_le (div_neg_of_neg_of_pos h hy) (by positivity))
      · exact sub_neg.mpr (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hc hy.le) (by positivity))
  · rw [printed, divB, sub_left_inj, div_left_inj' hy.ne', ← sub_eq_zero, ← sub_one_mul,
        mul_eq_zero, sub_eq_zero]

/-- Logistic C(x)=2(1-x/2), x=y=φ=σ=q=1. The last case tests the flat,
zero-influx boundary of the strict sign assertion. -/
theorem solution_counterexamples :
    divB 1 1 1 (-1) 1 = -2 ∧ printed 2 1 1 1 (-1) 1 = -3 ∧
    divB 1 1 0 0 1 = 0 := by
  norm_num [divB, printed]

end

end BioProblems.Proofs.TumorNullclineDulac
