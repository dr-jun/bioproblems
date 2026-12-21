import BioProblems.Statements.BclFateFolds
open BioProblems.Statements.BclFateFolds

namespace BioProblems.Proofs.BclFateFolds

/- PMC12717186, Eqs. 2–9, Fig. 2 and Tables 1 and 2 · https://doi.org/10.1038/s41540-025-00615-w -/
theorem solution_three_upcrossings :
    ∀ a b : ℝ, (a=0 ∧ b=1) ∨ (a=37 ∧ b=38) ∨ (a=439 ∧ b=440) →
      ∃ y ∈ Set.Ioo a b, reduced (400^2) y = 0 := by
  intro a b hab
  have h : a ≤ b ∧ reduced (400^2) a < 0 ∧ 0 < reduced (400^2) b := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [reduced]
  have hc : Continuous (reduced (400^2)) := by unfold reduced; fun_prop
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc h.1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h.2.1.le,h.2.2.le⟩)
  refine ⟨y,⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩,e⟩
  · rintro rfl
    exact h.2.1.ne e
  · rintro rfl
    exact h.2.2.ne e.symm

theorem solution_stability (r u v : ℝ) (hr : 0 < r) (hv : 0 < v)
    (h : r^3 = u*r+v) : r < 1 ↔ u+v < 1 := by
  have hp : 0 < r^2-u := by
    apply pos_of_mul_pos_left _ hr.le
    nlinarith
  have hk : 0 < 1+r+r^2-u := by linarith
  have he : (1-r)*(1+r+r^2-u) = 1-u-v := by linarith
  constructor
  · intro h₁
    linarith [mul_pos (sub_pos.mpr h₁) hk]
  · intro h₁
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hk.le]

end BioProblems.Proofs.BclFateFolds
