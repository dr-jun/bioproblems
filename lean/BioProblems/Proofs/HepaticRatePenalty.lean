import BioProblems.Statements.HepaticRatePenalty
open BioProblems.Statements.HepaticRatePenalty

namespace BioProblems.Proofs.HepaticRatePenalty

/- PMC5995845 · Methods, Eqs. 1–2, Fig. 2a · https://pmc.ncbi.nlm.nih.gov/articles/PMC5995845/ -/
theorem solution_path (D E l h r t : ℝ) (hl : 0 ≤ l) (hh : l<h)
    (lo : objective D l r ≤ objective E l t)
    (hi : objective E h t ≤ objective D h r) : t ≤ r ∧ D ≤ E := by
  unfold objective at lo hi
  have ht : t ≤ r := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hn)]
  exact ⟨ht,by linarith [mul_le_mul_of_nonneg_left ht hl]⟩

theorem solution_null_boundary (ι : Type) (D r : ι → ℝ) (C l : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, r i = 0 → C ≤ D i) :
    (∀ i, C ≤ objective (D i) l (r i)) ↔
    (∀ i, 0 < r i → (C-D i)/r i ≤ l) := by
  unfold objective
  constructor
  · intro h i hi
    rw [div_le_iff₀ hi]
    linarith [h i]
  · intro h i
    rcases (hr i).eq_or_lt with hi|hi
    · simpa [← hi] using hc i hi.symm
    · linarith [(div_le_iff₀ hi).mp (h i hi)]

theorem solution_variance_score (Q n v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun z => Q/z+n*Real.log z) ((n*v-Q)/v^2) v := by
  convert ((hasDerivAt_const v Q).div (hasDerivAt_id' v) hv.ne').add
    ((Real.hasDerivAt_log hv.ne').const_mul n) using 1 <;> first | rfl | (field_simp; ring)

theorem solution_indistinguishable (a b t : ℝ) (ht : t ≠ 0) :
    (a+t)+b=a+(b+t) ∧ |t|+|(0:ℝ)|=|(0:ℝ)|+|t| ∧ (t,(0:ℝ)) ≠ (0,t) := by
  exact ⟨by ring,add_comm _ _,by simp [ht]⟩

end BioProblems.Proofs.HepaticRatePenalty
