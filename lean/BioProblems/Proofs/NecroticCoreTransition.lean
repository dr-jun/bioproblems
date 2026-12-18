import BioProblems.Statements.NecroticCoreTransition

open BioProblems.Statements.NecroticCoreTransition

/- Eqs. (1.1)–(1.5), (2.31), (3.1), A1–A3, thm-1 through thm-3
   https://arxiv.org/src/2008.08770 -/
namespace BioProblems.Proofs.NecroticCoreTransition
noncomputable section

theorem solution_phase {f : ℝ → ℝ} {s c : ℝ} (hr : testRoot f s) (hc : 0 < c) :
    (c < s ↔ 0 < f c) ∧ (s < c ↔ f c < 0) ∧ (c = s ↔ f c = 0) := by
  obtain ⟨hs,he,hf⟩ := hr
  rcases lt_trichotomy c s with h|h|h
  · have k := he.symm.trans_lt (hf hc hs h)
    exact ⟨iff_of_true h k,iff_of_false h.not_gt k.not_gt,iff_of_false h.ne k.ne'⟩
  · simp [h,he]
  · have k := (hf hs hc h).trans_eq he
    exact ⟨iff_of_false h.not_gt k.not_gt,iff_of_true h k,iff_of_false h.ne' k.ne⟩

theorem solution_shell_modulus {r R b u v p j k d m : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : 0 < b) (hu : v ≤ u) (hj : r*j=b*(p-u)) (hk : R*k=b*(p-v))
    (h : m*d ≤ j-k) : R*m*d ≤ (R-r)*j := by
  have ha := hr.trans hR
  have hc : r*j ≤ R*k := by rw [hj,hk]; exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  linarith [mul_le_mul_of_nonneg_left h ha.le]
theorem solution_critical_contact {f : ℝ → ℝ} {s x : ℝ} (hr : testRoot f s)
    (hx : 0 < x) : (x-s)*(x*f x) ≤ 0 := by
  obtain ⟨h,k,l⟩ := solution_phase hr hx
  rcases lt_trichotomy x s with e|e|e
  · exact (mul_neg_of_neg_of_pos (sub_neg.mpr e) (mul_pos hx (h.mp e))).le
  · simp [e]
  · exact (mul_neg_of_pos_of_neg (sub_pos.mpr e) (mul_neg_of_pos_of_neg hx (k.mp e))).le

theorem solution_flux_interface {u v F G J : ℝ}
    (h : u+F = v+G+J) (hv : u ≤ v) :
    F-G ≥ J := by linarith

end
end BioProblems.Proofs.NecroticCoreTransition
