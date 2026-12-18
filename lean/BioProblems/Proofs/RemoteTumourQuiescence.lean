import BioProblems.Statements.RemoteTumourQuiescence

open BioProblems.Statements.RemoteTumourQuiescence

namespace BioProblems.Proofs.RemoteTumourQuiescence

noncomputable section

/- PMC5600871 · 10.1158/0008-5472.can-17-0564
   Single tumor growth subsection, display FD1 near Fig. 5A–B. -/
theorem solution_initial (v a k : ℝ) :
    proliferating v a k 0 = v ∧ resting v a k 0 = 0 := by
  simp [proliferating, resting]

theorem solution_active (v a k t : ℝ) :
    HasDerivAt (proliferating v a k) ((a-k)*proliferating v a k t) t := by
  unfold proliferating
  convert (((hasDerivAt_id' t).const_mul (a-k)).exp.const_mul v) using 1 <;> first | rfl | ring

theorem solution_rest (v a k t : ℝ) :
    HasDerivAt (resting v a k) (k*proliferating v a k t) t := by
  unfold resting
  by_cases h : a = k
  · subst a
    simpa [proliferating] using (hasDerivAt_id' t).const_mul (k*v)
  · have hd := (((solution_active v a k t).sub_const v).const_mul k).div_const (a-k)
    have hne := sub_ne_zero.mpr h
    have he : k*((a-k)*proliferating v a k t)/(a-k) = k*proliferating v a k t := by
      field_simp
    simpa only [if_neg h, he] using hd

theorem solution_total (v a k t : ℝ) :
    HasDerivAt (volume v a k) (a*proliferating v a k t) t := by
  unfold volume
  convert (solution_active v a k t).add (solution_rest v a k t) using 1 <;> first | rfl | ring

theorem solution_curvature (v a k t : ℝ) :
    HasDerivAt (fun u => a*proliferating v a k u) ((a-k)*(a*proliferating v a k t)) t := by
  convert (solution_active v a k t).const_mul a using 1 <;> first | rfl | ring

theorem solution_identify (v a k b l : ℝ) (hv : 0 < v) (ha : 0 < a)
    (hs : a*v = b*v) (hc : (a-k)*(a*v) = (b-l)*(b*v)) : a = b ∧ k = l := by
  have hab := mul_right_cancel₀ hv.ne' hs
  subst b
  have := mul_right_cancel₀ (mul_pos ha hv).ne' hc
  exact ⟨rfl, by linarith⟩

theorem solution_nonidentifiable (v a β γ d t : ℝ) :
    volume v a ((β+d)+(γ-d)) t = volume v a (β+γ) t := by
  rw [show β+d+(γ-d) = β+γ by ring]

theorem solution_plateau_gap (v a k t : ℝ) (hv : 0 < v) (ha : 0 < a) (h : a < k) :
    k*v/(k-a) - volume v a k t = a*proliferating v a k t/(k-a) ∧
    volume v a k t < k*v/(k-a) := by
  have hp := sub_pos.mpr h
  have he : k*v/(k-a) - volume v a k t = a*proliferating v a k t/(k-a) := by
    unfold volume resting
    rw [if_neg h.ne, show a-k = -(k-a) by ring, div_neg]
    field_simp
    ring
  refine ⟨he, sub_pos.mp ?_⟩
  rw [he]
  unfold proliferating
  positivity

end

end BioProblems.Proofs.RemoteTumourQuiescence
