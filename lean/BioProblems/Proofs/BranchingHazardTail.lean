import BioProblems.Statements.BranchingHazardTail
open BioProblems.Statements.BranchingHazardTail

namespace BioProblems.Proofs.BranchingHazardTail

/- Immediate risk, m3, (4)–(5), Tables 1–2, both concluding conjectures
   https://arxiv.org/src/2006.13131 -/

theorem solution_no_positive_floor (W D f : ℝ → ℝ) (ht : heavy W)
    (c : ℝ) (hc : 0 < c) (T : ℝ) (hWD : ∀ t, T ≤ t → W t ≤ D t)
    (hd : ∀ t, T ≤ t → HasDerivAt W (-f t) t) :
    ∃ t, T ≤ t ∧ f t < c * D t := by
  by_contra! h
  let G := fun t : ℝ => Real.exp (c*t)*W t
  have dg : ∀ t ∈ Set.Ici T, HasDerivAt G
      (Real.exp (c*t)*c*W t + Real.exp (c*t)*(-f t)) t := by
    intro t hT
    simpa only [G, mul_one] using! (((hasDerivAt_id' t).const_mul c).exp.mul (hd t hT))
  have hm : AntitoneOn G (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun t hT => (dg t hT).continuousAt.continuousWithinAt
    · exact fun t hT => (dg t (interior_subset hT)).differentiableAt.differentiableWithinAt
    · intro t ht'
      have ht'' := interior_subset ht'
      rw [(dg t ht'').deriv]
      have hp := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hWD t ht'') hc.le).trans (h t ht'')) (Real.exp_pos (c*t)).le
      linarith
  obtain ⟨t,hT,hw⟩ := ht c hc (G T) T
  exact (not_lt.mpr (hm (Set.mem_Ici.mpr (le_refl T)) (Set.mem_Ici.mpr hT) hT)) hw

theorem solution_one_generation (p q s h : ℝ) (hs : 0 < s) :
    (p*(1-q)*(h*s))/((s+(1-p+p*q)*(1-s))-(1-p+p*q)*(1-s)) = p*(1-q)*h := by
  rw [add_sub_cancel_right]
  field_simp

end BioProblems.Proofs.BranchingHazardTail
