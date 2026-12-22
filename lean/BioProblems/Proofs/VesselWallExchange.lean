import BioProblems.Statements.VesselWallExchange
open BioProblems.Statements.VesselWallExchange

namespace BioProblems.Proofs.VesselWallExchange

/- PMC13627076 · Methods, generalized vascular, captured, interstitial and immune equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13627076/ -/
theorem solution_excess (i o a d x l f : ℝ) :
    total i o a d x l f 1 - (i-o-l+f) = 2*d := by unfold total; ring

theorem solution_balance (i o a d x l f : ℝ) :
    total i o a d x l f (-1) = i-o-l+f := by unfold total; ring

theorem solution_only (c : ℝ) :
    (∀ i o a d x l f, total i o a d x l f c = i-o-l+f) ↔ c = -1 := by
  constructor
  · intro h
    specialize h 0 0 0 1 0 0 0
    unfold total at h
    linarith
  · rintro rfl
    exact solution_balance

theorem solution_steady (a d x l i b w t : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hl : 0 < l) (hb : i-a*b+d*w = 0) (hw : a*b-d*w-x*w = 0) (ht : x*w-l*t = 0) :
    w = i/x ∧ t = i/l ∧ b = (i+d*(i/x))/a := by
  have e : w = i/x := (eq_div_iff hx.ne').mpr (by linarith)
  exact ⟨e, (eq_div_iff hl.ne').mpr (by linarith), (eq_div_iff ha.ne').mpr (by rw [← e]; linarith)⟩

theorem solution_no_exit (i a b d w : ℝ) (hi : 0 < i) (h : i-a*b+d*w = 0) :
    a*b-d*w ≠ 0 := by linarith

end BioProblems.Proofs.VesselWallExchange
