import BioProblems.Statements.VascularPitchfork

open BioProblems.Statements.VascularPitchfork

/- System (A), shi, main1, Mn, Mn-sign and final theorem of Section 4
   https://arxiv.org/src/2502.15065 -/
namespace BioProblems.Proofs.VascularPitchfork
noncomputable section

theorem solution_even (f : ℝ → ℝ) (v : ℝ) (h : HasDerivAt f v 0)
    (he : ∀ x, f (-x)=f x) : v = 0 := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
  have h1 : HasDerivAt (fun x : ℝ => f (-x)) (v * (-1)) 0 :=
    (show HasDerivAt f v (-(0:ℝ)) by simpa using h).comp 0 hneg
  simp only [he] at h1
  linarith [h.unique h1]
theorem solution_radial (x r : ℝ) (hx : 0 < x) (h : 2*r/x < 1) :
    2*r/x-1-r^2 < 0 ∧ radial x r= r*(2/x+r)-1 := by
  constructor
  · nlinarith
  · unfold radial;field_simp;ring
theorem solution_radius (a b : ℝ) (hb : 0 < b) (h : a < b) : a/b < 1 := by
  exact (div_lt_one hb).mpr h
theorem solution_spacing (m n : ℝ) (hn : 1 < n) (hm : n < m) :
    n*(n+1) < m*(m+1) := by nlinarith

end
end BioProblems.Proofs.VascularPitchfork
