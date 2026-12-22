import BioProblems.Statements.ChildhoodCancerSpatialVariance

noncomputable section
namespace BioProblems.Proofs.ChildhoodCancerSpatialVariance
open BioProblems.Statements.ChildhoodCancerSpatialVariance

theorem solution_same_risk (e x z h : ℝ) :
    intensity e (x+h) (z-h)=intensity e x z := by
  unfold intensity
  rw [show x+h+(z-h)=x+z by ring]
theorem solution_baseline_change (e x z h : ℝ) :
    intensity (e*Real.exp h) (x-h) z=intensity e x z := by
  unfold intensity
  rw [mul_assoc, ← Real.exp_add, show h+(x-h+z)=x+z by ring]
theorem solution_all_shares {q : ℝ} (l : 0≤q) (u : q≤1) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ fraction (t^2) ((1-t)^2)=q := by
  let a := Real.sqrt q
  let b := Real.sqrt (1-q)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have ea : a^2=q := Real.sq_sqrt l
  have eb : b^2=1-q := Real.sq_sqrt (by linarith)
  have hp : 0<a+b := by
    by_contra! h
    have h1 : a=0 := by linarith
    have h2 : b=0 := by linarith
    rw [h1] at ea
    rw [h2] at eb
    linarith
  refine ⟨a/(a+b),div_nonneg ha hp.le,(div_le_one hp).mpr (by linarith),?_⟩
  rw [show 1-a/(a+b)=b/(a+b) by field_simp; ring,div_pow,div_pow,ea,eb,fraction,
    ← add_div,show q+(1-q)=1 by ring]
  field_simp
theorem solution_covariance (a b c : ℝ) (h : 0<a+b) (g : 0<a+b+2*c) :
    fraction a b=a/(a+b+2*c) ↔ a=0 ∨ c=0 := by
  rw [fraction,div_eq_div_iff h.ne' g.ne',← sub_eq_zero,
    show a*(a+b+2*c)-a*(a+b)=2*(a*c) by ring]
  simp [mul_eq_zero]
theorem solution_different_decompositions : fraction 1 0=1 ∧ fraction 0 1=0 := by
  norm_num [fraction]

end BioProblems.Proofs.ChildhoodCancerSpatialVariance
