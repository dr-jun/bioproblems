import BioProblems.Statements.StressInteractionIndices
open BioProblems.Statements.StressInteractionIndices

/- Synergism switch, Eqs. (18)–(19), Figs. 8–9.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3854132.1/PMC3854132.1.xml -/
namespace BioProblems.Proofs.StressInteractionIndices
noncomputable section

theorem solution_threshold (x y z : ℝ) (hz : 0<z) :
    (classify x y z < 1 ↔ x<z ∧ y<z) ∧
    (classify x y z = 1 ↔ max x y = z) ∧
    (1 < classify x y z ↔ z<x ∨ z<y) := by
  simp [classify, div_lt_iff₀ hz, lt_div_iff₀ hz, div_eq_iff hz.ne']

theorem solution_total (a b : ℝ) :
    (2*a=a+b ∧ 2*b=a+b) ↔ a=b := by
  constructor
  · intro h; linarith [h.1]
  · intro h; constructor <;> linarith

theorem solution_reversal :
    1 < classify (2/3) (4/5) (7/9) ∧ classify (3/4) (3/4) (7/9) < 1 := by
  norm_num [classify]

theorem solution_bliss (x y : ℝ) (hx : 0≤x) (hu : x≤1) (hy : 0≤y) (hv : y≤1) :
    0 ≤ x+y-x*y ∧ x+y-x*y ≤ 1 ∧ ((60:ℝ)+60-60*60<0) := by
  refine ⟨?_,?_,by norm_num⟩
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hv)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

end
end BioProblems.Proofs.StressInteractionIndices
