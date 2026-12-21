import BioProblems.Statements.InterleukinTransportDomain
open BioProblems.Statements.InterleukinTransportDomain

namespace BioProblems.Proofs.InterleukinTransportDomain

/- IL-21 PK model, displayed equations (1)–(3) and supporting model description
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3182868.1/PMC3182868.1.xml -/

theorem solution_pole (a : ℝ) (ha : 0<a) :
    1+a*(-1/a)=0 ∧ 1+a*(-2/a)<0 := by
  constructor <;> field_simp <;> linarith

theorem solution_reverse (a w : ℝ) (ha : 0<a) (hw : 0<w) :
    flux w a (-2/a)=2*w/a ∧ 0<flux w a (-2/a) := by
  have e : 1+a*(-2/a)= -1 := by field_simp; ring
  have h : flux w a (-2/a)=2*w/a := by unfold flux; rw [e]; ring
  rw [h]
  exact ⟨rfl, by positivity⟩

theorem solution_saturation (a w x : ℝ) (ha : 0<a) (hw : 0<w) (hx : 0≤x) :
    0≤flux w a x ∧ flux w a x<w/a := by
  unfold flux
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) ha]
    linarith

theorem solution_half (a w x y : ℝ) (ha : 0<a) (hw : 0<w) (hx : 0≤x) (hy : 0≤y)
    (h : flux w a x=flux w a y) : x=y := by
  unfold flux at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  apply mul_left_cancel₀ hw.ne'
  linarith

end BioProblems.Proofs.InterleukinTransportDomain
