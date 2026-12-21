import BioProblems.Statements.FollicularLoadingDesign
open BioProblems.Statements.FollicularLoadingDesign

namespace BioProblems.Proofs.FollicularLoadingDesign

/- PMC10654571, Eqs 1–5, Tables 1–3, F14 optimization and follicular targeting · https://doi.org/10.1038/s41598-023-47302-6 -/
theorem solution_support (a b c d e f : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hc' : c≤1)
    (hd : -1≤d) (he : 0≤e) (he' : e≤1) (hf : 0≤f) (hf' : f≤1) :
    46700304*(loadValue (1-2*a) (2*b-1) (1-2*c) d (2*e-1) (1-2*f)-1644097)
    ≤36260*(size (1-2*a) (2*b-1) (1-2*c) d (2*e-1) (1-2*f)-225223148) := by
  have hp : 0≤1+d := by linarith
  have hq := sub_nonneg.mpr hc'
  have hr := sub_nonneg.mpr he'
  have hs := sub_nonneg.mpr hf'
  unfold size loadValue
  linarith only [ha,hb,hc,he,hf,mul_nonneg ha hb,mul_nonneg ha hq,
    mul_nonneg ha hp,mul_nonneg ha he,mul_nonneg ha hf,mul_nonneg hb hq,
    mul_nonneg hb hp,mul_nonneg hb he,mul_nonneg hb hf,mul_nonneg hc hp,
    mul_nonneg hc hr,mul_nonneg hc hs,mul_nonneg hp he,mul_nonneg hp hf,mul_nonneg hr hf]
theorem solution_attain (t : ℝ) :
    size 1 (-1) 1 (1-2*t) (-1) 1=225223148+46700304*t ∧
    loadValue 1 (-1) 1 (1-2*t) (-1) 1=1644097+36260*t := by
  unfold size loadValue
  constructor <;> ring
theorem solution_unit :
    (1:ℝ)/(1+1) ≠ 50 ∧ 100*(1:ℝ)/(1+1)=50 := by norm_num
theorem solution_percent (x y : ℝ) : 100*(x/(x+y))=100*x/(x+y) := by ring

theorem solution_incompatible_mass (x y : ℝ) (hx : 0≤x) (hb : x≤1.36) (hy : 300≤y) :
    100*x/(x+y)<1.40 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

end BioProblems.Proofs.FollicularLoadingDesign
