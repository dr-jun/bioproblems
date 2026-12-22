import BioProblems.Statements.MixedSignalElasticities
open BioProblems.Statements.MixedSignalElasticities

namespace BioProblems.Proofs.MixedSignalElasticities

/- PMC3914444 · Equations (1)–(5), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3914444/ -/
theorem solution_derivative {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    HasDerivAt (elastic x) (-x/(x+p)^2) p := by
  unfold elastic
  convert! (hasDerivAt_const p x).div ((hasDerivAt_id' p).const_add x)
    (by positivity : x+p ≠ 0) using 1
  ring

theorem solution_counterexample :
    HasDerivAt (elastic 1) (-(1:ℝ)/9) 2 ∧
    HasDerivAt (elastic 2) (-(2:ℝ)/9) 1 ∧ -(1:ℝ)/9 ≠ -2/9 := by
  refine ⟨?_,?_,by norm_num⟩
  · convert! solution_derivative (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2) using 1
    norm_num
  · convert! solution_derivative (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1) using 1
    norm_num

theorem solution_weighted (x p f fx fp fxp : ℝ) :
    p*(x*(f*fxp-fx*fp)/f^2)=x*(p*(f*fxp-fp*fx)/f^2) := by ring

theorem solution_iff {x p f v : ℝ} (hf : 0 < f) :
    x*v/f^2=p*v/f^2 ↔ x=p ∨ v=0 := by
  rw [div_left_inj' (by positivity : f^2 ≠ 0),← sub_eq_zero,← sub_mul,mul_eq_zero,sub_eq_zero]

theorem solution_finite {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (d/c)/(b/a)=(d/b)/(c/a) ∧ (d/c)/(b/a)=1 ↔ d*a=b*c := by
  have eq : (d/c)/(b/a)=(d/b)/(c/a) := by field_simp
  rw [and_iff_right eq]
  field_simp

theorem solution_finite_counter :
    elastic 1 3-elastic 1 2= -(1:ℝ)/12 ∧
    elastic 2 2-elastic 2 1= -(1:ℝ)/6 ∧ -(1:ℝ)/12 ≠ -1/6 := by norm_num [elastic]

end BioProblems.Proofs.MixedSignalElasticities
