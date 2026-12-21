import BioProblems.Statements.MutationPathDiversity
open BioProblems.Statements.MutationPathDiversity

namespace BioProblems.Proofs.MutationPathDiversity

/- Model and successive exponential approximation, deterministic_simpson, thm:expected_simpson_additive, Special cases II and III, Appendix
   https://arxiv.org/src/2609.25838 -/

theorem solution_nested (r u w : ℝ) (hu : 0<u) : r/u*(u/w)=r/w := by
  rw [← mul_div_assoc,div_mul_cancel₀ _ hu.ne']

theorem solution_normalize (a b p q v d : ℝ)
    (hv : 0<v) (hd : 0<d) :
    (v*d*a*(1-p)+v*d*b*(1-q))/(v*d*(a+b))=score a b p q := by
  unfold score
  rw [show v*d*a*(1-p)+v*d*b*(1-q) = v*d*(a*(1-p)+b*(1-q)) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem solution_mixture (a b p q : ℝ) (ha : 0<a) (hb : 0<b) (hp : p≤q) :
    1-q ≤ score a b p q ∧ score a b p q ≤ 1-p := by
  unfold score
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem solution_path_loss (x p q : ℝ)
    (hx : 0≤x) (hy : x≤1) (hp : 0≤p) (hP : p≤1) (hq : 0≤q) (hQ : q≤1) :
    |p*x^2+q*(1-x)^2-q| ≤ 2*x := by
  have a : 0≤p*x^2 := by positivity
  have b : p*x^2≤x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg x)]
  have c : 0≤2*x-x^2 := by nlinarith
  have d := mul_nonneg hq c
  have e := mul_nonneg (sub_nonneg.mpr hQ) c
  rw [abs_le]
  constructor <;> nlinarith

theorem solution_symmetric (r f : ℝ) (hr : 0<r) (hf : 0<f) :
    0 < ((1/2)*(r+f) - (1/2)*f)/(r+2*f)^2 := by
  exact div_pos (by linarith) (by positivity)

end BioProblems.Proofs.MutationPathDiversity
