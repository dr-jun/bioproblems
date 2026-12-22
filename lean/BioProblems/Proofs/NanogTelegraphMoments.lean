import BioProblems.Statements.NanogTelegraphMoments

noncomputable section
namespace BioProblems.Proofs.NanogTelegraphMoments
open BioProblems.Statements.NanogTelegraphMoments

theorem solution_duty (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(1-p)=b*p ↔ p=duty a b := by
  unfold duty
  rw [eq_div_iff (by positivity : a+b ≠ 0)]
  constructor <;> intro h <;> nlinarith
theorem solution_moments (a b d e p m u w : ℝ) (hp : (a+b)*p=a)
    (hm : d*m=e*p) (hu : (a+b+d)*u=a*m+e*p) (hw : d*(w-m)=e*u) :
    (a+b)*(a+b+d)*(w-m-m^2)*d = e*b*m*d := by
  linear_combination (a+b)*(a+b+d)*hw + (a+b)*e*hu +
    (-(a+b)*m*(a+b+d)-e*(a+b))*hm - e*m*(a+b+d)*hp
theorem solution_rescale (a b c : ℝ) (hc : 0 < c) : duty (a*c) (b*c) = duty a b := by
  unfold duty
  rw [← add_mul, mul_div_mul_right _ _ hc.ne']
theorem solution_heterogeneity (a b d e : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) : 1 < 1+excess a b d e := by
  have h : 0 < excess a b d e := by unfold excess; positivity
  linarith
theorem solution_paired (x y : ℝ) : ((x+y)/2)^2-((x-y)/2)^2=x*y := by ring

end BioProblems.Proofs.NanogTelegraphMoments
