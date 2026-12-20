import BioProblems.Statements.OralRateAmbiguity
open BioProblems.Statements.OralRateAmbiguity

/- Models based solely on oral data, Eqs. (1)–(9), Bateman and IG input, Discussion.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10547630.1/PMC10547630.1.xml -/
namespace BioProblems.Proofs.OralRateAmbiguity
noncomputable section

theorem solution_swap (a b k t : ℝ) : oral a b k t = oral b a (-k) t := by
  unfold oral
  ring

theorem solution_pairs (a b x y : ℝ) (h : a+b=x+y)
    (j : a^2+a*b+b^2=x^2+x*y+y^2) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have hp : (a-x)*(a-y)=0 := by
    rw [show b=x+y-a by linarith] at j
    linarith
  rcases mul_eq_zero.mp hp with p|p
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem solution_bias (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1/b - 1/a = (a-b)/(a*b) := by field_simp

theorem solution_mixture (p f g : ℝ) :
    (p*f+(1-p)*f=f) ∧ (p*f+(1-p)*g-f=(1-p)*(g-f)) ∧
    ((1:ℝ)/2*1+(1-1/2)*1 ≠ 1/2*1+(1-1/2)*3) := by
  exact ⟨by ring,by ring,by norm_num⟩

theorem solution_mean (p m n : ℝ) (hp : p < 1) :
    p*m+(1-p)*m = p*m+(1-p)*n ↔ m=n := by
  rw [add_right_inj]
  exact mul_right_inj' (by linarith : 1-p ≠ 0)

end
end BioProblems.Proofs.OralRateAmbiguity
