import BioProblems.Statements.MonocyteMixtureRecovery
open BioProblems.Statements.MonocyteMixtureRecovery

namespace BioProblems.Proofs.MonocyteMixtureRecovery

/- Methods, cytokine inference from DN, SP and DP, four displayed equations and median rule
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4359163.1/PMC4359163.1.xml -/

theorem solution_first_three (a b c : ℝ) (ha : mix a b c=1)
    (hb : mix b c a=1) (hc : mix c a b=1) :
    a=1 ∧ b=1 ∧ c=1 := by
  unfold mix at *
  constructor
  · linarith
  · constructor <;> linarith

theorem solution_replace (a b c : ℝ) (ha : center a b c=2)
    (hb : mix b c a=1) (hc : mix c a b=1) :
    a=10 ∧ b= -2 ∧ c= -2 := by
  unfold mix at hb hc
  unfold center at ha
  constructor
  · linarith
  · constructor <;> linarith

theorem solution_median_clipping :
    ((-2:ℝ)+1)/2 = -1/2 ∧ mix (1/100) (1/100) (1/100) ≠ 1 ∧
      center (1/100) (1/100) (1/100) ≠ 2 := by norm_num [mix,center]

theorem solution_least_squares (a b c : ℝ) :
    3/4 ≤ (mix a b c-1)^2+(mix b c a-1)^2+(mix c a b-1)^2+(center a b c-2)^2 := by
  unfold mix center
  nlinarith [sq_nonneg ((2*a+b+c)/4-5/4),sq_nonneg ((2*b+c+a)/4-5/4),
    sq_nonneg ((2*c+a+b)/4-5/4),sq_nonneg ((a+b+c)/3-5/4)]

end BioProblems.Proofs.MonocyteMixtureRecovery
