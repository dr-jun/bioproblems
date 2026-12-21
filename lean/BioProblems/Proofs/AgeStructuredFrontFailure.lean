import BioProblems.Statements.AgeStructuredFrontFailure
open BioProblems.Statements.AgeStructuredFrontFailure

namespace BioProblems.Proofs.AgeStructuredFrontFailure

/- Eqs. (1.2)–(1.3), (2.1)–(2.6), (3.7)–(3.11), Proposition 3.1 and the conjecture immediately following it, Fig. 8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13053348.1/PMC13053348.1.xml -/

theorem solution_newborn : newbornMortalityUpper (Real.exp (-5)) < 1/2 := by
  unfold newbornMortalityUpper
  rw [Real.exp_neg, inv_eq_one_div]
  have h : (6:ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) h
  linarith

theorem solution_old_cohort (m t : ℝ) (hm : 0 < m) (ht : 0 < t) :
    0 < m * Real.exp (-t) ∧ m*Real.exp (-t) < m :=
  ⟨by positivity, mul_lt_of_lt_one_right hm (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))⟩

theorem solution_pressure (a b x : ℝ) :
    -(4*b+2)*a + (8*b*b+2*b)*x^2 =
      2*(a-b*x^2)*(-2*b)+(-2*b*x)^2-2*(a-b*x^2) := by ring

theorem solution_stationary (a : ℝ) (ha : 0 ≤ a) :
    stationaryMortality a=1/2 ↔ a=1 := by
  unfold stationaryMortality
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem solution_plateau : ∃ a : ℝ → ℝ, a 0=4 ∧
    stationaryMortality (a 1)=1/2 ∧ stationaryMortality (a 2)=1/2 ∧ a 3=0 := by
  refine ⟨fun x => if x ≤ 1 then 1+3*(1-x)^2 else if x ≤ 2 then 1 else
    (3-x)^2*(1+2*(x-2)), ?_⟩
  norm_num [stationaryMortality]

end BioProblems.Proofs.AgeStructuredFrontFailure
