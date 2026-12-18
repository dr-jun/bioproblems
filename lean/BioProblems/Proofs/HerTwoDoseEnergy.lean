import BioProblems.Statements.HerTwoDoseEnergy

open BioProblems.Statements.HerTwoDoseEnergy

/- Eqs. (1), (3)–(5), (13)–(17), Fig. 5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10552906.1/PMC10552906.1.xml -/
namespace BioProblems.Proofs.HerTwoDoseEnergy
noncomputable section

theorem solution_reversal (a h k : ℝ) (low : h < k)
    (high : h^2+k^2 < 2*a*h) :
    a < a-h+k ∧ energy (a-h) k < energy a 0 := by
  unfold energy
  constructor <;> linarith
theorem solution_logit (p K r : ℝ) (hp : p ≠ 0) (hk : K ≠ 0) (h : K-p ≠ 0) :
    (1/p+1/(K-p))*(r*p*(1-p/K))=r := by field_simp;ring
theorem solution_interaction (r a b x y : ℝ) :
    r-a*y-b*x*y = r-(a+b*x)*y := by ring
theorem solution_capped (x y c : ℝ) (h : x ≤ c) (k : y ≤ c) (t : x+y=2*c) :
    x=c ∧ y=c := by constructor <;> linarith

end
end BioProblems.Proofs.HerTwoDoseEnergy
