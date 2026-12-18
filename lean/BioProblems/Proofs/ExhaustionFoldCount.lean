import BioProblems.Statements.ExhaustionFoldCount

open BioProblems.Statements.ExhaustionFoldCount

/- Eqs. (11)–(23), §§3.4–3.5 and Fig. 3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11965189.1/PMC11965189.1.xml -/
namespace BioProblems.Proofs.ExhaustionFoldCount
noncomputable section

theorem solution_fold (x : ℝ) : balance x = -(4*x-1)^2*(34*x^2+1)/17 := by
 unfold balance
 ring

theorem solution_unique (x : ℝ) : balance x = 0 ↔ x = 1/4 := by
 rw [solution_fold]
 have hp : 0 < 34*x^2+1 := by positivity
 constructor
 · intro h
   have ha : (4*x-1)^2 = 0 := by
     by_contra hz
     have hpos := mul_pos (lt_of_le_of_ne (sq_nonneg (4*x-1)) (Ne.symm hz)) hp
     linarith
   nlinarith
 · rintro rfl
   norm_num

theorem solution_active (a k u m s : ℝ) :
 (s-a*u)*(1-m)-u*(k*(1-m))-(-m*s) = s-(a+k)*(u*(1-m)) := by ring

end
end BioProblems.Proofs.ExhaustionFoldCount
