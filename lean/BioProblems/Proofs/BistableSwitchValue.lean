import BioProblems.Statements.BistableSwitchValue

open BioProblems.Statements.BistableSwitchValue

/- Eqs. (1)–(6), Formulation of the optimal control problem, Results, Figs. 4–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9534689.1/PMC9534689.1.xml -/
namespace BioProblems.Proofs.BistableSwitchValue
noncomputable section

theorem solution_cancel (p q s r x y : ℝ) : mass p q s r x y = p*x+q*y := by
 unfold mass
 ring

theorem solution_published : mass 1 2 (1/2) 1 1 1 + (1/3-1/2) ≠ 3 := by
 norm_num [mass]

theorem solution_fraction (p q s r x n : ℝ) (hn : n ≠ 0) :
 (((q-r)*x*n+s*(1-x)*n)*n-x*n*(p*(1-x)*n+q*x*n))/n^2 =
 (q-p)*x*(1-x)+s*(1-x)-r*x := by
 field_simp
 ring

theorem solution_separation (p q s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
 (p-s+q-r)^2 - 4*((p-s)*(q-r)-r*s) > 0 := by
 nlinarith [sq_nonneg (p-s-q+r), mul_pos hr hs]

theorem solution_on_time (n t d a : ℝ) (h : t=n*d+a) :
 n*d/2+min a (d/2) = t/2+min a (d-a)/2 := by
 simp only [min_def]
 split_ifs <;> linarith

end
end BioProblems.Proofs.BistableSwitchValue
