import BioProblems.Statements.MutationProjectiveExchange

open BioProblems.Statements.MutationProjectiveExchange

/- Reduced eqS, §§Equilibrium points, Stability analysis and bifurcations, Figs. 3–6 and Conclusions
   https://arxiv.org/src/1411.6531 -/
namespace BioProblems.Proofs.MutationProjectiveExchange
noncomputable section

theorem solution_ratio (x y a b u m : ℝ) (h : y ≠ 0) :
 ((a-m)*x*y-x*(u*x+(b-m)*y))/y^2 = drift a b u (x/y) := by
 unfold drift
 field_simp
 ring

theorem solution_exchange (a b u z : ℝ) (hu : 0 < u) :
 drift a b u z = 0 ↔ z = 0 ∨ z = (a-b)/u := by
 rw [drift, mul_eq_zero, eq_div_iff hu.ne']
 constructor
 · rintro (h | h)
   · exact Or.inl h
   · exact Or.inr (by linarith)
 · rintro (h | h)
   · exact Or.inl h
   · exact Or.inr (by linarith)

theorem solution_slopes (a b u : ℝ) (h : 0 < u) :
 (a-b-2*u*((a-b)/u)) = -(a-b) := by field_simp; ring

theorem solution_spectrum (a b c f v t : ℝ) (h : v*(f-c)=b-c) :
 (t-(a-b))*(t-(b-b-v*(f-c)))*(t+b) = (t-a+b)*(t+b-c)*(t+b) := by
 rw [h]
 ring

theorem solution_wrong_eigenvalue :
 let e : ℝ := 3*(42/100-9/10)/(3-42/100)
 (e-63/100+9/10)*(e+9/10-42/100)*(e+9/10) ≠ 0 := by norm_num

theorem solution_example :
 (63:ℝ)/100 < 9/10 ∧ (42:ℝ)/100 < 9/10 ∧
 ((8:ℝ)/43)*(3-42/100) = 9/10-42/100 := by norm_num

end
end BioProblems.Proofs.MutationProjectiveExchange
