import BioProblems.Statements.BCellSourceExchange

open BioProblems.Statements.BCellSourceExchange

/- 2403.00340 · Model equations, bifurcation propositions at zero input and at critical input.
   Machine-checked component of TrackBEight §2. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.BCellSourceExchange
noncomputable section

theorem solution_positive_equilibrium (r a g d x y z : ℝ) (h : g = a*x) :
    field r a g (y+z) ((g+d)*z) d x y z = (0,0,0) := by
  subst g
  simp [field]
  ring

theorem solution_exchange (g d k j : ℝ) (hk : 0 < k) (hp : 0 < g+d) :
    invasion g d k j = (g+d)/k*(k-j/(g+d)) := by
  unfold invasion
  field_simp

theorem solution_critical_input (g d t I K : ℝ) (ht : 0 < t) :
    (g+d)*(K-I) - I/t = (t*(g+d)*K - (1+t*(g+d))*I)/t := by
  field_simp
  ring

theorem solution_hurwitz (r g d y z : ℝ) :
    (g+d)*(r*g*(y+z)) - r*g*y*(g+d) = (g+d)*r*g*z := by ring

theorem solution_entropy (x y z X Y Z r a g d : ℝ) (hz : 0 < z)
    (hg : g = a*X) :
    a*(x-X)*r*(y+z-(Y+Z)) + r*(y-Y)*(g-a*x) +
    r*(z-Z)/z*((g+d)*Z-z*(a*x+d)) = -r*(g+d)*(z-Z)^2/z := by
  subst g
  field_simp
  ring

theorem solution_exclusion (x y z X Z r a g d : ℝ) (hz : 0 < z) :
    a*(x-X)*r*(y+z-Z) + r*y*(g-a*x) +
    r*(z-Z)/z*((a*X+d)*Z-z*(a*x+d)) =
    r*y*(g-a*X)-r*(a*X+d)*(z-Z)^2/z := by
  field_simp
  ring

theorem solution_zero_input_integral (x y X Y a r : ℝ) :
    a*(x-X)*r*(y-Y) + r*(y-Y)*(a*X-a*x) = 0 := by ring

theorem solution_boundary_counterexample :
    field 1 1 1 2 0 1 0 0 0 = (0,0,0) := by norm_num [field]

end
end BioProblems.Proofs.BCellSourceExchange
