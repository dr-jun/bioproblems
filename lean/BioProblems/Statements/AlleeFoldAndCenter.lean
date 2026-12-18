import Mathlib

/- Panne_Jr_a, PC1, Pcritical, HopfTeo, BTToe, BAUTT and Conclusion
   https://arxiv.org/src/2306.16655 -/
namespace BioProblems.Statements.AlleeFoldAndCenter
noncomputable section

def alleeResid (c x : ℝ) := (1-x)*(x-1/4)-c*x
theorem nonvacuous : alleeResid (1/8) 0 < 0 := by norm_num [alleeResid]

end
end BioProblems.Statements.AlleeFoldAndCenter
